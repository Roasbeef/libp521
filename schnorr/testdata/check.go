// Command check compares the public API with a caller-supplied Waystone CSV.
// The file stays outside the module and is never embedded in a test binary.
package main

import (
	"bytes"
	"encoding/csv"
	"encoding/hex"
	"fmt"
	"log"
	"os"

	"github.com/roasbeef/libp521/schnorr"
)

func main() {
	log.SetFlags(0)
	if len(os.Args) != 2 {
		log.Fatal("usage: go run ./schnorr/testdata/check.go path/to/test-vectors.csv")
	}
	f, err := os.Open(os.Args[1])
	if err != nil {
		log.Fatal(err)
	}
	defer f.Close()

	reader := csv.NewReader(f)
	reader.FieldsPerRecord = 9
	rows, err := reader.ReadAll()
	if err != nil {
		log.Fatal(err)
	}
	if len(rows) < 2 || rows[0][0] != "index" {
		log.Fatal("expected a header and at least one vector")
	}

	var accepted, rejected int
	counts := make(map[string]int)
	for _, row := range rows[1:] {
		decode := func(i int) []byte {
			b, err := hex.DecodeString(row[i])
			if err != nil {
				log.Fatalf("row %s, invalid hex in column %d", row[0], i+1)
			}
			return b
		}

		pk, msg, wire := decode(2), decode(5), decode(6)
		pub, keyErr := schnorr.ParsePubKey(pk)
		sig, sigErr := schnorr.ParseSignature(wire)
		valid := keyErr == nil && sigErr == nil && sig.Verify(msg, pub)
		if (row[7] != "TRUE" && row[7] != "FALSE") || valid != (row[7] == "TRUE") {
			log.Fatalf("row %s, verification returned %v, expected %s", row[0], valid, row[7])
		}
		if valid {
			accepted++
			if !bytes.Equal(schnorr.SerializePubKey(pub), pk) || !bytes.Equal(sig.Serialize(), wire) {
				log.Fatalf("row %s, round trip failed", row[0])
			}
		} else {
			rejected++
		}

		if row[1] == "" {
			continue
		}

		sk, aux := decode(1), decode(4)
		key, err := schnorr.ParsePrivateKey(sk)
		if err != nil || !bytes.Equal(schnorr.SerializePrivateKey(key), sk) ||
			!key.PubKey().IsEqual(pub) || len(aux) != 32 {
			log.Fatalf("row %s, unexpected signing inputs", row[0])
		}

		opts := []schnorr.SignOption{schnorr.CustomNonce([32]byte(aux))}
		switch row[3] {
		case "default":
		case "cSHAKE128":
			opts = append(opts, schnorr.WithCSHAKE128())
		default:
			log.Fatalf("row %s, unknown signing method", row[0])
		}
		got, err := schnorr.Sign(key, msg, opts...)
		if err != nil || !bytes.Equal(got.Serialize(), wire) {
			log.Fatalf("row %s, signature mismatch", row[0])
		}
		counts[row[3]]++
	}

	fmt.Printf("Verified %d rows (%d accepted, %d rejected). Matched %d default and %d cSHAKE128 signatures.\n",
		accepted+rejected, accepted, rejected, counts["default"], counts["cSHAKE128"])
}
