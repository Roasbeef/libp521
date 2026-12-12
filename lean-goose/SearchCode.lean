-- These two bodies extend the pinned slices package.
import Perennial.Code.slices

namespace Perennial.slices
noncomputable section
/-- Index returns the index of the first occurrence of v in s,
    or -1 if not present.

    go: slices.go:96:6 -/
noncomputable def Index.impl [GooseExts] [GoGlobalContext] (S E : go.GoType) : val :=
  (LamV "s"
  (Lam "v"
  (Let "$res0" (App (Val (GoInstruction (GoAlloc go.int))) (App (Val (GoInstruction (GoZeroVal go.int))) (Val #())))
  (Seq (App (Val exceptionDo)
  (Let "v" (App (Val (GoInstruction (GoAlloc E))) (Var "v"))
  (Let "s" (App (Val (GoInstruction (GoAlloc S))) (Var "s"))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (App (Val (GoInstruction (Convert go.untypedInt go.int))) (App (Val (GoInstruction (GoUnOp GoNeg go.untypedInt))) (Val #(1 : Int))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (Val doReturn)
  (Val #()))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.int))) (Pair (Var "$res0") (Var "$r0"))))))))
  (Let "$range" (App (Val (GoInstruction (GoLoad S))) (Var "s"))
  (Let "i" (App (Val (GoInstruction (GoAlloc go.int))) (App (Val (GoInstruction (GoZeroVal go.int))) (Val #())))
  (App (App (Val (slice.forRange E)) (Var "$range"))
  (Lam "$key"
  (Lam "$value"
  (App (App (Val exceptionSeq) (Lam BAnon
  (If (App (Val (GoInstruction (Convert go.untypedBool go.bool))) (App (Val (GoInstruction (GoOp GoEquals E))) (Pair (App (Val (GoInstruction (GoLoad E))) (Var "v")) (App (Val (GoInstruction (GoLoad E))) (App (Val (GoInstruction (IndexRef S))) (Pair (App (Val (GoInstruction (GoLoad S))) (Var "s")) (App (Val (GoInstruction (GoLoad go.int))) (Var "i"))))))))
  (Let "$r0" (App (Val (GoInstruction (GoLoad go.int))) (Var "i"))
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (Val doReturn)
  (Val #()))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.int))) (Pair (Var "$res0") (Var "$r0"))))))
  (App (Val doExecute)
  (Val #())))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.int))) (Pair (Var "i") (Var "$key"))))))))))))))
  (App (Val (GoInstruction (GoLoad go.int))) (Var "$res0"))))))

/-- Contains reports whether v is present in s.

    go: slices.go:117:6 -/
noncomputable def Contains.impl [GooseExts] [GoGlobalContext] (S E : go.GoType) : val :=
  (LamV "s"
  (Lam "v"
  (Let "$res0" (App (Val (GoInstruction (GoAlloc go.bool))) (App (Val (GoInstruction (GoZeroVal go.bool))) (Val #())))
  (Seq (App (Val exceptionDo)
  (Let "v" (App (Val (GoInstruction (GoAlloc E))) (Var "v"))
  (Let "s" (App (Val (GoInstruction (GoAlloc S))) (Var "s"))
  (Let "$r0" (App (Val (GoInstruction (GoOp GoGe go.int))) (Pair (Let "$a0" (App (Val (GoInstruction (GoLoad S))) (Var "s"))
  (Let "$a1" (App (Val (GoInstruction (GoLoad E))) (Var "v"))
  (App (App (App (Val (GoInstruction (FuncResolve Index' [S, E]))) (Val #())) (Var "$a0")) (Var "$a1")))) (Val #(W64 0))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (Val doReturn)
  (Val #()))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.bool))) (Pair (Var "$res0") (Var "$r0")))))))))
  (App (Val (GoInstruction (GoLoad go.bool))) (Var "$res0"))))))

end
end Perennial.slices
