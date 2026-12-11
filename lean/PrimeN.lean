import Lucas
import Spec

-- The witnesses below are checked by Lucas primality in the Lean kernel.
namespace P521.Spec
open P521.Lucas
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

private theorem prime641 : Nat.Prime 641 := by
  apply certify 641 3
  · change (3 : ZMod 641) ^ 640 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 7 5 (by norm_num) ?_ ?_
  · change (3 : ZMod 641) ^ 320 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 5 1 1 (by norm_num) ?_ ?_
  · change (3 : ZMod 641) ^ 128 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime1283 : Nat.Prime 1283 := by
  apply certify 1283 2
  · change (2 : ZMod 1283) ^ 1282 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 641 (by norm_num) ?_ ?_
  · change (2 : ZMod 1283) ^ 641 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 641 1 1 prime641 ?_ ?_
  · change (2 : ZMod 1283) ^ 2 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime311 : Nat.Prime 311 := by
  apply certify 311 17
  · change (17 : ZMod 311) ^ 310 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 155 (by norm_num) ?_ ?_
  · change (17 : ZMod 311) ^ 155 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 5 1 31 (by norm_num) ?_ ?_
  · change (17 : ZMod 311) ^ 62 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 31 1 1 (by norm_num) ?_ ?_
  · change (17 : ZMod 311) ^ 10 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime877 : Nat.Prime 877 := by
  apply certify 877 2
  · change (2 : ZMod 877) ^ 876 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 2 219 (by norm_num) ?_ ?_
  · change (2 : ZMod 877) ^ 438 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 73 (by norm_num) ?_ ?_
  · change (2 : ZMod 877) ^ 292 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 73 1 1 (by norm_num) ?_ ?_
  · change (2 : ZMod 877) ^ 12 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime1458105463 : Nat.Prime 1458105463 := by
  apply certify 1458105463 3
  · change (3 : ZMod 1458105463) ^ 1458105462 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 729052731 (by norm_num) ?_ ?_
  · change (3 : ZMod 1458105463) ^ 729052731 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 5 3000217 (by norm_num) ?_ ?_
  · change (3 : ZMod 1458105463) ^ 486035154 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 11 1 272747 (by norm_num) ?_ ?_
  · change (3 : ZMod 1458105463) ^ 132555042 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 311 1 877 prime311 ?_ ?_
  · change (3 : ZMod 1458105463) ^ 4688442 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 877 1 1 prime877 ?_ ?_
  · change (3 : ZMod 1458105463) ^ 1662606 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime547 : Nat.Prime 547 := by
  apply certify 547 2
  · change (2 : ZMod 547) ^ 546 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 273 (by norm_num) ?_ ?_
  · change (2 : ZMod 547) ^ 273 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 91 (by norm_num) ?_ ?_
  · change (2 : ZMod 547) ^ 182 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 7 1 13 (by norm_num) ?_ ?_
  · change (2 : ZMod 547) ^ 78 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 13 1 1 (by norm_num) ?_ ?_
  · change (2 : ZMod 547) ^ 42 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime281 : Nat.Prime 281 := by
  apply certify 281 3
  · change (3 : ZMod 281) ^ 280 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 3 35 (by norm_num) ?_ ?_
  · change (3 : ZMod 281) ^ 140 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 5 1 7 (by norm_num) ?_ ?_
  · change (3 : ZMod 281) ^ 56 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 7 1 1 (by norm_num) ?_ ?_
  · change (3 : ZMod 281) ^ 40 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime593 : Nat.Prime 593 := by
  apply certify 593 3
  · change (3 : ZMod 593) ^ 592 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 4 37 (by norm_num) ?_ ?_
  · change (3 : ZMod 593) ^ 296 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 37 1 1 (by norm_num) ?_ ?_
  · change (3 : ZMod 593) ^ 16 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime1187 : Nat.Prime 1187 := by
  apply certify 1187 2
  · change (2 : ZMod 1187) ^ 1186 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 593 (by norm_num) ?_ ?_
  · change (2 : ZMod 1187) ^ 593 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 593 1 1 prime593 ?_ ?_
  · change (2 : ZMod 1187) ^ 2 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime157 : Nat.Prime 157 := by
  apply certify 157 5
  · change (5 : ZMod 157) ^ 156 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 2 39 (by norm_num) ?_ ?_
  · change (5 : ZMod 157) ^ 78 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 13 (by norm_num) ?_ ?_
  · change (5 : ZMod 157) ^ 52 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 13 1 1 (by norm_num) ?_ ?_
  · change (5 : ZMod 157) ^ 12 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime811 : Nat.Prime 811 := by
  apply certify 811 3
  · change (3 : ZMod 811) ^ 810 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 405 (by norm_num) ?_ ?_
  · change (3 : ZMod 811) ^ 405 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 4 5 (by norm_num) ?_ ?_
  · change (3 : ZMod 811) ^ 270 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 5 1 1 (by norm_num) ?_ ?_
  · change (3 : ZMod 811) ^ 162 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime186406729 : Nat.Prime 186406729 := by
  apply certify 186406729 7
  · change (7 : ZMod 186406729) ^ 186406728 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 3 23300841 (by norm_num) ?_ ?_
  · change (7 : ZMod 186406729) ^ 93203364 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 7766947 (by norm_num) ?_ ?_
  · change (7 : ZMod 186406729) ^ 62135576 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 61 1 127327 (by norm_num) ?_ ?_
  · change (7 : ZMod 186406729) ^ 3055848 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 157 1 811 prime157 ?_ ?_
  · change (7 : ZMod 186406729) ^ 1187304 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 811 1 1 prime811 ?_ ?_
  · change (7 : ZMod 186406729) ^ 229848 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime88599952463812275001 : Nat.Prime 88599952463812275001 := by
  apply certify 88599952463812275001 11
  · change (11 : ZMod 88599952463812275001) ^ 88599952463812275000 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 3 11074994057976534375 (by norm_num) ?_ ?_
  · change (11 : ZMod 88599952463812275001) ^ 44299976231906137500 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 3691664685992178125 (by norm_num) ?_ ?_
  · change (11 : ZMod 88599952463812275001) ^ 29533317487937425000 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 5 5 1181332699517497 (by norm_num) ?_ ?_
  · change (11 : ZMod 88599952463812275001) ^ 17719990492762455000 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 19 1 62175405237763 (by norm_num) ?_ ?_
  · change (11 : ZMod 88599952463812275001) ^ 4663155392832225000 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 281 1 221264787323 prime281 ?_ ?_
  · change (11 : ZMod 88599952463812275001) ^ 315302321935275000 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 1187 1 186406729 prime1187 ?_ ?_
  · change (11 : ZMod 88599952463812275001) ^ 74641914459825000 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 186406729 1 1 prime186406729 ?_ ?_
  · change (11 : ZMod 88599952463812275001) ^ 475304475000 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime1647781915921980690468599 : Nat.Prime 1647781915921980690468599 := by
  apply certify 1647781915921980690468599 13
  · change (13 : ZMod 1647781915921980690468599) ^ 1647781915921980690468598 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 823890957960990345234299 (by norm_num) ?_ ?_
  · change (13 : ZMod 1647781915921980690468599) ^ 823890957960990345234299 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 17 1 48464173997705314425547 (by norm_num) ?_ ?_
  · change (13 : ZMod 1647781915921980690468599) ^ 96928347995410628851094 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 547 1 88599952463812275001 prime547 ?_ ?_
  · change (13 : ZMod 1647781915921980690468599) ^ 3012398383769617350034 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 88599952463812275001 1 1 prime88599952463812275001 ?_ ?_
  · change (13 : ZMod 1647781915921980690468599) ^ 18598 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime191 : Nat.Prime 191 := by
  apply certify 191 19
  · change (19 : ZMod 191) ^ 190 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 95 (by norm_num) ?_ ?_
  · change (19 : ZMod 191) ^ 95 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 5 1 19 (by norm_num) ?_ ?_
  · change (19 : ZMod 191) ^ 38 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 19 1 1 (by norm_num) ?_ ?_
  · change (19 : ZMod 191) ^ 10 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime161969 : Nat.Prime 161969 := by
  apply certify 161969 3
  · change (3 : ZMod 161969) ^ 161968 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 4 10123 (by norm_num) ?_ ?_
  · change (3 : ZMod 161969) ^ 80984 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 53 1 191 (by norm_num) ?_ ?_
  · change (3 : ZMod 161969) ^ 3056 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 191 1 1 prime191 ?_ ?_
  · change (3 : ZMod 161969) ^ 848 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime131 : Nat.Prime 131 := by
  apply certify 131 2
  · change (2 : ZMod 131) ^ 130 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 65 (by norm_num) ?_ ?_
  · change (2 : ZMod 131) ^ 65 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 5 1 13 (by norm_num) ?_ ?_
  · change (2 : ZMod 131) ^ 26 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 13 1 1 (by norm_num) ?_ ?_
  · change (2 : ZMod 131) ^ 10 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime263 : Nat.Prime 263 := by
  apply certify 263 5
  · change (5 : ZMod 263) ^ 262 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 131 (by norm_num) ?_ ?_
  · change (5 : ZMod 263) ^ 131 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 131 1 1 prime131 ?_ ?_
  · change (5 : ZMod 263) ^ 2 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime113 : Nat.Prime 113 := by
  apply certify 113 3
  · change (3 : ZMod 113) ^ 112 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 4 7 (by norm_num) ?_ ?_
  · change (3 : ZMod 113) ^ 56 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 7 1 1 (by norm_num) ?_ ?_
  · change (3 : ZMod 113) ^ 16 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime227 : Nat.Prime 227 := by
  apply certify 227 2
  · change (2 : ZMod 227) ^ 226 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 113 (by norm_num) ?_ ?_
  · change (2 : ZMod 227) ^ 113 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 113 1 1 prime113 ?_ ?_
  · change (2 : ZMod 227) ^ 2 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime5449 : Nat.Prime 5449 := by
  apply certify 5449 7
  · change (7 : ZMod 5449) ^ 5448 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 3 681 (by norm_num) ?_ ?_
  · change (7 : ZMod 5449) ^ 2724 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 227 (by norm_num) ?_ ?_
  · change (7 : ZMod 5449) ^ 1816 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 227 1 1 prime227 ?_ ?_
  · change (7 : ZMod 5449) ^ 24 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime15601 : Nat.Prime 15601 := by
  apply certify 15601 23
  · change (23 : ZMod 15601) ^ 15600 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 4 975 (by norm_num) ?_ ?_
  · change (23 : ZMod 15601) ^ 7800 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 325 (by norm_num) ?_ ?_
  · change (23 : ZMod 15601) ^ 5200 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 5 2 13 (by norm_num) ?_ ?_
  · change (23 : ZMod 15601) ^ 3120 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 13 1 1 (by norm_num) ?_ ?_
  · change (23 : ZMod 15601) ^ 1200 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime233 : Nat.Prime 233 := by
  apply certify 233 3
  · change (3 : ZMod 233) ^ 232 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 3 29 (by norm_num) ?_ ?_
  · change (3 : ZMod 233) ^ 116 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 29 1 1 (by norm_num) ?_ ?_
  · change (3 : ZMod 233) ^ 8 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime370471 : Nat.Prime 370471 := by
  apply certify 370471 3
  · change (3 : ZMod 370471) ^ 370470 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 185235 (by norm_num) ?_ ?_
  · change (3 : ZMod 370471) ^ 185235 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 61745 (by norm_num) ?_ ?_
  · change (3 : ZMod 370471) ^ 123490 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 5 1 12349 (by norm_num) ?_ ?_
  · change (3 : ZMod 370471) ^ 74094 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 53 1 233 (by norm_num) ?_ ?_
  · change (3 : ZMod 370471) ^ 6990 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 233 1 1 prime233 ?_ ?_
  · change (3 : ZMod 370471) ^ 1590 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime109 : Nat.Prime 109 := by
  apply certify 109 6
  · change (6 : ZMod 109) ^ 108 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 2 27 (by norm_num) ?_ ?_
  · change (6 : ZMod 109) ^ 54 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 3 1 (by norm_num) ?_ ?_
  · change (6 : ZMod 109) ^ 36 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime241 : Nat.Prime 241 := by
  apply certify 241 7
  · change (7 : ZMod 241) ^ 240 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 4 15 (by norm_num) ?_ ?_
  · change (7 : ZMod 241) ^ 120 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 5 (by norm_num) ?_ ?_
  · change (7 : ZMod 241) ^ 80 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 5 1 1 (by norm_num) ?_ ?_
  · change (7 : ZMod 241) ^ 48 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime14461 : Nat.Prime 14461 := by
  apply certify 14461 2
  · change (2 : ZMod 14461) ^ 14460 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 2 3615 (by norm_num) ?_ ?_
  · change (2 : ZMod 14461) ^ 7230 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 1205 (by norm_num) ?_ ?_
  · change (2 : ZMod 14461) ^ 4820 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 5 1 241 (by norm_num) ?_ ?_
  · change (2 : ZMod 14461) ^ 2892 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 241 1 1 prime241 ?_ ?_
  · change (2 : ZMod 14461) ^ 60 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime229 : Nat.Prime 229 := by
  apply certify 229 6
  · change (6 : ZMod 229) ^ 228 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 2 57 (by norm_num) ?_ ?_
  · change (6 : ZMod 229) ^ 114 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 19 (by norm_num) ?_ ?_
  · change (6 : ZMod 229) ^ 76 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 19 1 1 (by norm_num) ?_ ?_
  · change (6 : ZMod 229) ^ 12 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime133279 : Nat.Prime 133279 := by
  apply certify 133279 3
  · change (3 : ZMod 133279) ^ 133278 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 66639 (by norm_num) ?_ ?_
  · change (3 : ZMod 133279) ^ 66639 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 22213 (by norm_num) ?_ ?_
  · change (3 : ZMod 133279) ^ 44426 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 97 1 229 (by norm_num) ?_ ?_
  · change (3 : ZMod 133279) ^ 1374 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 229 1 1 prime229 ?_ ?_
  · change (3 : ZMod 133279) ^ 582 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime659 : Nat.Prime 659 := by
  apply certify 659 2
  · change (2 : ZMod 659) ^ 658 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 329 (by norm_num) ?_ ?_
  · change (2 : ZMod 659) ^ 329 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 7 1 47 (by norm_num) ?_ ?_
  · change (2 : ZMod 659) ^ 94 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 47 1 1 (by norm_num) ?_ ?_
  · change (2 : ZMod 659) ^ 14 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime9227 : Nat.Prime 9227 := by
  apply certify 9227 2
  · change (2 : ZMod 9227) ^ 9226 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 4613 (by norm_num) ?_ ?_
  · change (2 : ZMod 9227) ^ 4613 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 7 1 659 (by norm_num) ?_ ?_
  · change (2 : ZMod 9227) ^ 1318 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 659 1 1 prime659 ?_ ?_
  · change (2 : ZMod 9227) ^ 14 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime421 : Nat.Prime 421 := by
  apply certify 421 2
  · change (2 : ZMod 421) ^ 420 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 2 105 (by norm_num) ?_ ?_
  · change (2 : ZMod 421) ^ 210 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 35 (by norm_num) ?_ ?_
  · change (2 : ZMod 421) ^ 140 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 5 1 7 (by norm_num) ?_ ?_
  · change (2 : ZMod 421) ^ 84 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 7 1 1 (by norm_num) ?_ ?_
  · change (2 : ZMod 421) ^ 60 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime65677 : Nat.Prime 65677 := by
  apply certify 65677 2
  · change (2 : ZMod 65677) ^ 65676 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 2 16419 (by norm_num) ?_ ?_
  · change (2 : ZMod 65677) ^ 32838 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 5473 (by norm_num) ?_ ?_
  · change (2 : ZMod 65677) ^ 21892 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 13 1 421 (by norm_num) ?_ ?_
  · change (2 : ZMod 65677) ^ 5052 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 421 1 1 prime421 ?_ ?_
  · change (2 : ZMod 65677) ^ 156 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime257 : Nat.Prime 257 := by
  apply certify 257 3
  · change (3 : ZMod 257) ^ 256 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 8 1 (by norm_num) ?_ ?_
  · change (3 : ZMod 257) ^ 128 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime1543 : Nat.Prime 1543 := by
  apply certify 1543 5
  · change (5 : ZMod 1543) ^ 1542 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 771 (by norm_num) ?_ ?_
  · change (5 : ZMod 1543) ^ 771 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 257 (by norm_num) ?_ ?_
  · change (5 : ZMod 1543) ^ 514 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 257 1 1 prime257 ?_ ?_
  · change (5 : ZMod 1543) ^ 6 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime92581 : Nat.Prime 92581 := by
  apply certify 92581 6
  · change (6 : ZMod 92581) ^ 92580 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 2 23145 (by norm_num) ?_ ?_
  · change (6 : ZMod 92581) ^ 46290 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 7715 (by norm_num) ?_ ?_
  · change (6 : ZMod 92581) ^ 30860 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 5 1 1543 (by norm_num) ?_ ?_
  · change (6 : ZMod 92581) ^ 18516 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 1543 1 1 prime1543 ?_ ?_
  · change (6 : ZMod 92581) ^ 60 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime10924559 : Nat.Prime 10924559 := by
  apply certify 10924559 7
  · change (7 : ZMod 10924559) ^ 10924558 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 5462279 (by norm_num) ?_ ?_
  · change (7 : ZMod 10924559) ^ 5462279 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 59 1 92581 (by norm_num) ?_ ?_
  · change (7 : ZMod 10924559) ^ 185162 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 92581 1 1 prime92581 ?_ ?_
  · change (7 : ZMod 10924559) ^ 118 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime3473195323567808068309 : Nat.Prime 3473195323567808068309 := by
  apply certify 3473195323567808068309 2
  · change (2 : ZMod 3473195323567808068309) ^ 3473195323567808068308 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 2 868298830891952017077 (by norm_num) ?_ ?_
  · change (2 : ZMod 3473195323567808068309) ^ 1736597661783904034154 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 2 96477647876883557453 (by norm_num) ?_ ?_
  · change (2 : ZMod 3473195323567808068309) ^ 1157731774522602689436 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 13 1 7421357528991042881 (by norm_num) ?_ ?_
  · change (2 : ZMod 3473195323567808068309) ^ 267168871043677543716 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 19 1 390597764683739099 (by norm_num) ?_ ?_
  · change (2 : ZMod 3473195323567808068309) ^ 182799753871989898332 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 59 1 6620301096334561 (by norm_num) ?_ ?_
  · change (2 : ZMod 3473195323567808068309) ^ 58867717348606916412 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 9227 1 717492261443 prime9227 ?_ ?_
  · change (2 : ZMod 3473195323567808068309) ^ 376416530136318204 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 65677 1 10924559 prime65677 ?_ ?_
  · change (2 : ZMod 3473195323567808068309) ^ 52882977656832804 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 10924559 1 1 prime10924559 ?_ ?_
  · change (2 : ZMod 3473195323567808068309) ^ 317925448850412 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime144471089338257942164514676806340723 : Nat.Prime 144471089338257942164514676806340723 := by
  apply certify 144471089338257942164514676806340723 11
  · change (11 : ZMod 144471089338257942164514676806340723) ^ 144471089338257942164514676806340722 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 72235544669128971082257338403170361 (by norm_num) ?_ ?_
  · change (11 : ZMod 144471089338257942164514676806340723) ^ 72235544669128971082257338403170361 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 2 8026171629903219009139704267018929 (by norm_num) ?_ ?_
  · change (11 : ZMod 144471089338257942164514676806340723) ^ 48157029779419314054838225602113574 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 11 1 729651966354838091739973115183539 (by norm_num) ?_ ?_
  · change (11 : ZMod 144471089338257942164514676806340723) ^ 13133735394387085651319516073303702 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 109 1 6694054737200349465504340506271 prime109 ?_ ?_
  · change (11 : ZMod 144471089338257942164514676806340723) ^ 1325422837965669194169859420241658 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 14461 1 462903999529793891536155211 prime14461 ?_ ?_
  · change (11 : ZMod 144471089338257942164514676806340723) ^ 9990394117852011767133301763802 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 133279 1 3473195323567808068309 prime133279 ?_ ?_
  · change (11 : ZMod 144471089338257942164514676806340723) ^ 1083974889804529912173070602318 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3473195323567808068309 1 1 prime3473195323567808068309 ?_ ?_
  · change (11 : ZMod 144471089338257942164514676806340723) ^ 41596016313258 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime20341 : Nat.Prime 20341 := by
  apply certify 20341 2
  · change (2 : ZMod 20341) ^ 20340 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 2 5085 (by norm_num) ?_ ?_
  · change (2 : ZMod 20341) ^ 10170 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 2 565 (by norm_num) ?_ ?_
  · change (2 : ZMod 20341) ^ 6780 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 5 1 113 (by norm_num) ?_ ?_
  · change (2 : ZMod 20341) ^ 4068 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 113 1 1 prime113 ?_ ?_
  · change (2 : ZMod 20341) ^ 180 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime10577321 : Nat.Prime 10577321 := by
  apply certify 10577321 17
  · change (17 : ZMod 10577321) ^ 10577320 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 3 1322165 (by norm_num) ?_ ?_
  · change (17 : ZMod 10577321) ^ 5288660 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 5 1 264433 (by norm_num) ?_ ?_
  · change (17 : ZMod 10577321) ^ 2115464 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 13 1 20341 (by norm_num) ?_ ?_
  · change (17 : ZMod 10577321) ^ 813640 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 20341 1 1 prime20341 ?_ ?_
  · change (17 : ZMod 10577321) ^ 520 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime6043 : Nat.Prime 6043 := by
  apply certify 6043 5
  · change (5 : ZMod 6043) ^ 6042 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 3021 (by norm_num) ?_ ?_
  · change (5 : ZMod 6043) ^ 3021 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 1007 (by norm_num) ?_ ?_
  · change (5 : ZMod 6043) ^ 2014 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 19 1 53 (by norm_num) ?_ ?_
  · change (5 : ZMod 6043) ^ 318 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 53 1 1 (by norm_num) ?_ ?_
  · change (5 : ZMod 6043) ^ 114 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime495527 : Nat.Prime 495527 := by
  apply certify 495527 5
  · change (5 : ZMod 495527) ^ 495526 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 247763 (by norm_num) ?_ ?_
  · change (5 : ZMod 495527) ^ 247763 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 41 1 6043 (by norm_num) ?_ ?_
  · change (5 : ZMod 495527) ^ 12086 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 6043 1 1 prime6043 ?_ ?_
  · change (5 : ZMod 495527) ^ 82 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime6937379 : Nat.Prime 6937379 := by
  apply certify 6937379 2
  · change (2 : ZMod 6937379) ^ 6937378 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 3468689 (by norm_num) ?_ ?_
  · change (2 : ZMod 6937379) ^ 3468689 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 7 1 495527 (by norm_num) ?_ ?_
  · change (2 : ZMod 6937379) ^ 991054 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 495527 1 1 prime495527 ?_ ?_
  · change (2 : ZMod 6937379) ^ 14 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime101785224689 : Nat.Prime 101785224689 := by
  apply certify 101785224689 3
  · change (3 : ZMod 101785224689) ^ 101785224688 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 4 6361576543 (by norm_num) ?_ ?_
  · change (3 : ZMod 101785224689) ^ 50892612344 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 7 1 908796649 (by norm_num) ?_ ?_
  · change (3 : ZMod 101785224689) ^ 14540746384 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 131 1 6937379 prime131 ?_ ?_
  · change (3 : ZMod 101785224689) ^ 776986448 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 6937379 1 1 prime6937379 ?_ ?_
  · change (3 : ZMod 101785224689) ^ 14672 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime181 : Nat.Prime 181 := by
  apply certify 181 2
  · change (2 : ZMod 181) ^ 180 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 2 45 (by norm_num) ?_ ?_
  · change (2 : ZMod 181) ^ 90 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 2 5 (by norm_num) ?_ ?_
  · change (2 : ZMod 181) ^ 60 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 5 1 1 (by norm_num) ?_ ?_
  · change (2 : ZMod 181) ^ 36 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime10861 : Nat.Prime 10861 := by
  apply certify 10861 2
  · change (2 : ZMod 10861) ^ 10860 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 2 2715 (by norm_num) ?_ ?_
  · change (2 : ZMod 10861) ^ 5430 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 905 (by norm_num) ?_ ?_
  · change (2 : ZMod 10861) ^ 3620 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 5 1 181 (by norm_num) ?_ ?_
  · change (2 : ZMod 10861) ^ 2172 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 181 1 1 prime181 ?_ ?_
  · change (2 : ZMod 10861) ^ 60 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime17293 : Nat.Prime 17293 := by
  apply certify 17293 7
  · change (7 : ZMod 17293) ^ 17292 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 2 4323 (by norm_num) ?_ ?_
  · change (7 : ZMod 17293) ^ 8646 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 1441 (by norm_num) ?_ ?_
  · change (7 : ZMod 17293) ^ 5764 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 11 1 131 (by norm_num) ?_ ?_
  · change (7 : ZMod 17293) ^ 1572 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 131 1 1 prime131 ?_ ?_
  · change (7 : ZMod 17293) ^ 132 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime8196883 : Nat.Prime 8196883 := by
  apply certify 8196883 2
  · change (2 : ZMod 8196883) ^ 8196882 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 4098441 (by norm_num) ?_ ?_
  · change (2 : ZMod 8196883) ^ 4098441 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 1366147 (by norm_num) ?_ ?_
  · change (2 : ZMod 8196883) ^ 2732294 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 79 1 17293 (by norm_num) ?_ ?_
  · change (2 : ZMod 8196883) ^ 103758 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 17293 1 1 prime17293 ?_ ?_
  · change (2 : ZMod 8196883) ^ 474 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime43800962361397 : Nat.Prime 43800962361397 := by
  apply certify 43800962361397 6
  · change (6 : ZMod 43800962361397) ^ 43800962361396 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 2 10950240590349 (by norm_num) ?_ ?_
  · change (6 : ZMod 43800962361397) ^ 21900481180698 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 3650080196783 (by norm_num) ?_ ?_
  · change (6 : ZMod 43800962361397) ^ 14600320787132 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 41 1 89026346263 (by norm_num) ?_ ?_
  · change (6 : ZMod 43800962361397) ^ 1068316155156 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 10861 1 8196883 prime10861 ?_ ?_
  · change (6 : ZMod 43800962361397) ^ 4032866436 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 8196883 1 1 prime8196883 ?_ ?_
  · change (6 : ZMod 43800962361397) ^ 5343612 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime193 : Nat.Prime 193 := by
  apply certify 193 5
  · change (5 : ZMod 193) ^ 192 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 6 3 (by norm_num) ?_ ?_
  · change (5 : ZMod 193) ^ 96 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 1 (by norm_num) ?_ ?_
  · change (5 : ZMod 193) ^ 64 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime127 : Nat.Prime 127 := by
  apply certify 127 3
  · change (3 : ZMod 127) ^ 126 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 63 (by norm_num) ?_ ?_
  · change (3 : ZMod 127) ^ 63 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 2 7 (by norm_num) ?_ ?_
  · change (3 : ZMod 127) ^ 42 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 7 1 1 (by norm_num) ?_ ?_
  · change (3 : ZMod 127) ^ 18 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime777241 : Nat.Prime 777241 := by
  apply certify 777241 7
  · change (7 : ZMod 777241) ^ 777240 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 3 97155 (by norm_num) ?_ ?_
  · change (7 : ZMod 777241) ^ 388620 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 2 10795 (by norm_num) ?_ ?_
  · change (7 : ZMod 777241) ^ 259080 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 5 1 2159 (by norm_num) ?_ ?_
  · change (7 : ZMod 777241) ^ 155448 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 17 1 127 (by norm_num) ?_ ?_
  · change (7 : ZMod 777241) ^ 45720 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 127 1 1 prime127 ?_ ?_
  · change (7 : ZMod 777241) ^ 6120 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime277 : Nat.Prime 277 := by
  apply certify 277 5
  · change (5 : ZMod 277) ^ 276 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 2 69 (by norm_num) ?_ ?_
  · change (5 : ZMod 277) ^ 138 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 23 (by norm_num) ?_ ?_
  · change (5 : ZMod 277) ^ 92 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 23 1 1 (by norm_num) ?_ ?_
  · change (5 : ZMod 277) ^ 12 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime17467 : Nat.Prime 17467 := by
  apply certify 17467 3
  · change (3 : ZMod 17467) ^ 17466 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 8733 (by norm_num) ?_ ?_
  · change (3 : ZMod 17467) ^ 8733 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 2911 (by norm_num) ?_ ?_
  · change (3 : ZMod 17467) ^ 5822 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 41 1 71 (by norm_num) ?_ ?_
  · change (3 : ZMod 17467) ^ 426 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 71 1 1 (by norm_num) ?_ ?_
  · change (3 : ZMod 17467) ^ 246 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime19353437 : Nat.Prime 19353437 := by
  apply certify 19353437 2
  · change (2 : ZMod 19353437) ^ 19353436 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 2 4838359 (by norm_num) ?_ ?_
  · change (2 : ZMod 19353437) ^ 9676718 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 277 1 17467 prime277 ?_ ?_
  · change (2 : ZMod 19353437) ^ 69868 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 17467 1 1 prime17467 ?_ ?_
  · change (2 : ZMod 19353437) ^ 1108 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime60018716061994831 : Nat.Prime 60018716061994831 := by
  apply certify 60018716061994831 7
  · change (7 : ZMod 60018716061994831) ^ 60018716061994830 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 30009358030997415 (by norm_num) ?_ ?_
  · change (7 : ZMod 60018716061994831) ^ 30009358030997415 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 10003119343665805 (by norm_num) ?_ ?_
  · change (7 : ZMod 60018716061994831) ^ 20006238687331610 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 5 1 2000623868733161 (by norm_num) ?_ ?_
  · change (7 : ZMod 60018716061994831) ^ 12003743212398966 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 7 1 285803409819023 (by norm_num) ?_ ?_
  · change (7 : ZMod 60018716061994831) ^ 8574102294570690 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 19 1 15042284727317 (by norm_num) ?_ ?_
  · change (7 : ZMod 60018716061994831) ^ 3158879792736570 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 777241 1 19353437 prime777241 ?_ ?_
  · change (7 : ZMod 60018716061994831) ^ 77220213630 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 19353437 1 1 prime19353437 ?_ ?_
  · change (7 : ZMod 60018716061994831) ^ 3101191590 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime4239602065187190872179 : Nat.Prime 4239602065187190872179 := by
  apply certify 4239602065187190872179 2
  · change (2 : ZMod 4239602065187190872179) ^ 4239602065187190872178 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 2119801032593595436089 (by norm_num) ?_ ?_
  · change (2 : ZMod 4239602065187190872179) ^ 2119801032593595436089 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 1 706600344197865145363 (by norm_num) ?_ ?_
  · change (2 : ZMod 4239602065187190872179) ^ 1413200688395730290726 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 61 1 11583612199965002383 (by norm_num) ?_ ?_
  · change (2 : ZMod 4239602065187190872179) ^ 69501673199790014298 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 193 1 60018716061994831 prime193 ?_ ?_
  · change (2 : ZMod 4239602065187190872179) ^ 21966850078690108146 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 60018716061994831 1 1 prime60018716061994831 ?_ ?_
  · change (2 : ZMod 4239602065187190872179) ^ 70638 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime7427946019382605513260578233234962521 : Nat.Prime 7427946019382605513260578233234962521 := by
  apply certify 7427946019382605513260578233234962521 3
  · change (3 : ZMod 7427946019382605513260578233234962521) ^ 7427946019382605513260578233234962520 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 3 928493252422825689157572279154370315 (by norm_num) ?_ ?_
  · change (3 : ZMod 7427946019382605513260578233234962521) ^ 3713973009691302756630289116617481260 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 5 1 185698650484565137831514455830874063 (by norm_num) ?_ ?_
  · change (3 : ZMod 7427946019382605513260578233234962521) ^ 1485589203876521102652115646646992504 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 43800962361397 1 4239602065187190872179 prime43800962361397 ?_ ?_
  · change (3 : ZMod 7427946019382605513260578233234962521) ^ 169584082607487634887160 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 4239602065187190872179 1 1 prime4239602065187190872179 ?_ ?_
  · change (3 : ZMod 7427946019382605513260578233234962521) ^ 1752038494455880 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime15994076126984618329123851002118749004583184815459808099 : Nat.Prime 15994076126984618329123851002118749004583184815459808099 := by
  apply certify 15994076126984618329123851002118749004583184815459808099 2
  · change (2 : ZMod 15994076126984618329123851002118749004583184815459808099) ^ 15994076126984618329123851002118749004583184815459808098 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 7997038063492309164561925501059374502291592407729904049 (by norm_num) ?_ ?_
  · change (2 : ZMod 15994076126984618329123851002118749004583184815459808099) ^ 7997038063492309164561925501059374502291592407729904049 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 10577321 1 756055154560621651225478124475883307530478880969 prime10577321 ?_ ?_
  · change (2 : ZMod 15994076126984618329123851002118749004583184815459808099) ^ 1512110309121243302450956248951766615060957761938 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 101785224689 1 7427946019382605513260578233234962521 prime101785224689 ?_ ?_
  · change (2 : ZMod 15994076126984618329123851002118749004583184815459808099) ^ 157135538835364080660253785237078134015172482 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 7427946019382605513260578233234962521 1 1 prime7427946019382605513260578233234962521 ?_ ?_
  · change (2 : ZMod 15994076126984618329123851002118749004583184815459808099) ^ 2153229989185356338 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511 : Nat.Prime 3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511 := by
  apply certify 3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511 19
  · change (19 : ZMod 3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511) ^ 3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304510 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 1818205312696312220175773953662751406475401343184357136637110745380778138929668932880354245117946270540652255 (by norm_num) ?_ ?_
  · change (19 : ZMod 3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511) ^ 1818205312696312220175773953662751406475401343184357136637110745380778138929668932880354245117946270540652255 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 5 1 363641062539262444035154790732550281295080268636871427327422149076155627785933786576070849023589254108130451 (by norm_num) ?_ ?_
  · change (19 : ZMod 3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511) ^ 727282125078524888070309581465100562590160537273742854654844298152311255571867573152141698047178508216260902 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 19 1 19139003291540128633429199512239488489214750980887969859338007846113454093996515082951097317031013374112129 (by norm_num) ?_ ?_
  · change (19 : ZMod 3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511) ^ 191390032915401286334291995122394884892147509808879698593380078461134540939965150829510973170310133741121290 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 263 1 72771875633232428263989351757564595016025669128851596423338432874956099216716787387646757859433510928183 prime263 ?_ ?_
  · change (19 : ZMod 3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511) ^ 13826656370314161370157976833937273053044877134481803320434302246241658851176189603652883993292367076354770 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 5449 1 13355088205768476466138622088009652232707959098706477596501822880336960766510696896246422804080291967 prime5449 ?_ ?_
  · change (19 : ZMod 3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511) ^ 667353757642250769012946945737842322068416716162362685497196089330437929502539523905433747519892189590990 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 15601 1 856040523413145084682944816871332109012752970880486994199206645749436623710704243077137542726767 prime15601 ?_ ?_
  · change (19 : ZMod 3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511) ^ 233088303659549031494875194367380476440664232188238848360632106324053347725103382203750303841798124548510 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 370471 1 2310681601024493373794291096661633728450413044153218454883666051457297936169644163988915577 prime370471 ?_ ?_
  · change (19 : ZMod 3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511) ^ 9815641778688816237577429562166816870823364545048638822672277967132532041264600645558514675199658113810 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 144471089338257942164514676806340723 1 15994076126984618329123851002118749004583184815459808099 prime144471089338257942164514676806340723 ?_ ?_
  · change (19 : ZMod 3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511) ^ 25170507414659969781441932696294530878923550180602860084235920605300519370 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 15994076126984618329123851002118749004583184815459808099 1 1 prime15994076126984618329123851002118749004583184815459808099 ?_ ?_
  · change (19 : ZMod 3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511) ^ 227359842264187168240537210063000478597512830243064490 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943 : Nat.Prime 3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943 := by
  apply certify 3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943 3
  · change (3 : ZMod 3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943) ^ 3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171942 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 1 1807597397440965005108471279551923796525132851586646191850685856175439463410830621877966917713448029209254879940085971 (by norm_num) ?_ ?_
  · change (3 : ZMod 3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943) ^ 1807597397440965005108471279551923796525132851586646191850685856175439463410830621877966917713448029209254879940085971 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3 2 200844155271218333900941253283547088502792539065182910205631761797271051490092291319774101968160892134361653326676219 (by norm_num) ?_ ?_
  · change (3 : ZMod 3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943) ^ 1205064931627310003405647519701282531016755234391097461233790570783626308940553747918644611808965352806169919960057314 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 11 1 18258559570110757627358295753049735318435685369562082745966523799751913771826571938161281997105535648578332120606929 (by norm_num) ?_ ?_
  · change (3 : ZMod 3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943) ^ 328654072261993637292449323554895235731842336652117489427397428395534447892878294886903075947899641674409978170924722 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 31 1 588985792584217987979299863001604365110828560308454282127952380637158508768599094779396193455017278986397810342159 (by norm_num) ?_ ?_
  · change (3 : ZMod 3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943) ^ 116619186931675161619901372874317664291944054941073947861334571366157384736182620766320446304093421239306766447747482 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 161969 1 3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511 prime161969 ?_ ?_
  · change (3 : ZMod 3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943) ^ 22320288418659928814877801055163936265892026888931168209357171510294432433500615820039228713067908417157047088518 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511 1 1 prime3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511 ?_ ?_
  · change (3 : ZMod 3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943) ^ 994165722 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

private theorem prime6864797660130609714981900799081393217269435300143305409394463459185543183397655394245057746333217197532963996371363321113864768612440380340372808892707005449 : Nat.Prime 6864797660130609714981900799081393217269435300143305409394463459185543183397655394245057746333217197532963996371363321113864768612440380340372808892707005449 := by
  apply certify 6864797660130609714981900799081393217269435300143305409394463459185543183397655394245057746333217197532963996371363321113864768612440380340372808892707005449 3
  · change (3 : ZMod 6864797660130609714981900799081393217269435300143305409394463459185543183397655394245057746333217197532963996371363321113864768612440380340372808892707005449) ^ 6864797660130609714981900799081393217269435300143305409394463459185543183397655394245057746333217197532963996371363321113864768612440380340372808892707005448 = 1
    reduce_mod_char
  refine P521.Lucas.take 2 3 858099707516326214372737599885174152158679412517913176174307932398192897924706924280632218291652149691620499546420415139233096076555047542546601111588375681 (by norm_num) ?_ ?_
  · change (3 : ZMod 6864797660130609714981900799081393217269435300143305409394463459185543183397655394245057746333217197532963996371363321113864768612440380340372808892707005449) ^ 3432398830065304857490950399540696608634717650071652704697231729592771591698827697122528873166608598766481998185681660556932384306220190170186404446353502724 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 7 1 122585672502332316338962514269310593165525630359701882310615418914027556846386703468661745470236021384517214220917202162747585153793578220363800158798339383 (by norm_num) ?_ ?_
  · change (3 : ZMod 6864797660130609714981900799081393217269435300143305409394463459185543183397655394245057746333217197532963996371363321113864768612440380340372808892707005449) ^ 980685380018658530711700114154484745324205042877615058484923351312220454771093627749293963761888171076137713767337617301980681230348625762910401270386715064 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 11 1 11144152045666574212632955842664599378684148214518352937328674446729777895126063951696522315476001944047019474628836560249780468526688929123981832618030853 (by norm_num) ?_ ?_
  · change (3 : ZMod 6864797660130609714981900799081393217269435300143305409394463459185543183397655394245057746333217197532963996371363321113864768612440380340372808892707005449) ^ 624072514557328155907445527189217565206312300013027764490405769016867562127059581295005249666656108866633090579214847373987706237494580030942982626609727768 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 1283 1 8686010947518764000493340485319251269434254259172527620677065040319390409295451248399471796941544773224489068299950553585175735406616468529993634152791 prime1283 ?_ ?_
  · change (3 : ZMod 6864797660130609714981900799081393217269435300143305409394463459185543183397655394245057746333217197532963996371363321113864768612440380340372808892707005449) ^ 5350582743671558624303897738956658781971500623650277014337072064836744492125997969014074626915991580306285266072769541008468253010475744614476078638119256 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 1458105463 1 5957052605541718624294970140523539941935087763382536356821169828042397512981165785810838702647083335990826795427725898030721345295869362317857 prime1458105463 ?_ ?_
  · change (3 : ZMod 6864797660130609714981900799081393217269435300143305409394463459185543183397655394245057746333217197532963996371363321113864768612440380340372808892707005449) ^ 4708025471632575396901795161219688275229674041858593193813761507857091941639378793168308530185664078766958159576803753538823939384993841381947287096 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 1647781915921980690468599 1 3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943 prime1647781915921980690468599 ?_ ?_
  · change (3 : ZMod 6864797660130609714981900799081393217269435300143305409394463459185543183397655394245057746333217197532963996371363321113864768612440380340372808892707005449) ^ 4166083869350854498586791068944823620942931357552596820305098954973694271292315253349654329419600683157636543108630210814256821981752 ≠ 1
    reduce_mod_char; decide
  refine P521.Lucas.take 3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943 1 1 prime3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943 ?_ ?_
  · change (3 : ZMod 6864797660130609714981900799081393217269435300143305409394463459185543183397655394245057746333217197532963996371363321113864768612440380340372808892707005449) ^ 1898873518475180724503002533770555108536 ≠ 1
    reduce_mod_char; decide
  exact P521.Lucas.done _ _

theorem prime_n : n.Prime := prime6864797660130609714981900799081393217269435300143305409394463459185543183397655394245057746333217197532963996371363321113864768612440380340372808892707005449

end P521.Spec
