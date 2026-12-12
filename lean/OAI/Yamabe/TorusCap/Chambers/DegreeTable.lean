module

public import OAI.Yamabe.TorusCap.Chambers.DegreeCertificate

/-!
The table records vanishing chambers and the chamber of multiplicity two. Integer
computations certify the comparisons and the cover of the angle box.
-/

namespace OAI

namespace Yamabe.TorusCap.Chambers.Certificate
open Yamabe.Monopole

-- Weights by type (t: trilinear, q: charged) and signs of coefficients
-- on (A,B,C) or (A,B,D), respectively.
def trilinearPPP : Weight := .inl (0, 0, 0)
def trilinearPPN : Weight := .inl (0, 0, 1)
def trilinearPNP : Weight := .inl (0, 1, 0)
def trilinearPNN : Weight := .inl (0, 1, 1)
def chargedPPP : Weight := .inr (0, 0, 0)
def chargedPPN : Weight := .inr (0, 0, 1)
def chargedP0P : Weight := .inr (0, 1, 0)
def chargedP0N : Weight := .inr (0, 1, 1)
def chargedPNP : Weight := .inr (0, 2, 0)
def chargedPNN : Weight := .inr (0, 2, 1)
def trilinearNNN : Weight := .inl (1, 1, 1)
def trilinearNNP : Weight := .inl (1, 1, 0)
def trilinearNPN : Weight := .inl (1, 0, 1)
def trilinearNPP : Weight := .inl (1, 0, 0)
def chargedNNN : Weight := .inr (1, 2, 1)
def chargedNNP : Weight := .inr (1, 2, 0)
def chargedN0N : Weight := .inr (1, 1, 1)
def chargedN0P : Weight := .inr (1, 1, 0)
def chargedNPN : Weight := .inr (1, 0, 1)
def chargedNPP : Weight := .inr (1, 0, 0)

/-!
## Ledger

Vanishing chambers in construction order. Each row begins with the interior sample.

* `leaf`: incident initial label.
* `wall`: center, axis (0-based), length and weights of string;
  current cut index (0 through length); sector row numbers in cut order
  (all but current already established).

Units: 1/24 turn.

Rows are organized in groups: an original (id), then its images under
D-reflection (D), reflection of B and C around 1/4 (BC), and composition
(BCD), skipping if the chamber is already included. Images of the
justifications refer to chambers by their row numbers as usual (it doesn't
matter if some samples differ after reflection). This just helps present
the data: all rows get checked individually.
-/

def exists_pathRelations : Fin 70 → Sample × Instruction 70 :=
  ![
    -- 0 id
    (⟨2, 4, 8, 4⟩, .leaf ⟨0, 6, 12, 6⟩),
    -- 1 D
    (⟨2, 4, 8, -4⟩, .leaf ⟨0, 6, 12, -6⟩),
    -- 2 BC
    (⟨2, 8, 4, 4⟩, .leaf ⟨0, 6, 0, 6⟩),
    -- 3 BCD
    (⟨2, 8, 4, -4⟩, .leaf ⟨0, 6, 0, -6⟩),
    -- 4 id
    (⟨6, 2, 2, 12⟩, .leaf ⟨6, 0, 0, 12⟩),
    -- 5 D
    (⟨6, 2, 2, -12⟩, .leaf ⟨6, 0, 0, -12⟩),
    -- 6 BC
    (⟨6, 10, 10, 12⟩, .leaf ⟨6, 12, 12, 12⟩),
    -- 7 BCD
    (⟨6, 10, 10, -12⟩, .leaf ⟨6, 12, 12, -12⟩),
    -- 8 id
    (⟨3, 3, 9, 12⟩, .leaf ⟨6, 0, 12, 12⟩),
    -- 9 D
    (⟨3, 3, 9, -12⟩, .leaf ⟨6, 0, 12, -12⟩),
    -- 10 BC
    (⟨3, 9, 3, 12⟩, .leaf ⟨6, 12, 0, 12⟩),
    -- 11 BCD
    (⟨3, 9, 3, -12⟩, .leaf ⟨6, 12, 0, -12⟩),
    -- 12 id
    (⟨9, 3, 3, 0⟩, .leaf ⟨12, 0, 6, 6⟩),
    -- 13 BC
    (⟨9, 9, 9, 0⟩, .leaf ⟨12, 12, 6, 6⟩),
    -- 14 id
    (⟨6, 2, 10, 0⟩, .leaf ⟨6, 0, 12, 0⟩),
    -- 15 BC
    (⟨6, 10, 2, 0⟩, .leaf ⟨6, 12, 0, 0⟩),
    -- 16 id
    (⟨10, 6, 10, 4⟩, .leaf ⟨12, 6, 12, 6⟩),
    -- 17 D
    (⟨10, 6, 10, -4⟩, .leaf ⟨12, 6, 12, -6⟩),
    -- 18 BC
    (⟨10, 6, 2, 4⟩, .leaf ⟨12, 6, 0, 6⟩),
    -- 19 BCD
    (⟨10, 6, 2, -4⟩, .leaf ⟨12, 6, 0, -6⟩),
    -- 20 id
    (⟨3, 6, 6, 6⟩, .wall ⟨⟨0, 2, 2, 2⟩, 0, 2, ![trilinearPPN, trilinearNPN]⟩ 1 ![0, 20, 2]),
    -- 21 D
    (⟨3, 6, 6, -6⟩, .wall ⟨⟨0, 2, 2, -2⟩, 0, 2, ![trilinearPPN, trilinearNPN]⟩ 1 ![1, 21, 3]),
    -- 22 id
    (⟨3, 3, 9, 0⟩, .wall ⟨⟨0, 2, 4, 0⟩, 0, 2, ![chargedP0P, chargedN0P]⟩ 1 ![1, 22, 0]),
    -- 23 BC
    (⟨3, 9, 3, 0⟩, .wall ⟨⟨0, 10, 8, 0⟩, 0, 2, ![chargedP0P, chargedN0P]⟩ 1 ![3, 23, 2]),
    -- 24 id
    (⟨3, 3, 3, 12⟩, .wall ⟨⟨2, 0, 2, 4⟩, 1, 2, ![trilinearPPN, trilinearPNN]⟩ 1 ![8, 24, 4]),
    -- 25 D
    (⟨3, 3, 3, -12⟩, .wall ⟨⟨2, 0, 2, -4⟩, 1, 2, ![trilinearPPN, trilinearPNN]⟩ 1 ![9, 25, 5]),
    -- 26 BC
    (⟨3, 9, 9, 12⟩, .wall ⟨⟨2, 12, 10, 4⟩, 1, 2, ![trilinearPNP, trilinearPPP]⟩ 1 ![10, 26, 6]),
    -- 27 BCD
    (⟨3, 9, 9, -12⟩, .wall ⟨⟨2, 12, 10, -4⟩, 1, 2, ![trilinearPNP, trilinearPPP]⟩ 1 ![11, 27, 7]),
    -- 28 id
    (⟨1, 3, 1, 8⟩, .wall ⟨⟨2, 2, 0, 8⟩, 2, 2, ![trilinearPNP, trilinearPNN]⟩ 0 ![28, 24, 4]),
    -- 29 D
    (⟨1, 3, 1, -8⟩, .wall ⟨⟨2, 2, 0, -8⟩, 2, 2, ![trilinearPNP, trilinearPNN]⟩ 0 ![29, 25, 5]),
    -- 30 BC
    (⟨1, 9, 11, 8⟩, .wall ⟨⟨2, 10, 12, 8⟩, 2, 2, ![trilinearPPN, trilinearPPP]⟩ 0 ![30, 26, 6]),
    -- 31 BCD
    (⟨1, 9, 11, -8⟩, .wall ⟨⟨2, 10, 12, -8⟩, 2, 2, ![trilinearPPN, trilinearPPP]⟩ 0 ![31, 27, 7]),
    -- 32 id
    (⟨9, 3, 3, 6⟩, .wall ⟨⟨12, 2, 2, 8⟩, 0, 2, ![chargedNPP, chargedPPP]⟩ 1 ![12, 32, 18]),
    -- 33 D
    (⟨9, 3, 3, -6⟩, .wall ⟨⟨12, 2, 2, -8⟩, 0, 2, ![chargedNPN, chargedPPN]⟩ 1 ![12, 33, 19]),
    -- 34 BC
    (⟨9, 9, 9, 6⟩, .wall ⟨⟨12, 10, 10, 8⟩, 0, 2, ![chargedNNP, chargedPNP]⟩ 1 ![13, 34, 16]),
    -- 35 BCD
    (⟨9, 9, 9, -6⟩, .wall ⟨⟨12, 10, 10, -8⟩, 0, 2, ![chargedNNN, chargedPNN]⟩ 1 ![13, 35, 17]),
    -- 36 id
    (⟨6, 2, 2, 8⟩, .wall ⟨⟨4, 0, 2, 4⟩, 1, 3, ![chargedPPN, chargedP0N, chargedPNN]⟩ 1 ![4, 36, 32, 12]),
    -- 37 D
    (⟨6, 2, 2, -8⟩, .wall ⟨⟨4, 0, 2, -4⟩, 1, 3, ![chargedPPP, chargedP0P, chargedPNP]⟩ 1 ![5, 37, 33, 12]),
    -- 38 BC
    (⟨6, 10, 10, 8⟩, .wall ⟨⟨4, 12, 10, 4⟩, 1, 3, ![chargedPNN, chargedP0N, chargedPPN]⟩ 1 ![6, 38, 34, 13]),
    -- 39 BCD
    (⟨6, 10, 10, -8⟩, .wall ⟨⟨4, 12, 10, -4⟩, 1, 3, ![chargedPNP, chargedP0P, chargedPPP]⟩ 1 ![7, 39, 35, 13]),
    -- 40 id
    (⟨2, 4, 1, 7⟩, .wall ⟨⟨0, 4, 2, 8⟩, 0, 2, ![chargedPNP, chargedNNP]⟩ 1 ![2, 40, 28]),
    -- 41 D
    (⟨2, 4, 1, -7⟩, .wall ⟨⟨0, 4, 2, -8⟩, 0, 2, ![chargedPNN, chargedNNN]⟩ 1 ![3, 41, 29]),
    -- 42 BC
    (⟨2, 8, 11, 7⟩, .wall ⟨⟨0, 8, 10, 8⟩, 0, 2, ![chargedPPP, chargedNPP]⟩ 1 ![0, 42, 30]),
    -- 43 BCD
    (⟨2, 8, 11, -7⟩, .wall ⟨⟨0, 8, 10, -8⟩, 0, 2, ![chargedPPN, chargedNPN]⟩ 1 ![1, 43, 31]),
    -- 44 id
    (⟨3, 3, 9, 6⟩, .wall ⟨⟨0, 2, 4, 4⟩, 0, 2, ![chargedPNP, chargedNNP]⟩ 1 ![0, 44, 8]),
    -- 45 D
    (⟨3, 3, 9, -6⟩, .wall ⟨⟨0, 2, 4, -4⟩, 0, 2, ![chargedPNN, chargedNNN]⟩ 1 ![1, 45, 9]),
    -- 46 BC
    (⟨3, 9, 3, 6⟩, .wall ⟨⟨0, 10, 8, 4⟩, 0, 2, ![chargedPPP, chargedNPP]⟩ 1 ![2, 46, 10]),
    -- 47 BCD
    (⟨3, 9, 3, -6⟩, .wall ⟨⟨0, 10, 8, -4⟩, 0, 2, ![chargedPPN, chargedNPN]⟩ 1 ![3, 47, 11]),
    -- 48 id
    (⟨4, 4, 4, 8⟩, .wall ⟨⟨4, 4, 0, 6⟩, 2, 2, ![trilinearPNP, trilinearPNN]⟩ 1 ![40, 48, 36]),
    -- 49 D
    (⟨4, 4, 4, -8⟩, .wall ⟨⟨4, 4, 0, -6⟩, 2, 2, ![trilinearPNP, trilinearPNN]⟩ 1 ![41, 49, 37]),
    -- 50 BC
    (⟨4, 8, 8, 8⟩, .wall ⟨⟨4, 8, 12, 6⟩, 2, 2, ![trilinearPPN, trilinearPPP]⟩ 1 ![42, 50, 38]),
    -- 51 BCD
    (⟨4, 8, 8, -8⟩, .wall ⟨⟨4, 8, 12, -6⟩, 2, 2, ![trilinearPPN, trilinearPPP]⟩ 1 ![43, 51, 39]),
    -- 52 id
    (⟨4, 2, 8, 2⟩, .wall ⟨⟨2, 0, 4, 2⟩, 1, 3, ![chargedPPN, chargedP0N, chargedPNN]⟩ 2 ![8, 44, 52, 14]),
    -- 53 D
    (⟨4, 2, 8, -2⟩, .wall ⟨⟨2, 0, 4, -2⟩, 1, 3, ![chargedPPP, chargedP0P, chargedPNP]⟩ 2 ![9, 45, 53, 14]),
    -- 54 BC
    (⟨4, 10, 4, 2⟩, .wall ⟨⟨2, 12, 8, 2⟩, 1, 3, ![chargedPNN, chargedP0N, chargedPPN]⟩ 2 ![10, 46, 54, 15]),
    -- 55 BCD
    (⟨4, 10, 4, -2⟩, .wall ⟨⟨2, 12, 8, -2⟩, 1, 3, ![chargedPNP, chargedP0P, chargedPPP]⟩ 2 ![11, 47, 55, 15]),
    -- 56 id
    (⟨9, 3, 9, 0⟩, .wall ⟨⟨2, 0, 2, 0⟩, 1, 2, ![trilinearPPN, trilinearPNN]⟩ 1 ![14, 56, 12]),
    -- 57 BC
    (⟨9, 9, 3, 0⟩, .wall ⟨⟨2, 12, 10, 0⟩, 1, 2, ![trilinearPNP, trilinearPPP]⟩ 1 ![15, 57, 13]),
    -- 58 id
    (⟨11, 5, 9, 0⟩, .wall ⟨⟨10, 2, 12, 0⟩, 2, 2, ![trilinearPPN, trilinearPPP]⟩ 2 ![14, 56, 58]),
    -- 59 BC
    (⟨11, 7, 3, 0⟩, .wall ⟨⟨10, 10, 0, 0⟩, 2, 2, ![trilinearPNP, trilinearPNN]⟩ 2 ![15, 57, 59]),
    -- 60 id
    (⟨10, 5, 10, 1⟩, .wall ⟨⟨12, 4, 10, 4⟩, 0, 2, ![chargedNPP, chargedPPP]⟩ 1 ![58, 60, 16]),
    -- 61 D
    (⟨10, 5, 10, -1⟩, .wall ⟨⟨12, 4, 10, -4⟩, 0, 2, ![chargedNPN, chargedPPN]⟩ 1 ![58, 61, 17]),
    -- 62 BC
    (⟨10, 7, 2, 1⟩, .wall ⟨⟨12, 8, 2, 4⟩, 0, 2, ![chargedNNP, chargedPNP]⟩ 1 ![59, 62, 18]),
    -- 63 BCD
    (⟨10, 7, 2, -1⟩, .wall ⟨⟨12, 8, 2, -4⟩, 0, 2, ![chargedNNN, chargedPNN]⟩ 1 ![59, 63, 19]),
    -- 64 id
    (⟨8, 4, 8, 4⟩, .wall ⟨⟨8, 4, 12, 2⟩, 2, 2, ![trilinearPPN, trilinearPPP]⟩ 1 ![52, 64, 60]),
    -- 65 D
    (⟨8, 4, 8, -4⟩, .wall ⟨⟨8, 4, 12, -2⟩, 2, 2, ![trilinearPPN, trilinearPPP]⟩ 1 ![53, 65, 61]),
    -- 66 BC
    (⟨8, 8, 4, 4⟩, .wall ⟨⟨8, 8, 0, 2⟩, 2, 2, ![trilinearPNP, trilinearPNN]⟩ 1 ![54, 66, 62]),
    -- 67 BCD
    (⟨8, 8, 4, -4⟩, .wall ⟨⟨8, 8, 0, -2⟩, 2, 2, ![trilinearPNP, trilinearPNN]⟩ 1 ![55, 67, 63]),
    -- 68 id
    (⟨9, 6, 6, 6⟩, .wall ⟨⟨12, 2, 10, 10⟩, 0, 2, ![trilinearNPP, trilinearPPP]⟩ 1 ![18, 68, 16]),
    -- 69 D
    (⟨9, 6, 6, -6⟩, .wall ⟨⟨12, 2, 10, -10⟩, 0, 2, ![trilinearNPP, trilinearPPP]⟩ 1 ![19, 69, 17])]

/-!
## Covering the small box

* `fork w n`: split by weight w, taking the ≥ n child first.
* `add w n args`: infer w ≥ n from stored bounds on args and the box.
* `leaf`: which chamber.
-/

def cover : Tree (Key 70) :=
  .fork chargedP0P 0
    (.add chargedPPP 0 [chargedP0P]
      (.add chargedPNP (-1) [chargedP0P]
        (.fork trilinearPNP 0
          (.add chargedPNN (-1) [trilinearPNP]
            (.fork chargedP0N 0
              (.add chargedPPN 0 [chargedP0N]
                (.fork trilinearPPP 1
                  (.add trilinearPPN 0 [trilinearPPP]
                    (.add trilinearNPP 0 [trilinearPPP]
                      (.fork chargedPPP 1
                        (.add chargedNPP 0 [chargedPPP]
                          (.fork chargedPPN 1
                            (.add chargedNPN 0 [chargedPPN] (.leaf (.row 13)))
                            (.fork chargedPNP 0 (.leaf (.row 16)) (.leaf (.row 34)))))
                        (.add chargedPPN 1 [trilinearPPP, trilinearPPP, trilinearPPP, trilinearPPP, chargedNNN]
                          (.add chargedNPN 0 [chargedPPN]
                            (.fork chargedPNN 0 (.leaf (.row 17)) (.leaf (.row 35))))))))
                  (.fork trilinearPPN 0
                    (.fork chargedPPP 1
                      (.add chargedNPP 0 [chargedPPP]
                        (.fork chargedPPN 1
                          (.add chargedNPN 0 [chargedPPN]
                            (.fork trilinearPNN 0 (.leaf (.row 59)) (.leaf (.row 57))))
                          (.fork trilinearPNN 0
                            (.fork chargedPNP 0 (.leaf (.row 18)) (.leaf (.row 62)))
                            (.fork chargedPNP 0 (.leaf (.row 68)) (.leaf (.row 66))))))
                      (.fork chargedPPN 1
                        (.add chargedNPN 0 [chargedPPN]
                          (.fork trilinearPNN 0
                            (.fork chargedPNN 0 (.leaf (.row 19)) (.leaf (.row 63)))
                            (.fork chargedPNN 0 (.leaf (.row 69)) (.leaf (.row 67)))))
                        (.fork trilinearPNN 0
                          (.fork chargedPNP 0
                            (.fork chargedPNN 0 (.leaf (.row 12)) (.leaf (.row 32)))
                            (.fork chargedPNN 0 (.leaf (.row 33)) (.leaf .secondary)))
                          (.fork chargedPNP 0
                            (.fork chargedPNN 0 (.leaf (.row 56)) (.leaf (.row 64)))
                            (.fork chargedPNN 0 (.leaf (.row 65)) (.leaf .primary))))))
                    (.add trilinearNPP 0 [trilinearNNP]
                      (.add chargedNNN (-1) [trilinearNNP]
                        (.add chargedNNP (-1) [trilinearNNP]
                          (.fork chargedPNP 0
                            (.fork chargedPNN 0 (.leaf (.row 14)) (.leaf (.row 52)))
                            (.fork chargedPNN 0 (.leaf (.row 53)) (.leaf (.row 22))))))))))
              (.add trilinearNNN (-1) [chargedN0P]
                (.add chargedNNP (-1) [chargedN0P]
                  (.add chargedNPP 0 [chargedN0P]
                    (.fork chargedPNP 0
                      (.add chargedNNN (-1) [chargedPNP, chargedN0P, chargedN0P]
                        (.fork trilinearPPN 0
                          (.fork trilinearPNN 0
                            (.fork chargedPPN 0 (.leaf (.row 36)) (.leaf (.row 4)))
                            (.fork chargedPPN 0 (.leaf (.row 48)) (.leaf (.row 24))))
                          (.add trilinearNPP 0 [trilinearNNP]
                            (.fork chargedPPN 0 (.leaf (.row 44)) (.leaf (.row 8))))))
                      (.add chargedPPN 0 [chargedNPN]
                        (.add trilinearNPP 0 [trilinearPNP, chargedN0P, chargedNPN]
                          (.fork trilinearPPN 0
                            (.fork chargedPPP 1 (.leaf (.row 50)) (.leaf (.row 20)))
                            (.add chargedNNN (-1) [trilinearNNP] (.leaf (.row 0))))))))))))
          (.add trilinearPPN 0 [trilinearNPN]
            (.add trilinearNNN (-1) [trilinearNPN]
              (.add trilinearNPP 0 [trilinearNPN]
                (.add chargedNPP 0 [chargedP0P, trilinearNPN, trilinearNPN]
                  (.fork chargedP0N 0
                    (.add chargedPPN 0 [chargedP0N]
                      (.add chargedPNN (-1) [chargedP0N]
                        (.add chargedNPN 0 [chargedP0N, trilinearNPN, trilinearNPN]
                          (.fork chargedPPP 1
                            (.fork chargedPPN 1 (.leaf (.row 15)) (.leaf (.row 54)))
                            (.fork chargedPPN 1 (.leaf (.row 55)) (.leaf (.row 23)))))))
                    (.add chargedNNP (-1) [chargedN0P]
                      (.fork chargedPPP 1
                        (.add chargedPPN 0 [chargedPPP]
                          (.add chargedNPN 0 [chargedPPP, chargedN0P, chargedN0P]
                            (.fork chargedPNN (-1) (.leaf (.row 46)) (.leaf (.row 10)))))
                        (.add chargedPNN (-1) [chargedNNN]
                          (.fork chargedPPN 0
                            (.fork chargedPNP 0 (.leaf (.row 40)) (.leaf (.row 2)))
                            (.add chargedPNP 0 [chargedNNP] (.leaf (.row 28)))))))))))))))
    (.add chargedPPN 0 [chargedN0N]
      (.add chargedP0N 0 [chargedN0N]
        (.add chargedPNN (-1) [chargedP0N]
          (.add trilinearNNN (-1) [chargedN0N]
            (.add chargedNNN (-1) [chargedN0N]
              (.add chargedNPN 0 [chargedN0N]
                (.fork trilinearPNP 0
                  (.add chargedPNP (-1) [trilinearPNP]
                    (.fork chargedPNN 0
                      (.add chargedNNP (-1) [chargedPNN, chargedN0N, chargedN0N]
                        (.fork trilinearPPN 0
                          (.fork trilinearPNN 0
                            (.fork chargedPPP 0 (.leaf (.row 37)) (.leaf (.row 5)))
                            (.fork chargedPPP 0 (.leaf (.row 49)) (.leaf (.row 25))))
                          (.add trilinearNPP 0 [trilinearNNP]
                            (.fork chargedPPP 0 (.leaf (.row 45)) (.leaf (.row 9))))))
                      (.add chargedPPP 0 [chargedNPP]
                        (.add trilinearNPP 0 [trilinearPNP, chargedN0N, chargedNPP]
                          (.fork trilinearPPN 0
                            (.fork chargedPPN 1 (.leaf (.row 51)) (.leaf (.row 21)))
                            (.add chargedNNP (-1) [trilinearNNP] (.leaf (.row 1))))))))
                  (.add trilinearPPN 0 [trilinearNPN]
                    (.add trilinearNPP 0 [trilinearNPN]
                      (.fork chargedPPN 1
                        (.add chargedPPP 0 [chargedPPN]
                          (.add chargedNPP 0 [chargedPPN, chargedN0N, chargedN0N]
                            (.fork chargedPNP (-1) (.leaf (.row 47)) (.leaf (.row 11)))))
                        (.add chargedPNP (-1) [chargedNNP]
                          (.fork chargedPPP 0
                            (.fork chargedPNN 0 (.leaf (.row 41)) (.leaf (.row 3)))
                            (.add chargedPNN 0 [chargedNNN] (.leaf (.row 29)))))))))))))))

/-!
## Verification

Complete the data with the primary and secondary chambers and the choice
of vanishing partner for their special wall comparison.
-/

def degreeTable : Data 70 where
  exists_pathRelations := exists_pathRelations
  primary := ⟨6, 6, 6, 0⟩
  secondary := ⟨8, 6, 1, 0⟩
  partner := 23
  tree := cover

theorem verified_rows : allFin degreeTable.rowCheck = true := by decide +kernel
theorem verified_special_wall : degreeTable.specialWallCheck = true := by decide +kernel
theorem verified_cover : degreeTable.tree.check degreeTable.sample Tree.start = true := by decide +kernel

public theorem exists_primary_chamber : ∃ b, Primary b :=
  degreeTable.primary_of_checks verified_rows verified_special_wall verified_cover

end Yamabe.TorusCap.Chambers.Certificate

end OAI
