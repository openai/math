module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Single

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I J : Type} {M : Machine I} {p : Lamps M} {i : I} {n : ℕ}


abbrev Row (a : Batch M.N) (i : I) (J : Type) := J ≃ (a i).idx

def Stripe {a b : Batch M.N} (g : Tape M a b) (s : Row a i J) (t : Row b i J) :=
  ∀ j k, j ≠ k → (g.val i).at (s j) (t k) = 0

def tallyEdge {a b : Batch M.N} (g : Tape M a b) (P Q : Plate p)
    (R : Receipts M a) (T : Receipts M b) (i : I) :=
  (p i).ν (((g.map p i).push (P.claim R i)).defect (Q.claim T i))

/-- Edge certificate for price c on coordinate of weight w. -/
def OfferEdge {a b : Batch M.N} (g : Tape M a b) (P Q : Plate p)
    (R : Receipts M a) (T : Receipts M b) (i : I) (j : (a i).idx) (k : (b i).idx)
    (w c : ℝ) :=
  ∃ (Y : I → Tokens) (E : Battery M) (f : Op Y E) (X : M.N i) (A B : Tokens),
    PlaysEdge g f i X A B j k ∧ (M.bench i).rank X = w ∧
      (p i).ν (seamSigned P Q f i A B (R i j) (T i k)) = c

/-- Cube certificate. -/
def OfferBox {a : Vtx n → Batch M.N} (g : Tapes a) (P Q : Vtx n → Plate p)
    (R : ∀ v, Receipts M (a v)) (k : ℕ) (i : I) (j : ∀ v, (a v i).idx) (w c : ℝ) :=
  ∃ (Y : Fin n → I → Tokens) (E : Battery M) (f : ∀ d, Op (Y d) E)
    (X : M.N i) (A : Vtx n → Tokens),
    PlaysBox g f i X A j ∧ (M.bench i).rank X = w ∧
      (p i).ν (toothSigned P Q f i A (fun v => R v i (j v)) k) = c

/-- Annual cubical payroll. -/
structure Annual (p : Lamps M) : Prop where
  edge {J : Type} [Fintype J] {i : I} {a b} {g : Tape M a b}
    {s : Row a i J} {t : Row b i J} {P Q R T} {w c : J → ℝ} :
    (p i).Full → Stripe g s t →
      (∀ j, OfferEdge g P Q R T i (s j) (t j) (w j) (c j)) →
      tallyEdge (p := p) g P Q R T i = ∑ j, w j * c j
  cube {J : Type} [Fintype J] {i : I} {n : ℕ}
    {a : Vtx n → Batch M.N} {g : Tapes a} {s : ∀ v, Row (a v) i J}
    {P Q R k} {w c : J → ℝ} :
    (p i).Full → (∀ v t e, Stripe (g v t e) (s v) (s t)) →
      (∀ j, OfferBox g P Q R k i (fun v => s v j) (w j) (c j)) →
      (p i).ν (boxFee g P Q R k i) = ∑ j, w j * c j

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
