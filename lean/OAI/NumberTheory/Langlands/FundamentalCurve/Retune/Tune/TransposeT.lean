module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.TransposeQ

/-! T-symbol comparison. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

namespace Tune
variable [Points k] [Points l] {e : Retag k l} {neg : Bool}
  (t : Tune e neg) {R S : CommAlgCat.{0} k}
  [HaveOmega k] [HaveOmega l]
  (d : Deco (e.al R)) {d' : Deco (e.al S)} {f : R ⟶ S}
open Deco

lemma paidSq {b c} (h : t.Prices b c) (x r) :
    (e.deco d).PaidSq b x r ↔ d.PaidSq c (t.square d x) r := by
  constructor
  · intro p
    induction p with
    | zero => rw [map_zero]; exact .zero
    | add _ _ p q => rw [map_add]; exact .add p q
    | sq a pos p =>
      rw [map_smul, square_sq, forms_symbol]
      exact .sq a pos ((h.tail ..).mp p)
  · suffices ∀ y r, d.PaidSq c y r → (e.deco d).PaidSq b ((t.square d).symm y) r by
      simpa only [LinearEquiv.symm_apply_apply] using this (t.square d x) r
    intro y s p
    induction p with
    | zero => rw [map_zero]; exact .zero
    | add _ _ p q => rw [map_add]; exact .add p q
    | @sq y a _ pos p =>
      obtain ⟨z,rfl⟩ := (t.symbol d).surjective y
      rw [map_smul, ← forms_symbol, ← square_sq, LinearEquiv.symm_apply_apply]
      exact .sq a pos ((h.tail ..).mpr p)

lemma tNull (x) :
    (e.deco d).TNull x ↔ d.TNull (fun i => t.transposeQ d (x i)) := by
  unfold Deco.TNull
  refine t.prices_bi.rel_exists fun _ _ h => and_congr (h.valid d)
    (exists_congr fun _ => and_congr .rfl (forall_congr' fun _ =>
      ex_of (t.square d).surjective fun y => and_congr (t.paidSq d h ..) ?_))
  rw [← (t.transposeQ d).injective.eq_iff, transposeQ_qsym]

def matchT : Match (tRaw k) (tRaw l) e.read (e.visit _) where
  change X := LinearEquiv.piCongrRight fun _ => t.transposeQ X.data
  natural f _ := funext fun _ => t.transposeQ_natural (arrow_hom (e.read.map f)) _
  null := t.tNull ..

def transposeT : (e.deco d).TSym ≃ₗ[ℝ] d.TSym :=
  t.matchT.equiv (booth d)

lemma transposeT_tsym (x) :
    t.transposeT d ((e.deco d).tsym x) = d.tsym (fun i => t.transposeQ d (x i)) :=
  t.matchT.equiv_π (booth d) x

lemma transposeT_tsq (x) :
    t.transposeT d ((e.deco d).tsq x) = d.tsq (fun i => t.square d (x i)) := by
  simp only [tsq_eq, transposeT_tsym, transposeQ_qsym]

variable {d} in
lemma transposeT_natural (h : (e.deco d).Hom (e.deco d') f) (x) :
    t.transposeT d' (h.tmap x) = (e.deco_hom.mp h).tmap (t.transposeT d x) :=
  (t.matchT.res_equiv (step h) x).symm

end Tune

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
