module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Revel
public import OAI.NumberTheory.Langlands.Price.TangentDef
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.TriCat.TriBiprod
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Every bounded charge earns the salary

At fixed v the charge on its translates is additive in rank, by
orbit uniformity plus availability at every length. It is bounded
by mass times a constant. Hence linear.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Revel

open DG

variable {A : Ac.{0}} [Tensor A]

structure Weights (w : A → ℝ) : Prop where
  nonneg a : 0 ≤ w a
  one : w (tUnit A) = 1
  add a b : w (bip a b) = w a + w b
  full : ∀ r, 0 ≤ r → ∃ a, w a = r

variable {w : A → ℝ} (hw : Weights w)
include hw

private lemma linear (f : A → ℂ) (congr : ∀ {a b}, w a = w b → f a = f b)
    (add : ∀ a b, f (bip a b) = f a + f b)
    (M : ℝ) (bd : ∀ a, ‖f a‖ ≤ w a * M) (a : A) :
    f a = w a • f (tUnit A) := by
  let g a := f a - w a • f (tUnit A)
  let R := |M| + ‖f (tUnit A)‖
  have bounded (b : A) : ‖g b‖ ≤ R := by
    obtain ⟨n,hn⟩ := exists_nat_gt (w b)
    induction n generalizing b with
    | zero =>
      simp only [Nat.cast_zero] at hn
      exact absurd hn (not_lt.mpr (hw.nonneg _))
    | succ n ih =>
      rcases le_total (w b) 1 with h|h
      · refine (norm_sub_le ..).trans (add_le_add ((bd _).trans ?_) ?_)
        · exact (mul_le_mul_of_nonneg_left (le_abs_self _) (hw.nonneg _)).trans
            (mul_le_of_le_one_left (abs_nonneg _) h)
        · rw [norm_smul, Real.norm_of_nonneg (hw.nonneg _)]
          exact mul_le_of_le_one_left (norm_nonneg _) h
      · obtain ⟨c,hc⟩ := hw.full _ (sub_nonneg.mpr h)
        have e : w b = w (bip c (tUnit A)) := by rw [hw.add,hw.one,hc,sub_add_cancel]
        have : g b = g c := by
          unfold g
          rw [congr e, add, hc, sub_smul, one_smul]
          abel
        rw [this]
        exact ih c (by push_cast at hn; linarith)
  let s := Set.range fun b => ‖g b‖
  have bb : BddAbove s := ⟨R, by rintro _ ⟨b,rfl⟩; exact bounded b⟩
  have bnd b : ‖g b‖ ≤ sSup s := le_csSup bb ⟨b,rfl⟩
  have sup : sSup s ≤ sSup s / 2 := by
    refine csSup_le ⟨_,a,rfl⟩ ?_
    rintro _ ⟨b,rfl⟩
    have e : g (bip b b) = (2 : ℝ) • g b := by
      simp only [g, add, hw.add, add_smul, two_smul]; abel
    have h := bnd (bip b b)
    rw [e, norm_smul, Real.norm_of_nonneg (by norm_num)] at h
    linarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((bnd a).trans (by linarith)))

variable {ι : Type} {L : Lab ι} {V : L.Venue} {e : Performance V.C A}

lemma salary (h : V.Revel w e) {z} (hz : z ∈ L.tube)
    {χ : V.C.Obj → ℂ} (hx : (V.P.price z).BddCharge χ) (a : A) (v : V.C.Obj) :
    χ ((e.actor a).ob v) = w a • χ v := by
  let x := V.C.triCat.pack v
  obtain ⟨K,-,b⟩ := hx.bound
  refine (linear hw (fun a => χ (e.action x a)) ?_ ?_ (K * (V.P.price z).mass v) ?_ a).trans
    (congrArg (w a • ·) (hx.charge.iso (e.action.unit x).untri))
  · exact fun k => hx.charge.iso (h.uniform x k).some.untri
  · intro a b
    exact (hx.charge.iso ((e.action.left x).bipIso a b).untri).trans
      (hx.charge (V.C.triCat.biprod_tri _ _).ext)
  · intro a
    refine (b _).trans ?_
    erw [(h.factor a hz).mass]
    exact le_of_eq (mul_left_comm ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Revel
