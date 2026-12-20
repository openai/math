module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Tilt
public import OAI.NumberTheory.RankCircuits.LT.Arch.Combo
public import OAI.NumberTheory.RankCircuits.LT.Amp.Bank

/-!
# Killing via synchronized tilts and the beat

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

namespace Chimes

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

open Amp

lemma arch_commute (v w : Spot K none) (h j : Knob) : Commute (h.ade v) (j.ade w) := by
  rcases eq_or_ne v w with rfl|ne
  · exact h.commute_ade v j
  · have m : v.place ≠ w.place := by simpa [Spot.place]
    exact (Ade.placeG K).send_amp_commute m _ _

lemma beat_commute (v : Spot K (some p)) (w : Spot K none) (h : Knob) :
    Commute (beat v) (h.ade w) := by
  have ne : v.place ≠ w.place := by simp [Spot.place]
  have c (A : Amp (GL2 v.F)) : Commute (A.push v.place.postG) (h.ade w) :=
    (Ade.placeG K).send_amp_commute ne _ _
  have t : Commute v.T (h.ade w) := by
    rw [Spot.T, Spot.P, Spot.eK, ← Place.postG_diagA,
      ← push_point v.place.continuous_postG]
    exact (((c _).mul_left (c _)).mul_left (c _)).smul_left _
  have s := t.star_star
  rw [Knob.star_ade] at s
  exact (t.add_left s).smul_left _

variable {ι : Type} [Fintype ι]

lemma Killer.mutes {b : Chimes ι} {step : ι → ℝ} (kill : b.Killer step)
    {S : Set Nat.Primes} {w : Windows K} {Z : Set (Ade K)ˣ}
    {r : ι → Spot K none} {v : Spot K (some p)}
    (good : Good K p) (cp : v.P ∈ Z)
    (ca : ∀ i (z : (r i).Fˣ), IsSquare (z : (r i).F) → (r i).place.postU z ∈ Z)
    (x : ∀ i, (r i).Fˣ)
    (sq : ∀ i, IsSquare (x i))
    (st : ∀ i, step i = logSize ((r i).place.postU (x i)))
    (hr : (∏ i, (r i).place.postU (x i)) * v.P ∈ rest S w) :
    b.Mutes S w Z r v := by
  intro f cf up diag cent ball gv bv
  funext g
  have L : Level S w f := ⟨cf,up,diag,gv,bv⟩
  let X (n : ι → ℤ) := ∏ i, (r i).place.postU (x i) ^ n i
  have add n m : X (n+m) = X n * X m := by simp [X,zpow_add,Finset.prod_mul_distrib]
  have zero : X 0 = 1 := by simp [X]
  have sub n m : X (n-m) = X n * (X m)⁻¹ := by rw [← mul_left_inj (X m), ← add]; simp
  have xt i m : X (tooth i m) = (r i).place.postU (x i ^ m) := by
    classical
    unfold X
    rw [Finset.prod_eq_single i, map_zpow]
    · simp [tooth]
    · intro _ _ ne; simp [tooth,ne]
    · simp
  let A (k : ι × Knob) := k.2.ade (r k.1)
  let eval (P : Amp (GL2 (Ade K))) n := P.act (tilt (X n) f) g
  refine Eq.trans ?_ (kill (beat v) A eval (fun k => beat_commute ..)
    (fun k j => arch_commute ..) ?_ ?_)
  · simp only [eval,zero,tilt_one,total,Amp.act,A,Amp.sum_apply,Amp.smul_apply]
  · intro P n
    have h := beat_act L good (cent _ cp) ball
      (show X 1 * v.P ∈ rest S w by simpa [X])
    unfold eval
    rw [add,sub,mul_act _ _ (by fun_prop),tilt_act _ _ cf,h,
      tilt_add, ← tilt_mul, ← tilt_mul, act_add _ (by fun_prop) (by fun_prop)]
    rfl
  · intro P n i m h' h sh
    rw [st, ← logSize_zpow, ← map_zpow] at sh
    have H := side_ade L (fun z hz => cent _ (ca i z hz)) ((sq i).zpow m) sh
    have E (B : Amp (GL2 (Ade K))) y :
        (P * B).act (tilt y f) = P.act (tilt y (B.act f)) := by
      rw [mul_act _ _ (by fun_prop),tilt_act _ _ cf]
    simp only [eval,A,E]
    rw [H,add,sub,xt,tilt_smul,tilt_add, ← tilt_mul, ← tilt_mul,
      act_smul _ _ (by fun_prop),act_add _ (by fun_prop) (by fun_prop),
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← div_eq_inv_mul]

end Chimes
end Arch
end OAI.NumberTheory.RankCircuits.LT
