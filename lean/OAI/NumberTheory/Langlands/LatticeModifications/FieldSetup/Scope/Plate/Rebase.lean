module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Factors
public import OAI.NumberTheory.Langlands.Fr.Trace
import OAI.NumberTheory.Langlands.AdelicRational

/-!
# Changing the representative of a label
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate

open Digit Matrix Period MGL

variable {p : Nat.Primes}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {a : S.QuakeShape} {s s' : Bool}
  (X : l.Plate a s) (Y : l.Plate a s') (d : S.Dial)

/-- The read before accounting for the label representative. -/
def peel : ∀ b, ℝ → Fr p (S.Idx b)
  | none, u =>
    GeneralLinearGroup.scalar _ (Coil.main d X.z u) *
      X.mainAt (Cursor.main (a.arr s) p d u)
  | some i, u => X.auxM d i u

lemma M_eq (b j u) :
    (X.path d b j).M u = Fr.rat (X.ref b) * X.peel d b (u+j) := by
  cases b
  · exact mul_assoc ..
  · rw [ref,map_one,one_mul]; rfl

lemma toAuto_adjusted : toAuto (X.adjusted d) = toAuto X.h := toAuto_split_mul ..

lemma log_adjusted :
    (logDet (X.adjusted d)).toAdd = logP p * X.degree + d.bias a.step := by
  simp [adjusted, logDet_split, adjust]
  ring

lemma eq_rat {x y : MGL S.n (Adele F)} (he : toAuto x = toAuto y)
    (h : (logDet x).toAdd = (logDet y).toAdd) :
    ∃ γ, y = MGL.rat γ * x := by
  obtain ⟨γ,t,rfl⟩ := toAuto_eq.mp he.symm
  have h' := Multiplicative.toAdd.injective h
  rw [map_mul,map_mul,logDet_split,logDet_rat,one_mul] at h'
  exact ⟨γ,by rw [show t = 1 from mul_right_cancel (h'.symm.trans (one_mul _).symm),map_one,mul_one]⟩

lemma Wp_adjusted [HaveRep] (q) :
    S.Wp q (X.adjusted d) = S.Wp q X.h :=
  S.Wp_congr q S.rep.split (fun i => by rw [adjusted,map_mul,eval_split_finite,one_mul])

variable [HaveRep]

lemma rational_cast (γ : MGL S.n F) :
    ∃ g, castQ ℝ g = S.infinityW (rat γ) ∧
      ∀ q : Nat.Primes, castQ ℚ_[q.val] g = S.Wp q (rat γ) := by
  obtain ⟨g,h⟩ := S.rep.rational γ
  refine ⟨g, ?_, fun q => ?_⟩
  · change _ = GeneralLinearGroup.map _ (S.W (rat γ))
    rw [←h]
    ext i j
    change algebraMap ℚ _ (g.val i j) = Adele.real (algebraMap ℚ _ (g.val i j))
    simp
  · change _ = GeneralLinearGroup.map _ (S.W (rat γ))
    rw [←h]
    ext i j
    change algebraMap ℚ _ (g.val i j) = Adele.padic _ (algebraMap ℚ _ (g.val i j))
    simp

variable {X Y d}

lemma rebase (he : toAuto X.h = toAuto Y.h) (hc : X.degree = Y.degree)
    (d : S.Dial) (b) :
    ∃ g, (X.traj d b).Λ.Gauge (Y.traj d b).Λ p g ∧
      castQ ℚ_[p.val] g * X.ref b = Y.ref b := by
  cases b with
  | some i =>
    exact ⟨1,Period.Gauge.refl _,by rw [map_one,one_mul]; rfl⟩
  | none =>
    obtain ⟨γ,hγ⟩ := eq_rat ((X.toAuto_adjusted d).trans (he.trans (Y.toAuto_adjusted d).symm))
      (by rw [log_adjusted,log_adjusted,hc])
    obtain ⟨g,hg,hq⟩ := rational_cast (S := S) γ
    have hv (q : Nat.Primes) : castQ ℚ_[q.val] g * S.Wp q X.h = S.Wp q Y.h := by
      rw [← X.Wp_adjusted d, ← Y.Wp_adjusted d, hγ,map_mul,hq]
    change ∃ g, (X.mainΛ d).Gauge (Y.mainΛ d) p g ∧ _
    refine ⟨g,⟨?_,?_⟩, hv p⟩
    · intro q _ _
      let q' : Nat.Primes := ⟨q,Fact.out⟩
      rw [X.main_fin d q', Y.main_fin d q', ← mul_assoc, hv q']
    · rw [Period.trans, main_real, main_real, inv_inv,hg,hγ,map_mul,
        ← mul_assoc (swell _ _) _ _, swell_comm, mul_assoc, mul_assoc, inv_mul_cancel]

lemma rebase_period (he : toAuto X.h = toAuto Y.h) (hc : X.degree = Y.degree)
    (d : S.Dial) (b m) :
    (X.period d b m).ml = (Y.period d b m).ml := by
  obtain ⟨g,hg,h⟩ := rebase he hc d b
  refine hg.ml ?_
  rw [rung,rung, ← mul_assoc, ((uniform_commute _).zpow_left _).symm.eq,mul_assoc,h]

lemma see_rebase (he : toAuto X.h = toAuto Y.h) (hc : X.degree = Y.degree)
    {b j D}
    (hm : ∀ u ∈ slit p, Fr.Mate (D * Real.exp (-u))
      (X.peel d b (u+j)) (Y.peel d b (u+j))) :
    (X.path d b j).See (Y.path d b j) 1 D := by
  obtain ⟨g,hg,h⟩ := rebase he hc d b
  refine ⟨g,⟨hg.1, fun u hu => ?_, fun u hu => ?_⟩,hg.2⟩
  · dsimp only
    rw [M_eq,M_eq,← mul_assoc,← map_mul,h]
    exact (hm u hu).1.left _
  · dsimp only
    rw [M_eq,M_eq,← mul_assoc,← map_mul,h]
    exact (hm u hu).2.left _

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate
