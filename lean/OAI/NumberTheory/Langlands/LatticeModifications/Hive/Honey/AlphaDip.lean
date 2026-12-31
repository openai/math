module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.AlphaWax
import OAI.NumberTheory.Langlands.Place.Approximation
import OAI.NumberTheory.Langlands.AdeleStrongApproximation

/-!
# Select the scalar by approximation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey

open Matrix Period FieldSetup Rep

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F) (p : Nat.Primes)

private lemma cure {U : Set ℚ_[p.val]} (ho : IsOpen U) (hU : 1 ∈ U) (y : Fˣ) :
    ∃ t : ℚ, (t : ℚ_[p.val]) ∈ U ∧ ∀ z : Fˣ, z.val = t • y.val → Cured S p z := by
  classical
  let v := FinPlace.rat p.val
  let e : FiniteAdele ℚ := ⟨fun w => if w = v then 1 else 0, Filter.Eventually.of_forall <| by
    intro w
    change (if w = v then 1 else 0) ∈ w.toPlace.ring
    split
    · exact one_mem _
    · exact zero_mem _⟩
  let V := {x : FiniteAdele ℚ | v.toPlace.standardRat ℚ_[p.val] (x v) ∈ U ∧
      ∀ i j, (x - e) * Adele.finPart ℚ (cask S y i j) ∈ FiniteAdele.integral ℚ}
  have hop : IsOpen V := by
    unfold V
    rw [Set.ofPred_and]
    refine (ho.preimage ((Place.standardRat_isometry _ _).continuous.comp
      (RestrictedProduct.continuous_eval v))).inter ?_
    simp_rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      (FiniteAdele.isOpen_integral _).preimage
        ((continuous_id.sub continuous_const).mul continuous_const)
  have he : e ∈ V := by
    refine ⟨?_, fun _ _ => by simp⟩
    rwa [show e v = 1 from ite_eq_left rfl, map_one]
  obtain ⟨t, h, hc⟩ := (FiniteAdele.denseRange_algebraMap ℚ).exists_mem_open hop ⟨_, he⟩
  refine ⟨t, by simpa [FiniteAdele.algebraMap_apply] using h, ?_⟩
  intro z hz q hq i j
  rw [GeneralLinearGroup.map_apply, cask_smul S y z t hz, Matrix.smul_apply, smul_eq_mul,
    Adele.norm_padic]
  let w := FinPlace.rat q.val
  have hne : w ≠ v := fun E => hq (by simpa [w, v] using congrArg (fun u => u.p.val) E)
  have H := (FiniteAdele.mem_integral _ _).mp (hc i j) w
  rw [RestrictedProduct.mul_apply, RestrictedProduct.sub_apply,
    show e w = 0 from ite_eq_right hne, sub_zero] at H
  rw [← Adele.finPart_apply, map_mul, Adele.finPart_algebraMap, RestrictedProduct.mul_apply]
  exact H

variable {p}

def Mild (p : Nat.Primes) (x : F) : Prop :=
  ∀ v : AbovePrime F p, ‖algebraMap F v.val.Comp x‖ ≤ 1

def Low (v : AbovePrime F p) (x : F) : Prop :=
  ‖algebraMap F v.val.Comp x‖ < min 1 ‖(p.val : v.val.Comp)‖

lemma Low.ne {v : AbovePrime F p} {x : F} (h : Low v x) : x ≠ 1 := by
  rintro rfl
  simp [Low] at h

lemma Mild.sub {x : F} (h : Mild p x) : Mild p (1 - x) := by
  intro v
  rw [map_sub, map_one, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le norm_one.le ((norm_neg _).le.trans (h v)))

lemma dip (a b : AbovePrime F p) (hne : a ≠ b) :
    ∃ z w : Fˣ, z.val + w.val = 1 ∧ Cured S p z ∧
      Mild p (z : F) ∧ Mild p (w : F) ∧ Low a w ∧ Low b z := by
  classical
  let d : Axis F p := fun v => if v = a then 1 else 0
  let V := {x : Axis F p | ∀ v, ‖d v - x v‖ < min 1 ‖(p.val : v.val.Comp)‖}
  have ho : IsOpen V := by
    simp only [V, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun v =>
      isOpen_lt (continuous_const.sub (continuous_apply v)).norm continuous_const
  have hd : d ∈ V := by
    intro v
    rw [sub_self, norm_zero]
    exact lt_min one_pos (norm_pos_iff.mpr (by exact_mod_cast p.property.ne_zero))
  let j := algebraMap F (Axis F p)
  have hj : DenseRange j := Place.denseRange_pi _
    (fun _ _ he => Subtype.ext (Place.finite.inj he))
  have spec (x : F) (h : j x ∈ V) :
      x ≠ 0 ∧ 1 - x ≠ 0 ∧ Mild p x ∧ Low a (1 - x) ∧ Low b x := by
    have ha : Low a (1 - x) := by
      simpa [Low, j, d] using h a
    have hb : Low b x := by
      simpa [Low, j, d, hne.symm] using h b
    refine ⟨fun e => ha.ne (by rw [e, sub_zero]), sub_ne_zero.mpr (Ne.symm hb.ne), ?_, ha, hb⟩
    intro v
    change ‖j x v‖ ≤ 1
    rw [← sub_sub_cancel (d v) (j x v), sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le ?_ ((norm_neg _).le.trans (lt_min_iff.mp (h v)).1.le))
    by_cases e : v = a <;> simp [d, e]
  obtain ⟨y, hy⟩ := hj.exists_mem_open ho ⟨_, hd⟩
  obtain ⟨t, ht, hc⟩ := cure S p
    (ho.preimage (continuous_id.smul (continuous_const (y := j y))))
    (by simpa) (Units.mk0 y (spec _ hy).1)
  have hty : j (t • y) ∈ V := by
    have : j (t • y) = (t : ℚ_[p.val]) • j y := by
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      congr 1
      exact DFunLike.congr_fun
        (show j.comp (algebraMap ℚ F) =
          (algebraMap ℚ_[p.val] _).comp (algebraMap ℚ ℚ_[p.val]) from Subsingleton.elim _ _) t
    rw [this]
    exact ht
  obtain ⟨h1, h2, hm, ha, hb⟩ := spec _ hty
  exact ⟨Units.mk0 _ h1, Units.mk0 _ h2, add_sub_cancel .., hc _ rfl, hm, hm.sub, ha, hb⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey
