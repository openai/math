module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Model
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Rep
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Congr
public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Ink
import OAI.NumberTheory.Langlands.Partition

/-! Polynomial operators on the columns. Rotation of ink. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Rows

open ArithmeticGeometry.Langlands LinearAlgebra.Langlands
open Polynomial Module Word Twin Twin.Model

variable {G K : Type} [Group G] [TopologicalSpace G] [NontriviallyNormedField K]
  [LocalFld K] [IsUltrametricDist K]
  (R : Rows G K) {n : ℕ}

abbrev Vec (n : ℕ) := R.ι → Word K n

/-- Lift the regular action to columns by transpose. -/
def roll (n) (a : G) : End (Word K n) (R.Vec n) :=
  dotAdj (redLin n (R.act a))

lemma roll_one (x : R.Vec n) : R.roll n 1 x = x := by
  apply ext_dot
  intro y
  rw [roll, dot_dotAdj, map_one, show (1 : End K (R.ι → K)) = LinearMap.id from rfl,
    redLin_id, LinearMap.id_apply]

lemma roll_mul (a b) (x : R.Vec n) :
    R.roll n (a*b) x = R.roll n b (R.roll n a x) := by
  simp only [roll, map_mul, End.mul_eq_comp,
    redLin_comp (fun x => (R.norm_act a x).le) (fun x => (R.norm_act b x).le),
    dotAdj_comp, LinearMap.comp_apply]

lemma dot_roll (g a : G) (x : R.Vec n) :
    redVec n (R.row g) ⬝ᵥ R.roll n a x = redVec n (R.row (a*g)) ⬝ᵥ x := by
  rw [roll, dot_dotAdj, R.act_red]

def pulse (a : G) (p : Polynomial (integers K)) : End K (R.ι → K) :=
  aeval (R.act a) (p.map (algebraMap (integers K) K))

omit [LocalFld K] in
lemma pulse_C (a) (z : integers K) (v) :
    R.pulse a (C z) v = (z : K) • v := by
  rw [pulse, Polynomial.map_C, aeval_C]
  rfl

omit [LocalFld K] in
lemma pulse_X_mul (a p) :
    R.pulse a (X*p) = (R.act a).comp (R.pulse a p) := by
  rw [pulse, Polynomial.map_mul, Polynomial.map_X, map_mul, aeval_X]
  rfl

omit [LocalFld K] in
lemma pulse_add (a p q) : R.pulse a (p+q) = R.pulse a p + R.pulse a q := by
  rw [pulse, Polynomial.map_add, map_add]; rfl

omit [LocalFld K] in
lemma norm_pulse (a p) (v) : ‖R.pulse a p v‖ ≤ ‖v‖ := by
  induction p using Polynomial.induction_on with
  | C z =>
    rw [pulse_C, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) z.2
  | add p q hp hq =>
    rw [pulse_add, LinearMap.add_apply]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    rw [Pi.add_apply]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le
      ((norm_le_pi_norm _ _).trans hp) ((norm_le_pi_norm _ _).trans hq))
  | monomial n z h =>
    rwa [pow_succ, ← mul_assoc, mul_comm _ X, pulse_X_mul, LinearMap.comp_apply, R.norm_act]

def wave (n) (a : G) (p : Polynomial (integers K)) : End (Word K n) (R.Vec n) :=
  dotAdj (redLin n (R.pulse a p))

lemma dot_wave (a p) (x y) :
    y ⬝ᵥ R.wave n a p x = redLin n (R.pulse a p) y ⬝ᵥ x := dot_dotAdj ..

lemma wave_C (a z) (x : R.Vec n) :
    R.wave n a (C z) x = Word.mk n z • x := by
  apply ext_dot
  intro y
  obtain ⟨v,hv⟩ := exists_redVec y
  have h := hv.map (R.norm_pulse a (C z))
  rw [pulse_C] at h
  rw [dot_wave, h.unique (hv.smul (red_mk z)), smul_dotProduct, dotProduct_smul]

lemma wave_X_mul (a p) (x : R.Vec n) :
    R.wave n a (X*p) x = R.wave n a p (R.roll n a x) := by
  simp only [wave, roll, pulse_X_mul, redLin_comp
    (fun x => (R.norm_act a x).le) (R.norm_pulse a p),
    dotAdj_comp, LinearMap.comp_apply]

lemma wave_add (a p q) (x : R.Vec n) :
    R.wave n a (p+q) x = R.wave n a p x + R.wave n a q x := by
  apply ext_dot
  intro y
  obtain ⟨v,hv⟩ := exists_redVec y
  have h := (hv.map (R.norm_pulse a p)).add (hv.map (R.norm_pulse a q))
  rw [← LinearMap.add_apply, ← pulse_add] at h
  rw [dotProduct_add, dot_wave, dot_wave, dot_wave, ← add_dotProduct,
    h.unique (hv.map (R.norm_pulse a (p+q)))]

lemma wave_congr {a b} (h : R.Congr n a b) (p) (x : R.Vec n) :
    R.wave n a p x = R.wave n b p x := by
  have hr : R.roll n a = R.roll n b := congrArg dotAdj h.act
  induction p using Polynomial.induction_on generalizing x with
  | C => rw [wave_C, wave_C]
  | add p q hp hq => rw [wave_add, wave_add, hp, hq]
  | monomial k z ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ X, wave_X_mul, wave_X_mul, hr, ih]

abbrev duet := R.ι ⊕ R.ι

def unpair : ((R.ι → K) × (R.ι → K)) ≃ₗ[K] (R.duet → K) :=
  (LinearEquiv.sumArrowLequivProdArrow ..).symm

def splay : double R.rep ≃o Submodule K (R.duet → K) :=
  Submodule.orderIsoMapComapOfBijective R.unpair.toLinearMap R.unpair.bijective

omit [LocalFld K] [IsUltrametricDist K] in
lemma rk_splay (z) : rk (R.splay z) = rk z :=
  Model.rk_map (f:=R.unpair.toLinearMap) R.unpair.injective _

lemma same_splay (z : double R.rep) (x y x' y' : R.Vec n) :
    (ink n (R.splay z)).same (Sum.elim x y) (Sum.elim x' y') ↔
    ∀ a b, (a,b) ∈ z → ∀ u v, RedVec a u → RedVec b v →
      u ⬝ᵥ (x - x') + v ⬝ᵥ (y - y') = 0 := by
  have e (w : R.duet → Word K n) :
      w ⬝ᵥ (Sum.elim x y - Sum.elim x' y') =
        (w ∘ Sum.inl) ⬝ᵥ (x-x') + (w ∘ Sum.inr) ⬝ᵥ (y-y') := by
    rw [dotProduct, Fintype.sum_sum_type]
    rfl
  rw [same_ink, mem_wordAnn]
  constructor
  · intro h a b hab u v hu hv
    have hw : Sum.elim u v ∈ wordSub n (R.splay z) :=
      ⟨_, ⟨(a,b), hab, rfl⟩, by rintro (i|i); exact hu i; exact hv i⟩
    have := h _ hw
    rw [e] at this
    exact this
  · rintro h w ⟨_, ⟨⟨a,b⟩, hab, rfl⟩, hw⟩
    rw [e]
    exact h a b hab _ _ (fun i ↦ hw (.inl i)) (fun i ↦ hw (.inr i))

/-- Model ray. -/
def beam (a : G) (p : Polynomial (integers K)) : double R.rep :=
  graph (R.pulse a p)

lemma same_beam (a p) (x y x' y' : R.Vec n) :
    (ink n (R.splay (R.beam a p))).same (Sum.elim x y) (Sum.elim x' y') ↔
      y + R.wave n a p x = y' + R.wave n a p x' := by
  have e : y + R.wave n a p x - (y' + R.wave n a p x') =
      R.wave n a p (x-x') + (y-y') := by rw [map_sub]; abel
  rw [same_splay, ← sub_eq_zero, e]
  constructor
  · intro h
    apply ext_dot
    intro v
    obtain ⟨t,hv⟩ := exists_redVec v
    rw [dotProduct_add, dot_wave, dotProduct_zero]
    exact h _ _ ⟨t,rfl⟩ _ _ (hv.map (R.norm_pulse a p)) hv
  · intro h s t hst u v hu hv
    have he : R.pulse a p t = s := (mem_graph _ _).mp hst
    subst s
    rw [hu.unique (hv.map (R.norm_pulse a p)), ← dot_wave, ← dotProduct_add, h,
      dotProduct_zero]

lemma ink_beam_congr {a b} (h : R.Congr n a b) (p) :
    ink n (R.splay (R.beam a p)) = ink n (R.splay (R.beam b p)) := by
  ext x y
  have s (v : R.duet → Word K n) : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v :=
    funext (by rintro (_|_) <;> rfl)
  rw [← s x, ← s y, same_beam, same_beam, R.wave_congr h, R.wave_congr h]

lemma same_rear (x y x' y' : R.Vec n) :
    (ink n (R.splay (rear K R.rep))).same (Sum.elim x y) (Sum.elim x' y') ↔ y = y' := by
  have e : R.beam 1 (C 0) = rear K R.rep := by
    rw [beam, pulse, map_zero, Polynomial.map_zero, map_zero]
  rw [← e, same_beam, wave_C, wave_C, map_zero, zero_smul, zero_smul, add_zero, add_zero]

lemma roll_dot (g : G) (u x x' : R.Vec n) :
    u ⬝ᵥ (R.roll n g x - R.roll n g x') = redLin n (R.act g) u ⬝ᵥ (x-x') := by
  rw [← map_sub, roll, dot_dotAdj]

lemma spin_same (z : double R.rep) (g : G) (x y x' y' : R.Vec n) :
    (ink n (R.splay (spin R.rep g z))).same (Sum.elim x y) (Sum.elim x' y') ↔
    (ink n (R.splay z)).same
      (Sum.elim (R.roll n g x) (R.roll n g y)) (Sum.elim (R.roll n g x') (R.roll n g y')) := by
  rw [same_splay, same_splay]
  simp only [roll_dot]
  have he (t) := (R.norm_act g t).le
  constructor
  · intro h a b hab u v hu hv
    exact h _ _ ⟨(a,b),hab,rfl⟩ _ _ (hu.map he) (hv.map he)
  · rintro h a b ⟨⟨a',b'⟩, he', e⟩ u v hu hv
    change (R.act g a', R.act g b') = (a,b) at e
    cases e
    have ha := redVec_self (n:=n) (by simpa [R.norm_act] using hu.norm_le : ‖a'‖ ≤ 1)
    have hb := redVec_self (n:=n) (by simpa [R.norm_act] using hv.norm_le : ‖b'‖ ≤ 1)
    rw [hu.unique (ha.map he), hv.unique (hb.map he)]
    exact h a' b' he' _ _ ha hb

end OAI.NumberTheory.Langlands.WeightMonodromy.Rows
