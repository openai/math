module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Single
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
public import OAI.NumberTheory.Langlands.LatticeModifications.BrokerLoft
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Tightening the fastest scanner cube

Replace the offset region just on the fastest badge by a canonical one.
Not a retiling: this may use a vanishing fraction of the volume that
was there.

In our setting the rank unit has inverse cube measure
at the fastest badge in the prefactor, cancelling the factor in its cost.
For a single microscope this cancellation is exact, at **every** index,
on the fixed badge of lowest exponent; so the tightening leaves the unit
exactly unchanged. Nor does it affect the cut attached to each pose.
It affects which poses are allowed; we use eventual inclusion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gauze

def narrow (x : Badge → Chip) (a b : Badge) : Chip :=
  { x b with radius := if b = a then none else (x b).radius }

lemma bronze (x : Badge → Chip) (a : Badge) : (narrow x a a).Bronze := by
  unfold Chip.Bronze
  simp [narrow]

lemma narrow_eq (x : Badge → Chip) {a b : Badge} (h : b ≠ a) : narrow x a b = x b := by
  simp [narrow, h]

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I} {r : Station I l y} {A : Badges} {a : Badge}

abbrev tighten (r : Station I l y) (a : Badge) : Station I l y :=
  { r with x := narrow r.x a }

lemma whole {j} (slots : A.slots = {j}) : A.atSlot j = A := by
  ext b
  rw [Badges.mem_atSlot]
  refine and_iff_left_of_imp fun hb => ?_
  have mem : b.slot ∈ A.slots := Finset.mem_image_of_mem _ hb
  exact Finset.mem_singleton.mp (slots ▸ mem)

/-- First badge of a single-microscope word. -/
structure First (U : UFrame I) (r : Station I l y) (A : Badges) (a : Badge) : Prop where
  single : Stack.Single r A
  fast : FastestChip U A r.x (Function.swap r.micro) a

lemma exists_first {j} (slots : A.slots = {j}) (single : Stack.Single r A)
    (valid : r.Valid U A) : ∃ a, First U r A a := by
  obtain ⟨a, ha⟩ := valid.flight.fastest (show j ∈ A.slots by simp [slots])
  rw [whole slots] at ha
  exact ⟨a, single, ha⟩

namespace First

variable (h : First U r A a)
include h

lemma expo {b} (hb : b ∈ A) (ne : b ≠ a) : (r.x a).expo < (r.x b).expo := by
  rcases h.fast.2 b hb ne with h' | h'
  · exact h'.2
  · rw [show Function.swap r.micro a = Function.swap r.micro b
      from funext fun i => h.single.equal i _ _] at h'
    exact (FasterMicro.not_self _ _ h').elim

lemma mild : (r.x a).expo < 1 := by
  obtain ⟨b, hb, lt⟩ := h.single.mild
  rcases eq_or_ne b a with rfl | ne
  · exact lt
  · exact (h.expo hb ne).trans lt

lemma speed (i) (b) (hb : b ∈ A) (ne : b ≠ a) :
    (r.x b).speed (r.micro i b) < (r.x a).speed (r.micro i a) := by
  rw [h.single.equal i b a]
  unfold Chip.speed Chip.amp
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_exponent_lt (r.micro i a).lg_gt (neg_lt_neg (h.expo hb ne)))
    (by positivity)

omit h in
private lemma cancel (q : Gears) (d) (ratio : Badge → ℝ) (x : Badge → Chip) (m : Badge → Micro)
    (ha : a ∈ A)
    (lt : ∀ b ∈ A, b ≠ a → (x b).speed (m b) < (x a).speed (m a)) :
    q.unit d A ratio x m =
      (ratio a * (x a).speed (m a) ^ d * (m a).mass * q.density (x a) (m a)) *
      ∏ b ∈ A.erase a, q.cost (x b) (m b) := by
  rw [q.unit_eq d ratio x m ha lt, ← Finset.mul_prod_erase _ _ ha, ← mul_assoc]
  congr 1
  unfold Gears.boost Gears.cost
  have : q.mu (x a) (m a) ≠ 0 := (q.mu_pos ..).ne'
  field_simp

lemma unit {j} (slots : A.slots = {j}) (q : Gears) (i) :
    (tighten r a).unit q A i = r.unit q A i := by
  unfold Station.unit Badges.unit
  simp only [slots, Finset.prod_singleton, whole slots]
  refine (cancel _ _ _ (narrow r.x a) (r.micro i) h.fast.1 (h.speed i)).trans ?_
  refine Eq.trans ?_ (cancel _ _ _ _ _ h.fast.1 (h.speed i)).symm
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun b hb =>
    congrArg (fun x => q.cost x (r.micro i b)) (narrow_eq _ (Finset.mem_erase.mp hb).1))

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]

lemma capsule {j} (slots : A.slots = {j}) (D : ∀ i, Vox R p (C i)) (q : Gears) :
    (tighten r a).capsule D q ⊤ A = r.capsule D q ⊤ A := by
  unfold Station.capsule
  rw [Capsule.mk.injEq]
  refine ⟨rfl, .refl _, rfl, funext fun i => ?_⟩
  simpa only [Reserve.top_unit] using h.unit slots q i

end First

open Filter _root_.Topology

private lemma exterior_lip {H : Type} [Group H] [TopologicalSpace H] {d : ℕ}
    {C D : CubeChart H d} (h : C.Coupled D) :
    ∃ B > 0, ∀ᶠ g in 𝓝 1, ‖C.coord g‖ ≤ B * ‖D.coord g‖ := by
  obtain ⟨L, _, A, hA, r⟩ := h.shape
  let M := L.toContinuousLinearEquiv.toContinuousLinearMap
  have t : Tendsto (fun g => ‖D.coord g‖) (𝓝 1) (𝓝 0) := by
    simpa using h.interior.tendsto_coord.norm
  refine ⟨A + ‖M‖, by positivity, ?_⟩
  filter_upwards [r, t.eventually (gt_mem_nhds one_pos)] with g hg sg
  have a := (norm_sub_norm_le _ (M (D.coord g))).trans hg
  refine (sub_le_iff_le_add.mp a).trans ?_
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_of_le_one_right (norm_nonneg _) sg.le) hA.le)
    (M.le_opNorm _)

private lemma finer_cube (lie : S.OkLie) {m : I → Micro} {x y : Chip} (can : x.radius = none)
    (big : BigMicro U m)
    (lt : x.expo < y.expo) :
    ∀ᶠ i in U.f, (S.chartAt x.style).cube (x.side (m i)) ⊆
      (S.chartAt y.style).cube (y.side (m i)) := by
  rw [show S.chartAt x.style = S.chart by unfold Chip.style; rw [can]; rfl]
  have h := lie.coupled y.style
  obtain ⟨B, hB, lip⟩ := exterior_lip h
  have s : Tendsto (fun i => x.side (m i)) U.f (𝓝 0) :=
    squeeze_zero (fun _ => by positivity)
      (fun i => le_div_self (by positivity) (by positivity) (x.eta_le_one _))
      (big.thin x)
  have w : Slimmer U x m y m := (FasterChip.same lt).slimmer big can
  have b : Tendsto (fun i => B * (x.side (m i) / y.side (m i))) U.f (𝓝 0) := by
    simpa only [mul_zero] using w.side.const_mul B
  filter_upwards [s.eventually h.interior.bound, s.eventually (h.interior.near_cube lip),
    s.eventually (h.interior.near_cube h.exterior.test), b.eventually (gt_mem_nhds one_pos)]
    with i bd l test small g hg
  -- Exterior coordinate norm ≤ B times interior, thus ≤ B times half x-side.
  refine test _ hg _ ((l _ hg).trans ((mul_le_mul_of_nonneg_left (bd _ hg) hB.le).trans ?_))
  change B * (_ / _) < 1 at small
  rw [← mul_div_assoc, div_lt_one (y.side_pos _)] at small
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right small.le (by norm_num)

private lemma subcube (lie : S.OkLie) {m : I → Micro} {x : Chip} (big : BigMicro U m)
    (mild : x.expo < 1) :
    let y := { x with radius := none }
    ∀ᶠ i in U.f, (S.chartAt y.style).cube (y.side (m i)) ⊆
      (S.chartAt x.style).cube (x.side (m i)) := by
  rcases x with ⟨w, t, pos, lo, hi, _|k⟩
  · exact .of_forall fun _ => .rfl
  · -- Compare instead to the same custom cube with chip exponent 1.
    intro y
    let z : Chip := ⟨w, 1, pos, by norm_num, le_rfl, some k⟩
    exact finer_cube lie (x := y) (y := z) rfl big mild

lemma eventual_inside (lie : S.OkLie) (big : BigMicro U (fun i => r.micro i a))
    (mild : (r.x a).expo < 1) :
    ∀ᶠ i in U.f, ∀ P : r.poses A i,
      P.Inside (tighten r a).x (r.micro i) A → P.Inside r.x (r.micro i) A := by
  filter_upwards [subcube lie big mild] with i sub _ inside b hb
  have mem := inside _ hb
  change _ ∈ (S.chartAt (narrow r.x a b).style).cube ((narrow r.x a b).side _) at mem
  by_cases e : b = a
  · subst b
    rw [narrow, ite_eq_left rfl] at mem
    exact sub mem
  · rwa [narrow_eq _ e] at mem

end OAI.NumberTheory.Langlands.LatticeModifications.Gauze
