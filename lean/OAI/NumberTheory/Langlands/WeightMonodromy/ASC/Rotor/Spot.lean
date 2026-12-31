module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormShift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Patch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormUpper
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricIntegral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricTensor

/-!
# Criterion for agreement at a place

If `L ≤ M`, and for all `t ≤ 0`, `M` is the join of
`M(t)` and `L`, then their windows agree there (proved separately).
The criterion is closed and transitive, includes bounded changes
elsewhere.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : R.G} {v w : R.Place} {L M N : Form P}

def Spot (v : R.Place) (L M : Form P) : Prop :=
  L ≤ M ∧ ∀ t ≤ 0, IsLUB {M.shift v t, L} M

private theorem shift_le (v : R.Place) (L : Form P) {t : ℝ} (ht : t ≤ 0) :
    L.shift v t ≤ L := by
  simpa using Form.shift_mono v (le_refl L) ht

theorem Spot.refl (v : R.Place) (L : Form P) : Spot v L L :=
  ⟨le_rfl, fun _ h => ⟨by simp [upperBounds, shift_le _ _ h],
    fun _ h => h (by simp)⟩⟩

theorem Spot.trans (h : Spot v L M) (k : Spot v M N) : Spot v L N := by
  refine ⟨h.1.trans k.1, fun t ht => ⟨by simp [upperBounds, shift_le _ _ ht, h.1.trans k.1],
    fun U hu => ?_⟩⟩
  simp [upperBounds] at hu
  apply (k.2 t ht).2
  have hm : M ≤ U := by
    apply (h.2 t ht).2
    simp [upperBounds, (Form.shift_mono v k.1 (le_refl t)).trans hu.1, hu.2]
  simp [upperBounds, hm, hu.1]

theorem Spot.of_near (h : L ≤ M) (k : w.Near L M) (hc : v.Coprime w) : Spot v L M := by
  refine ⟨h, fun t ht => ⟨by simp [upperBounds, shift_le _ _ ht, h], fun U hu => ?_⟩⟩
  obtain ⟨a, _, ha, _⟩ := k.symm
  exact hc.le_of_shift ⟨t, hu (by simp)⟩ ⟨a, ha.trans (hu (by simp))⟩

private theorem lub_iff (h : L ≤ M) (k : N ≤ M) :
    IsLUB {N, L} M ↔ N.pole L (aid P) = edist L M := by
  refine ⟨fun H => Form.pole_aid_lub H, fun H => ?_⟩
  obtain ⟨U, hu⟩ := Form.exists_lub_of_edist_lt (Form.edist_lt_of_common_upper k h)
  have lu : L ≤ U := hu.1 (by simp)
  have um : U ≤ M := hu.2 (by simp [upperBounds, h, k])
  rw [Form.pole_aid_lub hu, Form.edist_of_le lu, Form.edist_of_le h,
    ENNReal.ofReal_eq_ofReal_iff (sub_nonneg.mpr (Form.deg_mono lu))
      (sub_nonneg.mpr (Form.deg_mono h)), sub_left_inj] at H
  have : U = M := by
    by_contra ne
    exact (Form.deg_strictMono (lt_of_le_of_ne um ne)).ne H
  rwa [← this]

private theorem cont_shift (v : R.Place) (t : ℝ) :
    Continuous (fun L : Form P => L.shift v t) :=
  (Form.isometry_reframe (tLUnit P)).continuous.comp
    (Form.uniformContinuous_tensor.continuous.comp
      ((continuous_const (y := v.path t)).prodMk continuous_id))

private theorem spot_iff :
    Spot v L M ↔ L ≤ M ∧ ∀ t ≤ 0, (M.shift v t).pole L (aid P) = edist L M := by
  unfold Spot
  exact and_congr_right (fun h => forall_congr' fun t =>
    forall_congr' fun ht => lub_iff h (shift_le _ _ ht))

private theorem cont_pair {X Y Z α : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace α] (f : X → Y → Z)
    (hf : Continuous (fun t : X × Y => f t.1 t.2)) {a : α → X} {b : α → Y}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun x => f (a x) (b x)) :=
  hf.comp (ha.prodMk hb)

private theorem pole_prog {α : Type*} [TopologicalSpace α]
    {f h : α → Form P} (hh : Continuous h) (hf : Continuous f) :
    Continuous (fun x => (h x).pole (f x) (aid P)) := by
  exact cont_pair (fun L M => L.pole M (aid P)) (Form.continuous_pole (aid P)) hh hf

theorem Spot.closed (v : R.Place) {α : Type*} [TopologicalSpace α]
    {f g : α → Form P} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | Spot v (f x) (g x)} := by
  simp_rw [spot_iff, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_le hf hg).inter (isClosed_iInter fun t => isClosed_iInter fun _ => ?_)
  refine isClosed_eq ?_ (hf.edist hg)
  exact pole_prog ((cont_shift v t).comp' hg) hf

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
