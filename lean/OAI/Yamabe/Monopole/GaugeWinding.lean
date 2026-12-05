module
public import OAI.Yamabe.Monopole.QuaternionBasic
public import OAI.Yamabe.Winding.Covering
public import OAI.Yamabe.Monopole.GaugeQuotients

namespace OAI

/-!
The universal cover of Gau, as a topological group.
Last coordinate is measured in **turns** (but Lie algebra coordinates in **radians**).
-/

@[expose] public noncomputable section

namespace Yamabe.Monopole

def UniversalGaugeCover := (Fin 3 → Sp1) × Multiplicative ℝ

namespace UniversalGaugeCover

instance : Group UniversalGaugeCover :=
  inferInstanceAs (Group ((Fin 3 → Sp1) × Multiplicative ℝ))
instance : MetricSpace UniversalGaugeCover :=
  inferInstanceAs (MetricSpace ((Fin 3 → Sp1) × Multiplicative ℝ))
instance : IsTopologicalGroup UniversalGaugeCover :=
  inferInstanceAs (IsTopologicalGroup ((Fin 3 → Sp1) × Multiplicative ℝ))
instance : ProperSpace UniversalGaugeCover :=
  inferInstanceAs (ProperSpace ((Fin 3 → Sp1) × Multiplicative ℝ))

def equiv : UniversalGaugeCover ≃* (Fin 3 → Sp1) × Multiplicative ℝ :=
  MulEquiv.refl ((Fin 3 → Sp1) × Multiplicative ℝ)

lemma isometry_equiv : Isometry equiv := fun _ _ => rfl

def mk (g : Fin 3 → Sp1) (t : ℝ) : UniversalGaugeCover := (g, Multiplicative.ofAdd t)

def pr (i : Fin 3) : UniversalGaugeCover →* Sp1 where
  toFun g := (equiv g).1 i
  map_one' := rfl
  map_mul' _ _ := rfl

def last (g : UniversalGaugeCover) : ℝ := (equiv g).2.toAdd

@[ext (iff := false)] lemma ext {g h : UniversalGaugeCover}
    (hpr : ∀ i, pr i g = pr i h) (hl : last g = last h) : g = h :=
  equiv.injective (Prod.ext (funext hpr) hl)

@[simp] lemma pr_mk (i : Fin 3) (g : Fin 3 → Sp1) (t : ℝ) : pr i (mk g t) = g i := rfl
@[simp] lemma last_mk (g : Fin 3 → Sp1) (t : ℝ) : last (mk g t) = t := rfl
@[simp] lemma mk_pr_last (g : UniversalGaugeCover) : mk (fun i => pr i g) (last g) = g := rfl

lemma equiv_apply (g : UniversalGaugeCover) :
    equiv g = (fun i => pr i g, Multiplicative.ofAdd (last g)) := rfl

@[simp] lemma last_one : last 1 = 0 := rfl
@[simp] lemma last_mul (g h : UniversalGaugeCover) : last (g * h) = last g + last h := rfl
@[simp] lemma last_inv (g : UniversalGaugeCover) : last g⁻¹ = -last g := rfl
@[simp] lemma last_pow (g : UniversalGaugeCover) (n : ℕ) : last (g ^ n) = n • last g := rfl
@[simp] lemma last_zpow (g : UniversalGaugeCover) (n : ℤ) : last (g ^ n) = n • last g := rfl

@[fun_prop] lemma continuous_pr (i : Fin 3) : Continuous (pr i) :=
  (continuous_apply i).comp isometry_equiv.continuous.fst

@[fun_prop] lemma continuous_last : Continuous last := isometry_equiv.continuous.snd

@[fun_prop] lemma continuous_mk {X : Type*} [TopologicalSpace X]
    {g : X → Fin 3 → Sp1} {t : X → ℝ} (hg : Continuous g) (ht : Continuous t) :
    Continuous (fun x => mk (g x) (t x)) :=
  isometry_equiv.isEmbedding.continuous_iff.mpr (hg.prodMk ht)

lemma dist_le_iff (g h : UniversalGaugeCover) (r : ℝ) :
    dist g h ≤ r ↔
      (∀ i, dist (pr i g) (pr i h) ≤ r) ∧ dist (last g) (last h) ≤ r := by
  by_cases hr : 0 ≤ r
  · rw [← isometry_equiv.dist_eq, Prod.dist_eq, max_le_iff, dist_pi_le_iff hr]
    rfl
  · exact iff_of_false (fun e => hr (dist_nonneg.trans e))
      (fun e => hr (dist_nonneg.trans e.2))

lemma dist_pr_le (i : Fin 3) (g h : UniversalGaugeCover) :
    dist (pr i g) (pr i h) ≤ dist g h :=
  ((dist_le_iff _ _ _).mp le_rfl).1 _

lemma dist_last_le (g h : UniversalGaugeCover) :
    dist (last g) (last h) ≤ dist g h :=
  ((dist_le_iff _ _ _).mp le_rfl).2

instance : IsIsometricSMul UniversalGaugeCover UniversalGaugeCover := ⟨fun k => by
  rw [isometry_iff_dist_eq]
  intro g h
  apply eq_of_forall_ge_iff
  intro r
  simp only [dist_le_iff, smul_eq_mul, map_mul, last_mul, dist_mul_left, dist_add_left]⟩

instance : IsIsometricSMul UniversalGaugeCoverᵐᵒᵖ UniversalGaugeCover := ⟨fun k => by
  rw [isometry_iff_dist_eq]
  intro g h
  change dist (g * k.unop) (h * k.unop) = dist g h
  apply eq_of_forall_ge_iff
  intro r
  simp only [dist_le_iff, map_mul, last_mul, dist_mul_right, dist_add_right]⟩

end UniversalGaugeCover
end Yamabe.Monopole

end
end OAI

namespace OAI

@[expose] public noncomputable section
namespace Yamabe.Monopole.UniversalGaugeCover

open scoped Real unitInterval

/-- Projection to unquotiented group, with final coordinate measured in turns. -/
def toLift0 : UniversalGaugeCover →* CoveringGaugeGroup where
  toFun g := CoveringGaugeGroup.mk (fun i => pr i g) (Circle.exp (2 * π * last g))
  map_one' := by
    apply CoveringGaugeGroup.ext
    · intro; simp
    · simp
  map_mul' g h := by
    apply CoveringGaugeGroup.ext
    · intro; simp
    · simp [mul_add, Circle.exp_add]

lemma toLift0_apply (g : UniversalGaugeCover) :
    toLift0 g = CoveringGaugeGroup.mk (fun i => pr i g) (Circle.exp (2 * π * last g)) := rfl

@[simp] lemma pr_toLift0 (g : UniversalGaugeCover) (i) : CoveringGaugeGroup.pr i (toLift0 g) = pr i g := rfl

@[simp] lemma last_toLift0 (g : UniversalGaugeCover) :
    CoveringGaugeGroup.last (toLift0 g) = Circle.exp (2 * π * last g) := rfl

/-- Projection to effective gauge group. -/
def toGau0 : UniversalGaugeCover →* GaugeGroup :=
  GaugeGroup.proj0.comp toLift0

lemma toGau0_apply (g : UniversalGaugeCover) : toGau0 g = GaugeGroup.proj0 (toLift0 g) := rfl

abbrev wind (γ : I → GaugeGroup) : UniversalGaugeCover := Winding.liftedEndpoint toGau0 γ

end Yamabe.Monopole.UniversalGaugeCover

end

end OAI
