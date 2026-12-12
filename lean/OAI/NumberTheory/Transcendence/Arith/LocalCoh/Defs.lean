module

public import OAI.NumberTheory.Transcendence.Arith.Local.Action
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Tactic.Abel

/-!
# Low-degree continuous group cohomology for discrete modules

Used for local Galois cohomology. `Z` is Z¹ and `H` is H².
Standard inhomogeneous cochains. Representations with `IsLocallyConstant`
action (will use on finite modules). No abstract cohomology needed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.LocalCoh

open Representation Module Filter Function
open scoped Topology

variable {k : Type} [Field k] {G : Type} [Group G] [TopologicalSpace G] {M : Type} [AddCommGroup M] [Module k M]
local notation "Rep" => Representation k G

variable (μ : Representation k G M)

/-- Continuous 1-cocycles. -/
def Z : Submodule k (G → M) where
  carrier := {x | IsLocallyConstant x ∧ ∀ g h, x (g * h) = μ g (x h) + x g}
  zero_mem' := ⟨.zero, by simp⟩
  add_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,j⟩
    exact ⟨hx.add hy, fun g l => by simp [h,j,add_add_add_comm]⟩
  smul_mem' := by
    rintro a x ⟨hx,h⟩
    exact ⟨hx.comp (a • ·), fun g l => by simp [h]⟩

def d : (G → M) →ₗ[k] (G → G → M) where
  toFun b g h := μ g (b h) - b (g * h) + b g
  map_add' := by intros; ext; simp; abel
  map_smul' := by intros; ext; simp [smul_sub]

omit [TopologicalSpace G] in
lemma d_apply b g h : d μ b g h = μ g (b h) - b (g * h) + b g := rfl

lemma mem_Z (x : G → M) : x ∈ Z μ ↔ IsLocallyConstant x ∧ d μ x = 0 := by
  refine and_congr_right fun _ => ?_
  simp_rw [funext_iff, d_apply, Pi.zero_apply, sub_add_eq_add_sub, sub_eq_zero]
  exact forall_congr' fun _ => forall_congr' fun _ => eq_comm

/-- Continuous 2-cocycles. -/
def Z2 : Submodule k (G → G → M) where
  carrier := {x | IsLocallyConstant (uncurry x) ∧
    ∀ g h i, μ g (x h i) + x g (h * i) = x (g * h) i + x g h}
  zero_mem' := ⟨.const _, by simp⟩
  add_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,j⟩
    refine ⟨hx.add hy, fun _ _ _ => ?_⟩
    simp only [Pi.add_apply,map_add]
    rw [add_add_add_comm, h, j, add_add_add_comm]
  smul_mem' := by
    rintro a x ⟨hx,h⟩
    exact ⟨hx.comp (a • ·), fun _ _ _ => by simp only [Pi.smul_apply,map_smul,← smul_add,h]⟩

/-- Continuous coboundaries in Z². -/
def B2 : Submodule k (Z2 μ) where
  carrier := {x | ∃ b, IsLocallyConstant b ∧ d μ b = x.val}
  zero_mem' := ⟨0,.zero,map_zero _⟩
  add_mem' := by
    rintro x y ⟨b,hb,h⟩ ⟨c,hc,j⟩
    exact ⟨b+c,hb.add hc,by rw [map_add,h,j]; rfl⟩
  smul_mem' := by
    rintro a x ⟨b,hb,h⟩
    exact ⟨a • b,hb.comp (a • ·),by rw [map_smul,h]; rfl⟩

abbrev H := (Z2 μ) ⧸ (B2 μ)

def cls : (Z2 μ) →ₗ[k] H μ := (B2 μ).mkQ

variable {μ}

lemma cls_surjective : Surjective (cls (μ := μ)) := (B2 μ).mkQ_surjective

lemma cls_eq_zero (x : Z2 μ) :
    cls μ x = 0 ↔ ∃ b, IsLocallyConstant b ∧ d μ b = x.val :=
  Submodule.Quotient.mk_eq_zero _

lemma d_mem [IsTopologicalGroup G] (hm : IsLocallyConstant μ)
    {b} (hb : IsLocallyConstant b) :
    d μ b ∈ Z2 μ := by
  constructor
  · exact (((hm.comp_continuous continuous_fst).comp₂ (hb.comp_continuous continuous_snd)
        (fun f x => f x)).sub (hb.comp_continuous continuous_mul)).add
        (hb.comp_continuous continuous_fst)
  · intros
    simp [d_apply,mul_assoc]
    abel

section Characters

omit [TopologicalSpace G] in
def line (w : G →* kˣ) : Rep k where
  toFun g := (w g).val • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_comm]

omit [TopologicalSpace G] in
lemma line_apply (w : G →* kˣ) (g) (x) : line w g x = (w g).val * x := rfl

lemma lc_line {w : G →* kˣ} (h : IsLocallyConstant w) :
    IsLocallyConstant (line w) :=
  h.comp fun x => x.val • LinearMap.id

open Local

variable (p : ℕ) [Fact p.Prime]

def cycRed : GQp p →* (ZMod p)ˣ :=
  (Units.map PadicInt.toZMod.toMonoidHom).comp (cyc p)

lemma cycRed_val (g) : (cycRed p g).val = PadicInt.toZMod (cyc p g).val := rfl

lemma lc_toZMod : IsLocallyConstant (PadicInt.toZMod (p := p)) := by
  -- as Modularity/Galois/Coeff, also needed for Paper 1
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod]
  rw [Metric.mem_ball, dist_eq_norm] at hy
  exact (mem_maximalIdeal_iff_norm (K := ℚ_[p])).mpr hy

lemma lc_cycRed : IsLocallyConstant (cycRed p) :=
  IsLocallyConstant.desc _ Units.val
    ((lc_toZMod p).comp_continuous (Units.continuous_val.comp (continuous_cyc p)))
    Units.val_injective

end Characters

end OAI.NumberTheory.Transcendence.Arith.LocalCoh
