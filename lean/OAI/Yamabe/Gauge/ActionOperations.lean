module

public import OAI.Yamabe.Gauge.ActionDifferential

namespace OAI

/-!
# Basic constructions on gauge actions
-/

@[expose] public section
noncomputable section
open Yamabe.Manifolds Set Filter Topology

namespace Yamabe.Gauge

variable {G E : Type*} [Group G] [TopologicalSpace G] [Space G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H F : Type*} [Group H] [TopologicalSpace H] [Space H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (ρ : SmoothRepresentation G E) (σ : SmoothRepresentation G F) (φ : H →G G)

namespace SmoothRepresentation

variable (G E) in
def triv : SmoothRepresentation G E where
  lin := ⟨1, smooth_const⟩

def pull : SmoothRepresentation H E where
  lin := ⟨ρ.lin.toMonoidHom.comp φ.toMonoidHom, ρ.lin.smooth.comp φ.smooth⟩

def toAffineAction : AffineAction G E where
  toSmoothRepresentation := ρ
  shift _ := 0
  smooth_shift := smooth_const
  shift_mul _ _ := by simp

private theorem smooth_prodMap :
    Smooth ⊤ (fun p : (E →L[ℝ] E) × (F →L[ℝ] F) => p.1.prodMap p.2) := by
  apply smooth_iff.mpr
  change ContDiff ℝ _ ((ContinuousLinearMap.prodL ℝ) ∘ fun p : (E →L[ℝ] E) × (F →L[ℝ] F) =>
    (p.1 ∘L .fst ℝ E F, p.2 ∘L .snd ℝ E F))
  exact ContDiff.comp (ContinuousLinearEquiv.contDiff _)
    ((contDiff_fst.clm_comp contDiff_const).prodMk (contDiff_snd.clm_comp contDiff_const))

def prod : SmoothRepresentation G (E × F) where
  lin := {
    toFun g := (ρ.lin g).prodCongr (σ.lin g)
    map_one' := by rw [map_one, map_one]; ext <;> rfl
    map_mul' g h := by rw [map_mul, map_mul]; ext <;> rfl
    smooth' := by
      apply (smooth_induced_iff isEmbedding_clePair.isInducing).mpr
      exact (smooth_prodMap.comp (ρ.smooth_lin.prodMk σ.smooth_lin)).prodMk
        (smooth_prodMap.comp (ρ.smooth_pair.snd.prodMk σ.smooth_pair.snd)) }

def external (σ : SmoothRepresentation H F) : SmoothRepresentation (G × H) (E × F) :=
  (ρ.pull ⟨MonoidHom.fst G H, smooth_fst⟩).prod (σ.pull ⟨MonoidHom.snd G H, smooth_snd⟩)

@[simp]
theorem toAct_toGRep : ρ.toAffineAction.toSmoothRepresentation = ρ := rfl

@[simp]
theorem toAct_shift (g : G) : ρ.toAffineAction.shift g = 0 := rfl

@[simp]
theorem toAct_act (g : G) (x : E) : ρ.toAffineAction.act g x = ρ.lin g x := add_zero _

theorem triv_lin (g : G) : (triv G E).lin g = 1 := rfl

@[simp]
theorem triv_lin_apply (g : G) (x : E) : (triv G E).lin g x = x := rfl

@[simp]
theorem pull_lin (h : H) : (ρ.pull φ).lin h = ρ.lin (φ h) := rfl

theorem prod_lin (g : G) : (ρ.prod σ).lin g = (ρ.lin g).prodCongr (σ.lin g) := rfl

@[simp]
theorem prod_lin_apply (g : G) (x : E × F) :
    (ρ.prod σ).lin g x = (ρ.lin g x.1, σ.lin g x.2) := rfl

theorem external_lin (σ : SmoothRepresentation H F) (g : G × H) :
    (ρ.external σ).lin g = (ρ.lin g.1).prodCongr (σ.lin g.2) := rfl

@[simp]
theorem external_lin_apply (σ : SmoothRepresentation H F) (g : G × H) (x : E × F) :
    (ρ.external σ).lin g x = (ρ.lin g.1 x.1, σ.lin g.2 x.2) := rfl

end SmoothRepresentation

namespace AffineAction

variable (a : AffineAction G E) (b : AffineAction G F)

variable (G E) in
def triv : AffineAction G E := (SmoothRepresentation.triv G E).toAffineAction

def pull (φ : H →G G) : AffineAction H E where
  toSmoothRepresentation := a.toSmoothRepresentation.pull φ
  shift h := a.shift (φ h)
  smooth_shift := a.smooth_shift.comp φ.smooth
  shift_mul g h := by rw [map_mul]; exact a.shift_mul ..

def prod : AffineAction G (E × F) where
  toSmoothRepresentation := a.toSmoothRepresentation.prod b.toSmoothRepresentation
  shift g := (a.shift g, b.shift g)
  smooth_shift := a.smooth_shift.prodMk b.smooth_shift
  shift_mul g h := by rw [a.shift_mul, b.shift_mul]; rfl

def external (b : AffineAction H F) : AffineAction (G × H) (E × F) :=
  (a.pull ⟨MonoidHom.fst G H, smooth_fst⟩).prod (b.pull ⟨MonoidHom.snd G H, smooth_snd⟩)

@[simp] theorem triv_toGRep : (triv G E).toSmoothRepresentation = SmoothRepresentation.triv G E := rfl
@[simp] theorem triv_shift (g : G) : (triv G E).shift g = 0 := rfl
@[simp] theorem triv_act (g : G) (x : E) : (triv G E).act g x = x := add_zero _

@[simp]
theorem pull_toGRep (φ : H →G G) :
    (a.pull φ).toSmoothRepresentation = a.toSmoothRepresentation.pull φ := rfl

@[simp]
theorem pull_shift (φ : H →G G) (h : H) : (a.pull φ).shift h = a.shift (φ h) := rfl

@[simp]
theorem pull_act (φ : H →G G) (h : H) (x : E) :
    (a.pull φ).act h x = a.act (φ h) x := rfl

@[simp]
theorem prod_toGRep : (a.prod b).toSmoothRepresentation = a.toSmoothRepresentation.prod b.toSmoothRepresentation := rfl

@[simp]
theorem prod_shift (g : G) : (a.prod b).shift g = (a.shift g, b.shift g) := rfl

@[simp]
theorem prod_act (g : G) (x : E × F) :
    (a.prod b).act g x = (a.act g x.1, b.act g x.2) := rfl

@[simp]
theorem external_toGRep (b : AffineAction H F) :
    (a.external b).toSmoothRepresentation = a.toSmoothRepresentation.external b.toSmoothRepresentation := rfl

@[simp]
theorem external_shift (b : AffineAction H F) (g : G × H) :
    (a.external b).shift g = (a.shift g.1, b.shift g.2) := rfl

@[simp]
theorem external_act (b : AffineAction H F) (g : G × H) (x : E × F) :
    (a.external b).act g x = (a.act g.1 x.1, b.act g.2 x.2) := rfl

theorem Free.pull {a : AffineAction G E} {x : E} (hx : a.Free x) (φ : H →G G)
    (hf : Function.Injective φ) : (a.pull φ).Free x :=
  fun _ hh => hf ((hx hh).trans (map_one φ).symm)

theorem Free.prod {a : AffineAction G E} {x : E} (hx : a.Free x) (b : AffineAction G F) (y : F) :
    (a.prod b).Free (x,y) :=
  fun _ h => hx (congrArg Prod.fst h)

theorem Free.prod' {b : AffineAction G F} {y : F} (hy : b.Free y) (a : AffineAction G E) (x : E) :
    (a.prod b).Free (x,y) :=
  fun _ h => hy (congrArg Prod.snd h)

@[simp]
theorem external_free (b : AffineAction H F) (x : E × F) :
    (a.external b).Free x ↔ a.Free x.1 ∧ b.Free x.2 := by
  constructor
  · intro h
    constructor
    · intro g hg
      have : (g, (1 : H)) = 1 := h (by simp [hg])
      exact congrArg Prod.fst this
    · intro g hg
      have : ((1 : G),g) = 1 := h (by simp [hg])
      exact congrArg Prod.snd this
  · rintro ⟨hx,hy⟩ g hg
    exact Prod.ext (hx (congrArg Prod.fst hg)) (hy (congrArg Prod.snd hg))

variable [LieGroup G]

@[simp]
theorem triv_velocity (x : E) : (triv G E).velocity x = 0 := by
  simp [velocity]

@[simp]
theorem prod_velocity (x : E × F) :
    (a.prod b).velocity x = (a.velocity x.1).prod (b.velocity x.2) :=
  ((a.prod b).hasFDerivAt_velocity x).unique
    ((a.hasFDerivAt_velocity x.1).prodMk (b.hasFDerivAt_velocity x.2))

end AffineAction
namespace SmoothRepresentation

variable [LieGroup G]

@[simp]
theorem triv_d (x : E) : (triv G E).d x = 0 := by
  simp [d]

@[simp]
theorem prod_d (x : E × F) :
    (ρ.prod σ).d x = (ρ.d x.1).prod (σ.d x.2) :=
  ((ρ.prod σ).hasFDerivAt_d x).unique
    ((ρ.hasFDerivAt_d x.1).prodMk (σ.hasFDerivAt_d x.2))

@[simp]
theorem toAct_velocity (x : E) : ρ.toAffineAction.velocity x = ρ.d x := by
  simp [AffineAction.velocity, d]

end SmoothRepresentation
end Yamabe.Gauge

end

end

end OAI
