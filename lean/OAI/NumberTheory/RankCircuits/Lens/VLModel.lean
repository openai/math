/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.VLShape
public import OAI.NumberTheory.RankCircuits.Lens.VertAction
public import OAI.NumberTheory.RankCircuits.Lens.VLIntegral

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

/-- Local model: reduction at one prime for a slot with vertical and
radial actions. Supports vertical lens (VL) estimates. -/
structure VLModel (z : Station) (s : Slot) (p : HPrime) (θ : ℝˢ)
    {X : z.C.Obj} {Y : z.H.Obj}
    (P : RadialView X) (v : z.mat → X ⟶ₕ X) (R : X.Sub → Y.Sub)
    (E : RadialView Y) (f : ℕˢ → Y ⟶ₕ Y) : Prop
    extends VLShape z s p θ E f, RadialModel z.B R s P E where
  action : RadialAction z P v
  power {i : ℕˢ} : z.d.Mod (z.fare p i) → ∀ U,
    (f i).image (R U) ≤ R ((v (z.powMat p i)).image U)

variable {z : Station} {s : Slot} {p : HPrime} {θ : ℝˢ}
variable {X : z.C.Obj} {Y : z.H.Obj}
variable {P : RadialView X} {v : z.mat → X ⟶ₕ X} {R : X.Sub → Y.Sub}
variable {E : RadialView Y} {f : ℕˢ → Y ⟶ₕ Y}

namespace VLModel

attribute [local trop_trigger hintCast] hintCast_hnatCast
attribute [trop_trigger VLModel] toVLShape

variable (h : VLModel z s p θ P v R E f)
include h
variable {i : ℕˢ}

theorem fee_upper (m : z.d.Mod (z.fare p i)) (U : X.Sub) :
    (R U).leak (f i).range ≤ (z.G.res (z.fare p i) + z.G.res θ) * P.hl s U :=
  (h.window m).fee_upper h.toRadialModel h.live.inRange (by rtrop) U

theorem fee_lower (m : z.d.Mod (z.fare p i)) (U : X.Sub) :
    (z.G.res (z.fare p i) - z.G.res θ) * P.hlR s U ≤ (R U).leak (f i).range :=
  (h.window m).fee_lower h.toRadialModel h.live.inRange (by rtrop) U

theorem fee_lipschitz (m : z.d.Mod (z.fare p i)) (U V : X.Sub) :
    (R U).leak (f i).range - (R V).leak (f i).range ≤
      ((z.G.res (z.fare p i) + z.G.res θ) * s.hrate z.G) * U.leak V :=
  h.leak_sub (h.roll_le h.hot m) (by rtrop) U V

theorem bijective (m : z.d.Mod (z.fare p i)) :
    (v (z.powMat p i)).Bijective :=
  h.action.pow_bijective (by trop)

private theorem free_image (m : z.d.Mod (z.fare p i)) (U : X.Sub) :
    (R ((v (z.powMat p i)).image U)).Free z.B U.dim := by
  rw [← (h.bijective m).1.dim_image U]
  exact h.free _

theorem saturation (m : z.d.Mod (z.fare p i)) (U : X.Sub) :
    (f i).image (R U) = R ((v (z.powMat p i)).image U) ⊓ (f i).range :=
  Hom.saturation h.ambient h.ambient (h.free U) (h.free_image m U)
    (by rtrop) (h.roll_half h.hot m) (h.power m U)

/-- Cocycle form of the VL tiling identity. -/
theorem cocycle {j : ℕˢ} (m : z.d.Mod (z.fare p i)) (n : z.d.Mod (z.fare p j))
    (U : X.Sub) :
    (R ((v (z.powMat p i)).image U)).leak (f (i+j)).range =
      (R ((v (z.powMat p i)).image U)).leak (f i).range + (R U).leak (f j).range := by
  rw [h.add]
  have eq : ((f i).comp (f j)).range = (f i).image (f j).range :=
    Hom.image_comp _ _ ⊤
  rw [eq]
  apply Hom.tiling h.ambient h.ambient (h.free U) (h.free_image m U)
    (h.roll_half h.hot m) (h.power m U)
  rw [sub_half]
  exact h.roll_half h.hot n

theorem cocycle_preimage {j : ℕˢ} (m : z.d.Mod (z.fare p i)) (n : z.d.Mod (z.fare p j))
    (U : X.Sub) :
    (R U).leak (f (i+j)).range =
      (R U).leak (f i).range + (R ((v (z.powMat p i)).preimage U)).leak (f j).range := by
  simpa only [(h.bijective m).2.image_preimage] using
    h.cocycle m n ((v (z.powMat p i)).preimage U)

theorem weaken {θ'} (ge : θ ≤ θ') (bound : θ' ≤ s.t * p.log) :
    VLModel z s p θ' P v R E f :=
  { h with toVLShape := h.toVLShape.weaken ge bound }

end VLModel
end OAI.NumberTheory.RankCircuits.Square
