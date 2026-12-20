module

public import OAI.NumberTheory.RankCircuits.Ramp.Rewrap
public import OAI.NumberTheory.RankCircuits.Marker.Magnitude

/-!
Covariance of Beacon channels under decoded moves.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack
open MatTrop

open Matrix

theorem norm_lift (F : Shape) (v : MVec) :
    hvnorm v ≤ hfrob (hm F⁻¹) * hvnorm (hmvec (hm F) v) := by
  have k := hvnorm_hmvec (hm F⁻¹) (hmvec (hm F) v)
  rwa [← hmvec_mul, ← hm_mul, inv_mul_cancel,
    show hmvec (hm 1) v = v by standardize; simp] at k

theorem mass_mod {F : Shape} (h : Mild gS F) (v : MVec) :
    gS.Mod (massQuad F v) ↔ gS.Mod (hvnorm v) := by
  unfold massQuad
  trop [norm_lift F v]

theorem sq_err {v w : MVec} (m : gS.Mod (hvnorm v))
    (e : gS.Tiny (hvnorm (w-v))) :
    hvnorm w ^ 2 =ₐ[gS.v] hvnorm v ^ 2 := by
  have a := hvnorm_add (w-v) v
  have b := hvnorm_add (-(w-v)) w
  rw [sub_add_cancel] at a
  rw [show -(w-v)+w = v by abel] at b
  unfold AlmostEq
  rw [sq_sub_sq]
  trop

theorem mass_err {F : Shape} {v w : MVec}
    (h : Mild gS F) (m : gS.Mod (hvnorm v))
    (e : gS.Tiny (hvnorm (w-v))) :
    massQuad F w =ₐ[gS.v] massQuad F v := by
  refine sq_err (by trop) ?_
  rw [show hmvec (hm F) w - hmvec (hm F) v = hmvec (hm F) (w-v) by
    standardize; exact (mulVec_sub ..).symm]
  trop

variable (E : EC.Env)

/-- If one of the two wrapped Gibbs costs is affordable, their
difference is tiny. First, moderate cost controls the *centered*
lift. The putative lifted affine relation then holds on both
sides without carry. -/
theorem wrapped_compare
    (z z' : Marks E)
    (σ : ℝˢ) (σp : 0 < σ) (small : σ ≺ₐ[gS.v] master E)
    (F F' B : Shape) (hF : Mild gS F) (hF' : Mild gS F')
    (hB : Mild gS B)
    (shape : ∀ v, gS.Mod (hvnorm v) →
      massQuad (F'*B) v =ₐ[gS.v] massQuad F v)
    (e : MVec) (et : hvnorm e ≺ₐ[gS.v] σ)
    (fwd : ∀ i, Wrap (z' i) ((hmvec (hm B) (unwind z) + e) i))
    (bwd : ∀ i, Wrap (z i) (hmvec (hm B⁻¹) (unwind z' - e) i))
    (M : ℝˢ) (m : gS.Mod M)
    (cheap : min (massQuad F (σ⁻¹ • unwind z))
      (massQuad F' (σ⁻¹ • unwind z')) ≤ M) :
    massQuad F' (σ⁻¹ • unwind z') =ₐ[gS.v] massQuad F (σ⁻¹ • unwind z) := by
  have pos (A : Shape) (v : MVec) : 0 ≤ massQuad A v := sq_nonneg _
  have vz : hvnorm (unwind z) ≼ₐ[gS.v] σ := by
    rcases min_le_iff.mp cheap with c|c
    · trop [pos F (σ⁻¹ • unwind z), mass_mod hF (σ⁻¹ • unwind z)]
    · have vz' : hvnorm (unwind z') ≼ₐ[gS.v] σ := by
        trop [pos F' (σ⁻¹ • unwind z'), mass_mod hF' (σ⁻¹ • unwind z')]
      rw [unwind_small bwd (by trop)]
      trop
  have vm : gS.Mod (hvnorm (σ⁻¹ • unwind z)) := by trop
  have k := shape _ vm
  rw [show massQuad (F'*B) (σ⁻¹ • unwind z) =
      massQuad F' (σ⁻¹ • hmvec (hm B) (unwind z)) by
    unfold massQuad
    rw [hm_mul,hmvec_mul,
      show hmvec (hm B) (σ⁻¹ • unwind z) = σ⁻¹ • hmvec (hm B) (unwind z) by
        standardize; exact mulVec_smul ..]] at k
  have k' : massQuad F' (σ⁻¹ • unwind z')
      =ₐ[gS.v] massQuad F' (σ⁻¹ • hmvec (hm B) (unwind z)) := by
    refine mass_err hF' (by trop) ?_
    rw [unwind_small fwd (by trop),smul_add,add_sub_cancel_left]
    trop
  trop only [k,k']

theorem beacon_match
    (s : ℝˢ) (lo : -W ≤ s) (hi : s ≤ 2*W)
    (g : Move) (b : Tile) (F F' : Shape)
    (hB : Mild gS (hzg (moveBend g b)))
    (et : ∀ x, hvnorm (haze E g b s x) ≺ₐ[gS.v] markSD s)
    (hF : Mild gS F) (hF' : Mild gS F')
    (shape : ∀ v, gS.Mod (hvnorm v) →
      massQuad (F' * hzg (moveBend g b)) v =ₐ[gS.v] massQuad F v) :
    Relates gS (beacon E F s)
      (HChannel.pull (beacon E F' s) (opack fun x => movePacket E g b x)) := by
  refine relates_reindexed (by trop) (by trop [info_marks E])
    (markCost E F s) (markCost E F' s) (glow E s) (fun x => movePacket E g b x)
    (by legal) (by legal) (by legal) (by legal)
    (by intro; standardize; rfl)
    (decoded E g b)
    (fun x => ⟨_, (markCost_zero ..).le⟩)
    (fun x => ⟨_, (markCost_zero ..).le⟩)
    ?_
  intro x y
  obtain ⟨fwd,bwd⟩ := rewrap E g b s x y
  exact wrapped_compare E _ _ (markSD s) (by trop) (by trop [markSD_window s lo hi])
    _ _ _ hF hF' hB shape _ (et x) fwd bwd

end OAI.NumberTheory.RankCircuits.Ramp
