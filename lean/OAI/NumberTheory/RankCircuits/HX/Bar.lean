/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.RollOps
public import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} [C.Rolls]
variable {X Y : C.Obj} {U V : X.Sub} {B m n k : G.R}

namespace Obj

/-- Self-depth through time t: colength of roll. -/
def Sub.depth (U : X.Sub) (t : G.R) := U.dim - (U.roll t).dim

@[legal] theorem Sub.legal_depth : Legal (@Sub.depth G kx C _) := by unfold Sub.depth; legal

/-- Self-depth: colength of roll. -/
def depth (X : C.Obj) (t : G.R) := X.dim - (X.rollIm t).dim

@[legal] theorem legal_depth : Legal (@depth G kx C _) := by unfold depth; legal

theorem Sub.depth_top (t : G.R) : (⊤ : X.Sub).depth t = X.depth t := rfl

theorem Sub.depth_ker (U : X.Sub) (t : G.R) :
    U.depth t = (U ⊓ X.rollKer t).dim := by rw [Sub.depth,Sub.dim_roll,sub_sub_cancel]

theorem depth_ker (X : C.Obj) (t : G.R) : X.depth t = (X.rollKer t).dim := by
  rw [← Sub.depth_top,Sub.depth_ker,top_inf_eq]

/-- A subspace forming a free rolling bar of length B and mass-density m:
every roll has the expected dimension. B ≥ 0; m automatically nonnegative
if B > 0. -/
structure Sub.Free (U : X.Sub) (B m : G.R) : Prop where
  nonneg : 0 ≤ B
  dim_roll (t : G.R) : (U.roll t).dim = max (B - max t 0) 0 * m

/-- A free rolling bar of length B and mass-density m. -/
abbrev Free (X : C.Obj) (B m : G.R) := (⊤ : X.Sub).Free B m

variable {s t : G.R}
namespace Sub.Free

theorem dim (h : U.Free B m) : U.dim = B * m := by
  simpa [max_eq_left h.nonneg] using h.dim_roll 0

theorem mass_nonneg (h : U.Free B m) (b : 0 < B) : 0 ≤ m := by
  cash [h.dim,U.dim_nonneg]

theorem depth (h : U.Free B m) (t : G.R) :
    U.depth t = min (max t 0) B * m := by
  rw [Sub.depth,h.dim,h.dim_roll]
  cash

theorem kill (h : U.Free B m) : U.roll B = ⊥ := by
  rw [← Sub.dim_eq_zero,h.dim_roll,max_eq_left h.nonneg,sub_self,max_self,zero_mul]

theorem inf_ker (h : U.Free B m) (t : G.R) :
    U ⊓ X.rollKer t = U.roll (B - t) := by
  symm
  apply eq_of_le_of_dim_ge
  · have deeper (z : G.R) (e : B ≤ z) : U.roll z ≤ ⊥ :=
      le_trans (U.roll_anti e) (by rw [h.kill])
    refine le_inf (U.roll_le_self _) ?_
    rw [rollKer,← roll_le]
    rcases le_total t 0 with e|e
    · exact le_trans (roll_le_self ..) (deeper (B-t) (by cash))
    rcases le_total B t with g|g
    · exact le_trans (roll_mono _ (roll_le_self ..)) (deeper t g)
    rw [roll_roll _ (by cash) e,sub_add_cancel,h.kill]
  · rw [h.dim_roll, ← Sub.depth_ker, h.depth]
    cash [h.nonneg]

theorem roll (h : U.Free B m) (t : G.R) :
    (U.roll t).Free (max (B-max t 0) 0) m := by
  have e (U : X.Sub) (t : G.R) : U.roll t = U.roll (max t 0) := by
    rcases le_total t 0 with g|g
    · rw [roll_nonpos _ g,max_eq_right g,roll_zero]
    rw [max_eq_left g]
  refine ⟨le_max_right .., ?_⟩
  intro z
  rw [e _ z,e _ t,roll_roll _ (le_max_right ..) (le_max_right ..),h.dim_roll]
  cash

end Sub.Free

namespace Free

theorem dim (h : X.Free B m) : X.dim = B * m := Sub.Free.dim h

theorem dim_rollIm (h : X.Free B m) (t : G.R) :
    (X.rollIm t).dim = max (B - max t 0) 0 * m := h.dim_roll t

theorem depth (h : X.Free B m) (t : G.R) :
    X.depth t = min (max t 0) B * m := Sub.Free.depth h t

theorem kill (h : X.Free B m) : X.rollIm B = ⊥ := Sub.Free.kill h

theorem ker (h : X.Free B m) (t : G.R) : X.rollKer t = X.rollIm (B - t) := by
  simpa only [top_inf_eq] using! h.inf_ker t

theorem im (h : X.Free B m) (t : G.R) : X.rollIm t = X.rollKer (B - t) := by
  rw [h.ker,sub_sub_cancel]

end Free

namespace Sub.Free

/-- Free subbars inherit ambient suffix filtration. -/
theorem inf_rollIm (u : U.Free B m) (h : X.Free B k) (t : G.R) :
    U ⊓ X.rollIm t = U.roll t := by
  rw [h.im,u.inf_ker,sub_sub_cancel]

theorem leak_rollIm (u : U.Free B m) (h : X.Free B k) (t : G.R) :
    U.leak (X.rollIm t) = min (max t 0) B * m := by
  rw [leak, u.inf_rollIm h, ← u.depth, Sub.depth]

end Sub.Free
end Obj
end OAI.NumberTheory.RankCircuits.HX
