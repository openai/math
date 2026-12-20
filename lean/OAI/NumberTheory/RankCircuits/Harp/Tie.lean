/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Carry

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096

namespace Harp
open EC ScaleSeq Stencil MatTrop
open Igneous.Freeze (swing shine)

variable {g : Scale} {r : Row} {t q : ℝˢ} {E : Env}
  {v : Cols} {x : Vec} {m : Move} {A : HGL Col ℝ}

theorem Sound_bassMod {s : Stencil} (c : Zone g) (h : Sound g s) : BassMod (vec s) :=
  fun b i => by trop [h.vec_bound c b i]

theorem bassMod_axis (i) : BassMod (vec (axis i)) :=
  Sound_bassMod zone_gS (axis_sound _ _)

theorem bassMod_iff : BassMod v ↔ ∀ b, bass.Mod (hvnorm (hzv (v b))) := by
  have e (b i) : hzv (v b) i = v b i := by standardize; rfl
  constructor
  · intro h b
    obtain ⟨_,_,p,q⟩ := Legal.exists_mod_bound
      (f:=fun i => hzv (v b) i) (by legal) (fun i => (e b i).symm ▸ h b i)
    trop [hvnorm_bound _ p q]
  · intro h b i
    rw [← e]
    trop [h b,entry_le_hvnorm (hzv (v b)) i]

theorem BassMod.pull (h : BassMod v) (a : Realizes m A) : BassMod (pullCols m v) := by
  rw [bassMod_iff] at h ⊢
  intro b
  have t : hzm (htrans (hm (moveMat m b))) = htrans (hm (hzg (moveMat m b))) := by
    rw [hm_hzg]; apply HMatrix.ext; simp
  rw [pullCols_apply,hzv_hmvec,t]
  trop [a.mat_mod b,h (moveTile m b)]

end Harp

namespace Archive

open Arena Dynamo Harp
variable (z : Archive) [z.Ukulele]

open ScaleSeq Stencil MatTrop
variable {g : Scale} {r : Row} {t : ℝˢ} {X Y : z.Z.Pt}
  {Z : Pin → z.Z.Pt} {L : Loss z.Z}
  {v : Cols} {q : ℝˢ} {T : Pick z.E} {s : Stencil} {x y : Vec}

/-- Approximate tilt on a bass-scale row. -/
def Tied (r : Row) (X : z.Z.Pt) :=
  ∀ ⦃v : Cols⦄, BassMod v → gS.Tiny (z.leash (oneRow z.E r v) X).val

variable {z} {m : Move} {A : HGL Col ℝ}

theorem StageRow.tied [z.RichHarp] (s : z.StageRow r t X) : z.Tied r X :=
  fun _ h => s.leash h

theorem Tied.motion (h : z.Tied r X) (a : Realizes m A) : z.Tied r (z.motion m X) := by
  intro v b
  rw [leash_motion]
  exact h (b.pull a)

theorem Tied.pen (h : z.Tied r X) : gS.Tiny (z.penLoss r X).val := by
  rw [penLoss_eq,Loss.smul_apply,Loss.rsum_apply (by legal)]
  suffices Scale.sum (fun i => z.leash (peg z.E r i) X) =ₐ[gS.v] (0 : topS.R) by rtrop
  have : bass.Small Col := zone_gS.small.mono (by trop)
  vfocus_sum
  intro i
  rw [← axis_rod,Stencil.rod]
  rtrop [h (bassMod_axis i)]

theorem StageRow.pen_motion [z.RichHarp] (s : z.StageRow r t X) (a : Realizes m A) :
    gS.Tiny (z.penLoss r (z.motion m X)).val := by
  trop [(s.tied.motion a).pen]

end Archive
end OAI.NumberTheory.RankCircuits
