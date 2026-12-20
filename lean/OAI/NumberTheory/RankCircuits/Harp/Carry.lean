/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.NearTune

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096

namespace Archive

open Arena Dynamo Harp
variable (z : Archive) [z.Ukulele]

open ScaleSeq Stencil MatTrop
variable {g : Scale} {r : Row} {t : ℝˢ} {X Y : z.Z.Pt}
  {Z : Pin → z.Z.Pt} {L : Loss z.Z}
  {v : Cols} {q : ℝˢ} {T : Pick z.E} {s : Stencil} {x y : Vec}

theorem ping_motion {u} (a : Vivid u) (q m X) :
    z.ping u q (z.motion m X) = z.ping (reprise m u) q X := by
  simp only [ping,Loss.smul_apply,Loss.owe_apply]
  rw [z.owe_motion a]

theorem rowQuery_motion (p : Priced T) (m) :
    z.rowQuery r v T q (z.motion m X) =
      z.rowQuery r (pullCols m v) T q X := by
  unfold rowQuery peep
  rw [Loss.rsum_apply (by legal), Loss.rsum_apply (by legal)]
  focus_sum
  intro i
  unfold chirp
  split; swap; · rfl
  rw [z.ping_motion (p.vivid _)]
  congr 2
  refine arr_ext fun _ => ?_
  simp only [reprise_apply, probeLine, pluck_apply]
  standardize
  simp only [Pi.smul_apply]
  congr 2
  exact Rack.oneRow_moveTone m r v _

theorem leash_motion (m) :
    z.leash (oneRow z.E r v) (z.motion m X) =
      z.leash (oneRow z.E r (pullCols m v)) X := by
  rw [leash_apply,leash_apply]
  focus_sum; intro i
  rw [z.harp_note_apply,z.harp_note_apply,z.owe_motion (Vivid.note _)]
  simp only [offset_tilt]
  congr 3
  refine arr_ext fun _ => ?_
  simp only [reprise_apply,noteLine_tilt,tiltLine,row_pow,pluck_apply,oneRow_moveTone]

/-- Physical tap (one term of an axial charge). -/
abbrev rowTap (r : Row) (t : ℝˢ) (x : Vec) (i : Hy Bool) :=
  z.rowQuery r (vec (Stencil.physical x)) (basicPick z.E i)
    (rate (Stencil.physical x) z.E r t)

theorem rowAx_eq (r) (h : |t| ≤ clockCap) (x) :
    z.rowAx r t x = (2⁻¹ : topS.R) •
      (z.rowTap r t x (std false) + z.rowTap r t x (std true)) :=
  z.dense_stem r h (physical_sized x)

theorem motion_sounds (m) : ∀ k ∈ z.sounds, ∃ j ∈ z.sounds,
    ∀ X, (z.motion m)⁻¹ (k X) = j ((z.motion m)⁻¹ X) := by
  rintro _ ⟨_,a,rfl⟩
  refine ⟨_,z.mem_sounds (a.reprise m),fun X => ?_⟩
  rw [← (z.motion m).apply_inv_apply X,z.sound_motion_apply a]
  simp

namespace Recital

open Igneous.Freeze (swing)
variable {z} (a : z.Recital g r t X) {m : Move} {A : HGL Col ℝ}
include a

theorem carry (u : Realizes m A) (n : g.Mod (hfrob (hm A))) :
    z.Recital g r t (z.motion m X) where
  ready := a.ready
  gentle := a.gentle.motion m
  plays {k} h := by
    rw [register_plunk]
    obtain ⟨s,p⟩ := (register_valid a.zone k).mp h
    exact (a.responsive ((s.mostly a.zone).pull a.zone u n) p).image _
      (z.motion_sounds m) (fun _ => z.rowQuery_motion p m)
  zone := a.zone
  clock := a.clock
  fits := let ⟨_,b,c⟩ := a.fits; ⟨_,b,((z.motion m).box ..).mpr c⟩

theorem responsive_tap (hx : g.Mod (hvnorm x)) (i) :
    Loss.Responsive g z.sounds (z.rowTap r t x i) X :=
  a.responsive (points_physical a.zone a.clock hx).mostly (priced_basic _ _)

theorem responsive_ax (hx : g.Mod (hvnorm x)) :
    Loss.Responsive g z.sounds (z.rowAx r t x) X := by
  rw [z.rowAx_eq r a.clock]
  exact ((a.responsive_tap hx _).add (a.responsive_tap hx _)).smul (by rtrop [a.zone])

theorem points [z.PitchEngine] (s : Points z.E g r t v q x) (p : Priced T) :
    (z.rowQuery r v T q X).val =ₐ[g.v] (z.rowAx r t x X).val := by
  have h (i) : (z.rowQuery r v T q X).val =ₐ[g.v] (z.rowTap r t x i X).val :=
    a.points_eq s (points_physical a.zone a.clock s.mod) p (priced_basic _ _)
  rw [z.rowAx_eq r a.clock,Loss.smul_apply,Loss.add_apply]
  xrtrop only [h (std false),h (std true),a.zone]

theorem ax_motion [z.PitchEngine] (u : Realizes m A) (n : g.Mod (hfrob (hm A))) (hx : g.Mod (hvnorm x)) :
    (z.rowAx r t x (z.motion m X)).val =ₐ[g.v] (z.rowAx r t (swing A x) X).val := by
  have s := points_physical (E:=z.E) (r:=r) a.zone a.clock hx
  have p := priced_basic z.E (std false)
  refine ((a.carry u n).points s p).symm.trans ?_
  rw [z.rowQuery_motion p]
  exact a.points (s.pull a.zone u n) p

theorem ax_near {Y} (b : z.Recital g r t Y) (near : X.Near g Y)
    (hx : g.Mod (hvnorm x)) :
    (z.rowAx r t x X).val =ₐ[g.v] (z.rowAx r t x Y).val :=
  (a.responsive_ax hx).eq (b.responsive_ax hx) near

end Recital

end Archive
end OAI.NumberTheory.RankCircuits
