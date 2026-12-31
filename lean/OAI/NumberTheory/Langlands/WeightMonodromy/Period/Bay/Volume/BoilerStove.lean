module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Boiler
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Stove
public import OAI.NumberTheory.Langlands.SplitBook.Precomp
import OAI.NumberTheory.Langlands.EN.Socket.View
import OAI.NumberTheory.Langlands.ScreenBasic
import OAI.NumberTheory.Langlands.PassiveSmooth
import OAI.NumberTheory.Langlands.ConeContraction
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Stove via smooth copy

Pull back the active book along the plain projection. Smooth and read HC
positive rays into it. We use the same projection to precompose watch.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Volume
open _root_.Filter EN Arrows.Scene.Windows
open scoped Ac

variable {r : Run} {b : Bay r} {u : ℕ → PosReal}
  {K : LabelKit} {G : Geo K} [Env] [Control G] [Split G] {A : ALab K}
  {S : Socket G} {wire : S.plan.Wire A} {v : b.Volume u}

abbrev wipe (v : b.Volume u) : Matrix r.C.I r.C.I v.R →+* Matrix r.C.I r.C.I v.R :=
  v.binder.ink.post.proj.mapMatrix

abbrev subbook (v : b.Volume u) (L θ) := (v.book L θ).precomp v.wipe

namespace Boiler

open Langlands

variable (B : v.Boiler S wire)

local notation "Mat" => Matrix r.C.I r.C.I v.R

abbrev look := B.watch.comp v.wipe

abbrev cast (h : ℝ) := ((S.W.eval h).endHom (S.box wire)).comp B.look

def pole (e : Mat) (t : ℝ) := S.view t wire (B.cast t e).range

abbrev rays := (S.poles wire).map B.screen.view

lemma pole_view (e : Mat) (t : ℝ) : B.screen.view (B.pole e t).state = B.rays.pt .pos (B.look e) t :=
  congrArg B.screen.view (S.poles_pos wire (B.look e) t).symm

lemma pole_cross (e : Mat) {s t d : ℝ} (h : Step s t d) :
    B.pole e s ≤ shift (B.pole e t) d := by
  have c := Cross.push h (X := wire.row) (Y := wire.row) (B.look e) (Cross.top S.W h _)
  rw [Mor.push_top,Mor.push_top] at c
  exact (S.cross_iff_view wire).mp c

def fire (L) (x : Em G A) := B.copy L (smth 0 L (B.screen.view x.state))

lemma pos (L θ) {e : Mat} (he : IsIdempotentElem e) :
    B.copy L (rayFlag 0 L (B.rays.pt .pos (B.look e))) = (v.subbook L θ).pos e := by
  apply B.read L θ (v.wipe e) _ (he.map v.wipe)
  ext i j
  exact v.binder.ink.post.proj_proj _

lemma rank (L θ) {e : Mat} (he : IsIdempotentElem e) :
    (v.subbook L θ).rk e = (S.poles wire).weight (B.look e) := by
  have hr : B.rays.Valid := S.poles_view wire B.guard
  rw [← (v.subbook L θ).pos_norm he.vreg, ← B.pos L θ he]
  have hn := B.sm.rayFlag_norm L (hr.isBTRay .pos (he.map B.look).vreg)
  rw [← B.zero L, (B.isometry L).dist_eq, hn, ← BTMetric.dist_eq_d₂, hr.norm_one .pos (he.map B.look).vreg]
  rfl

def stove (L : PosReal) (θ : r.Ship) :
    Stove (v.subbook L θ) (dilate L (b.sky ⟨u,L⟩)) A G where
  pole := B.pole
  smooth := B.fire L
  vert {e} he := by
    refine ⟨(v.subbook L θ).opposite he, ?_⟩
    rw [pairing_dilate _ _ L.property.le, pairing_dilate _ _ L.property.le]
    obtain ⟨p,n⟩ := B.level L θ (he.map v.wipe)
    dsimp [subbook, SplitBook.precomp]
    rw [p,n,mul_zero,add_zero]
  contract x y := by
    rw [fire,fire,(B.isometry L).dist_eq]
    refine (B.sm.contraction ..).trans ?_
    rw [← BTMetric.dist_eq_d₂]
    exact B.screen.hasResidual.dist_le _ _
  ray {e} he {t} ht := by
    have hr : B.rays.Valid := S.poles_view wire B.guard
    rw [fire,B.pole_view,B.sm.smth_cone L (hr.isBTRay .pos (he.map B.look).vreg) ht,
      (B.isometry L).coneAdd (B.zero L), (B.isometry L).dilate (B.zero L), B.vertical, B.pos L θ he]
  mass {e} he {t} ht := by
    rw [pole,S.rk_view,B.rank L θ he]
    exact S.poles_rank wire (he.map B.look).vreg ht
  range {e} _ {t} ht := by
    rw [pole, Em.shift_origin]
    refine ⟨S.view_nonneg .., ?_⟩
    simpa only [max_eq_right ht] using S.view_le t wire (B.cast t e).range
  mono {q p} h {s t} _ le := by
    have w := B.pole_cross q (.rise le)
    rw [shift_zero] at w
    refine w.trans ((S.view_le_view t wire).mpr ?_)
    rw [← h.rev,map_mul]
    exact Mor.range_seq_le ..
  layer {i} _ {s t} hs le := by
    apply B.pole_cross
    simpa only [max_eq_right hs,max_eq_right (hs.trans le)] using Step.fall le

lemma approx (e f : Mat) (D : ℝ) :
    ∀ᶠ L in atTop, dist (B.pole e 1) (B.pole f D) ^ 2 ≤
      dist (B.fire L (B.pole e 1)) (B.fire L (B.pole f D)) ^ 2 + 1 := by
  have ti (e : Mat) (t) : B.screen.Tight (B.pole e t).state := by
    have h := S.poles_tight wire B.guard .pos (B.look e) t
    rw [S.poles_pos] at h
    exact h
  have h := B.sm.tendsto_dist 0 (B.screen.view (B.pole e 1).state) (B.screen.view (B.pole f D).state)
  rw [← BTMetric.dist_eq_d₂,(ti ..).dist_eq (ti ..)] at h
  filter_upwards [(h.pow 2).eventually (Ioi_mem_nhds (sub_lt_self _ zero_lt_one))] with L b
  rw [fire,fire,(B.isometry L).dist_eq]
  exact sub_le_iff_le_add.mp b.le

end Boiler
end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Volume
