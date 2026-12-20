/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Projection
public import OAI.NumberTheory.RankCircuits.Torque.Spar.Heading

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Assembly.Silhouette
open Ink

variable {z : Archive}
  {X Y : ∀ s, (z.main.X s).Flag}

lemma add (x : Silhouette z X) (y : Silhouette z Y) :
    Silhouette z (fun s => X s + Y s) where
  legal := by have hx : Legal X := x.legal; have hy : Legal Y := y.legal; legal
  halves hs hl hr h := by
    have a := x.halves hs hl hr h; have b := y.halves hs hl hr h
    refine ⟨a.selfFits.add b.selfFits,a.leftFits.add b.leftFits,a.rightFits.add b.rightFits,?_⟩
    rw [Iso.move_add, ← Flag.add_prod]
    rename_i s l r c
    have nn := Flag.d₁_nonneg ((crack z hs h).move (X s) + (crack z hs h).move (Y s))
      ((X l).prod (X r) + (Y l).prod (Y r))
    xrtrop -triggers only [a.error,b.error,Flag.d₁_add_add ((crack z hs h).move (X s))
      ((X l).prod (X r)) ((crack z hs h).move (Y s)) ((Y l).prod (Y r)),nn]

lemma scale (x : Silhouette z X) {c : ℝˢ} (m : gS.Mod c) :
    Silhouette z (fun s => (X s).scale c) where
  legal := by have hx : Legal X := x.legal; legal
  halves hs hl hr h := by
    have a := x.halves hs hl hr h
    refine ⟨a.selfFits.scale m,a.leftFits.scale m,a.rightFits.scale m,?_⟩
    rw [Iso.move_scale, ← Flag.scale_prod, Flag.d₁_scale]
    xrtrop only [a.error,m]

lemma ramp (z : Archive) :
    Silhouette z z.main.rampX where
  legal := by legal
  halves {s l r} _ hs hl hr h := by
    let f u := (z.main.rampX_box u).fits (g:=gS) (by xtrop)
    refine ⟨f _,f _,f _,?_⟩
    rw [Flag.d₁_of_le,Flag.tr_prod,Iso.tr_move,
      (z.main.rampX_fair (live hl)).tr,(z.main.rampX_fair (live hr)).tr,
      (z.main.rampX_fair (live hs)).tr]
    · xrtrop only
    intro t
    rw [Iso.cut_move,Flag.cut_prod]
    simp only [crack]
    rw [Hom.image_le]
    intro _ x a
    rw [Hom.mem_preimage, Hom.pair_apply, Sub.mem_prod]
    exact ⟨(z.main.rampX_res (live hs) h.left t) (Hom.mem_image.mpr ⟨x,a,by simp⟩),
      (z.main.rampX_res (live hs) h.right t) (Hom.mem_image.mpr ⟨x,a,by simp⟩)⟩

private lemma crackMask {s l r : Slot} {c : ℝˢ} (hs : s.Good gS)
    (h : s.Halves c l r) (b : Swatch z.Spect) :
    (crack z hs h).image ((z.helm s).mask b).range =
      ((z.helm l).mask b).range.prod ((z.helm r).mask b).range := by
  have a := (z.wire (live hs)).ok_mask b
  have e : (crack z hs h).comp ((z.helm s).mask b) =
      (((z.helm l).mask b).prod ((z.helm r).mask b)).comp (crack z hs h).hom := by
    simp only [crack,Board.mask]
    ext x
    simpa using And.intro (Hom.congr ((link_res z (live hs) h.left).seat a) x)
      (Hom.congr ((link_res z (live hs) h.right).seat a) x)
  rw [← Hom.image_top,← Hom.image_comp,e,Hom.image_comp]
  simp [Curve.Bundle.range_prod_eq]

lemma stripe {f : Paint z.Spect} (p : Printable z.main.G f) (h : ∀ i, |f i| ≤ 1) :
    Silhouette z (fun s => (z.helm s).stripe f) where
  legal := by legal
  halves hs hl hr m := by
    have b {s} (u : Slot.Good gS s) :=
      (((z.wire (live u)).stripe p).box (z.wire (live u)) h).fits (g:=gS) (by xtrop)
    refine ⟨b hs,b hl,b hr,?_⟩
    convert show (0:z.main.G.R) ≺ₐ[z.main.G.res gS.v] 1 by xrtrop only
    refine (congrArg (Flag.d₁ · _) ?_).trans (Flag.d₁_self _)
    ext t
    rw [Iso.cut_move,Flag.cut_prod]
    rw [(z.wire (live hs)).stripe p t,(z.wire (live hl)).stripe p t,
        (z.wire (live hr)).stripe p t,crackMask]

variable {m : ℕˢ} {D : Rotor z.Spect m} {t : ℝˢ}

lemma sorted (v : D.Valid t) (o) : Silhouette z (fun s => D.sorted z s o) :=
  ((ramp z).scale (by xtrop only)).add (stripe (v.ink o) (D.paint_abs o))

lemma gate (v : D.Valid t) (T : Torch z) : Silhouette z (D.gate T) := by
  have p : Projected z (D.pulse z) :=
    ⟨by legal, fun hs _ e => (link_res z (live hs) e).pilot _⟩
  have y : Projected z (fun s => T.yaw s (-D.k)) :=
    ⟨by legal, fun hs _ e => (link_res z (live hs) e).yaw _ _⟩
  exact y.act (p.act (sorted v _))

lemma pools (s) (x : Silhouette z X) (y : Silhouette z Y) :
    Pools gS s (fun u => (X u).npair (Y u)) := by
  have e {a} (m : Slot.Good gS a) :
      z.main.G.res a.mu * (X a).npair (Y a) = (X a).pair (Y a) := by
    rw [Flag.npair_eq, ← z.main.volumeUnit_X (by xtrop)]
    exact mul_div_cancel₀ _ (z.main.X a).volumeUnit_pos.ne'
  intro a l r c h _ _ ha hl hr
  rw [e ha,e hl,e hr]
  exact (x.halves ha hl hr h).pair (y.halves ha hl hr h) (by xtrop only)

private lemma pools_sub {G g : Scale} {s : Slot} {f f' : Slot → G.R}
    (p : Pools g s f) (q : Pools g s f') : Pools g s (fun u => f u - f' u) := by
  intro a l r c h e t ha hl hr
  rw [mul_sub,mul_sub,mul_sub,sub_add_sub_comm]
  xtrop -triggers only [p h e t ha hl hr,q h e t ha hl hr]

lemma pooled {s : Slot} {n : ℕˢ} [Nonempty (HFin n)] (hs : s.Good gS) (m : gS.Mod n)
    {A B : ∀ s, (z.main.X s).Flag} (x : Silhouette z X) (y : Silhouette z Y)
    (a : Silhouette z A) (b : Silhouette z B) :
    let f := fun t => ((X t).npair (A t) - (Y t).npair (A t)) -
      ((X t).npair (B t) - (Y t).npair (B t))
    (∀ i : HFin n, f (s.sector i) ≺ 1) → f s ≺ 1 := by
  intro f h
  have p : Pools gS s f := pools_sub (pools_sub (x.pools s a) (y.pools s a))
    (pools_sub (x.pools s b) (y.pools s b))
  have l : Legal f := by
    rcases x with ⟨_,_⟩; rcases y with ⟨_,_⟩
    rcases a with ⟨_,_⟩; rcases b with ⟨_,_⟩
    unfold f; legal
  have : Testable (HFin n) := by rw [testable_iff_card,hcard_hFin]; trop only [m]
  have c := mean_close (p:=fun i : HFin n => f (s.sector i)) (y:=0) (v:=2) (by legal) (fun i => by xtrop [h i])
  xtrop -triggers only [c,p.mean m (by xtrop) hs l]
