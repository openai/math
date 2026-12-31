module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Garland
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Jolt

/-!
# Aligned silos and canonical needles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

open Actor Animator
open scoped Matrix
variable {A B : R.Alg}
variable {l : ℕ∞}
variable {f : Fan S}

lemma Shape.Animator.driver_congr {hl : 0 < l}
    {u v : S.Animator l A} {d d' q q'} {hu : u.Okay hl d q} {hv : v.Okay hl d' q'}
    (e : u = v) (e' : d = d') : driver hu = driver hv := by
  subst v d'
  refine Driver.ext ?_ ?_
  · exact Eq.refl (u.mat hl d)
  · exact Eq.refl (fun j => d • u.r j)

lemma Fan.whip_driver {hl : 0 < l} {a : S.Animator l A} {d q}
    (h : a.Okay hl d q) (z : S.LandVec A) :
    f.whip hl d a z = (driver h).turn f z := by
  refine Shape.land_ext rfl fun j i => ?_
  rw [Fan.whip, landCoord_vec, Driver.turn_landCoord]
  simp only [Pi.add_apply]
  refine add_right_inj _ |>.mpr ?_
  let p := (core.proj R.p A).hom.toRingHom
  change p d * _ * p (a.r j i) = _ * p (d * a.r j i)
  rw [map_mul, ← mul_assoc, mul_comm (p d)]

namespace Current
variable {X : Space R.k}
variable (C : Current S l X)

def steer (a : C.arr A) := driver a.fit

lemma steer_id (x : X A) : C.steer (C.id.app x) = 1 :=
  driver_one ..

lemma steer_comp (a b : C.arr A) (h) :
    C.steer (C.comp a b h) = C.steer b * C.steer a :=
  let hb : C.Fit a.x b.u := h.symm ▸ b.fit
  ((C.mul a b h).driver_eq hb a.fit).trans
    (congrArg (· * _) (driver_congr rfl (congrArg _ h)))

lemma steer_map (φ : A ⟶ B) (a) :
    (C.steer a).map φ = C.steer (C.arr.map φ a) :=
  (driver_map a.fit φ).trans (driver_congr rfl (C.d.naturality ..).symm)

end Current

lemma Air.steer_cast (C : Air S l) (a : S.Actor l A) (ha : a.Fits 0) :
    C.steer (C.cast a ha) = steering C.pos ha :=
  (driver_congr rfl C.d_zero).trans
    (driver_steering (ha.okay_zero C.pos 0 0))

namespace Silo
variable {O : Layer S}
section
variable {C : Air S O.level} (M : Silo O C) (d : M.space ⟶ f.land)

def Aligned : Prop :=
  ∀ {A} (a : C.arr A) (x : M.space A) (h),
    f.turn (C.steer a) (d.app x) = d.app (M.wind.act a x h)

variable {M d}

lemma Aligned.edge (p : M.Aligned d) {x y : M.space A} {a}
    (e : M.gd.Edge a x y) :
    f.turn (C.steer a.1.1) (d.app x) = d.app y := by
  rw [← e.src, ← e.tgt]
  exact p ..

def Aligned.thread (p : M.Aligned d) : Eiger.Thread M.gd (f.line.pull d) where
  act e := f.spin _ (p.edge e)
  bij e := f.spin_bij ..
  comp {_ _ _ _ a b _} e1 e2 e3 e v := f.spin_mul _ _ _ (by
    rw [← e]
    refine C.steer_comp _ _ ?_
    exact (M.wind.app_act ..).symm.trans ((congrArg M.t.app (e1.link e2)).trans b.2.symm))
      (p.edge e2) (p.edge e1) (p.edge e3) v
  natural φ _ _ hx hy ha v := f.spin_natural _ _ φ _ _
    ((d.naturality ..).symm.trans (congrArg _ hx))
    ((d.naturality ..).symm.trans (congrArg _ hy))
    (by rw [← ha]; exact C.steer_map ..) v

end

variable {hl : 0 < (O.level:ℕ∞)} {T : Trait S}

def Aligned.needle {M : Silo O (f.air T hl)} {d : M.space ⟶ f.land} (p : M.Aligned d) :
    Needle O hl T f := ⟨M, d, p.thread⟩

end Silo

namespace Needle
variable {O : Layer S} {hl : 0 < (O.level:ℕ∞)} {T : Trait S}
variable (P : Needle O hl T f)

def Spun : Prop := ∃ h : P.sil.Aligned P.dir, P.hor = h.thread

lemma spun_needle {M : Silo O (f.air T hl)} {d : M.space ⟶ f.land} (p : M.Aligned d) :
    p.needle.Spun := ⟨p, rfl⟩

variable {P}
lemma Spun.fixed (p : P.Spun) : P.hor.Fixes (f.boundary.pull P.dir) := by
  rw [p.choose_spec]
  intro _ _ _ _ e
  exact f.spin_boundary _ (Silo.Aligned.edge p.choose e)

lemma Spun.aero (p : P.Spun) (a : (f.air T hl).arr A) (x : P.space A) (h) :
    P.Whips x (P.sil.wind.act a x h) a.u := by
  intro z hz
  change a.x = P.sil.t.app x at h
  rw [← p.choose a x h, ← h]
  erw [Fan.whip_driver a.fit]
  exact hz.turn _

end Needle

lemma Fan.spin_congr {d d' : S.Driver A} {x y}
    {h : f.turn d x = y} {h' : f.turn d' x = y}
    (e : d = d') : f.spin d h = f.spin d' h' := by
  subst d'; rfl

namespace Needle
variable {O : Layer S} {hl : 0 < (O.level:ℕ∞)} {T : Trait S}
variable (P : Needle O hl T f)

def spDir := P.farm.spIncl ≫ P.dir
abbrev spL := P.hyper.pull P.farm.gdSp

variable {P}

lemma Spun.on_sp (p : P.Spun) {x y : P.farm.special.space A} {a}
    (e : P.farm.special.gd.Edge a x y) :
    ∃ he : f.turn (steering hl a.fits) (P.spDir.app x) = P.spDir.app y,
      P.spL.sheaf.act e = f.spin _ he := by
  have e' := e.push P.farm.gdSp
  have e₁ := Silo.Aligned.edge p.choose e'
  have e₂ : (f.air T hl).steer ((P.farm.gdSp.arr.app a).1.1) =
      steering hl a.fits := Air.steer_cast ..
  refine ⟨e₂ ▸ e₁, ?_⟩
  change P.hor.act e' = _
  rw [p.choose_spec]
  exact Fan.spin_congr e₂ (h := e₁)

end Needle

namespace Eiger.Thread
variable {X Y : Space R.k} {G : GD X} {H : GD Y} {L : QC.Line X}

lemma ext (s t : Thread G L)
    (h : ∀ {A} {x y : X A} {a} (e : G.Edge a x y), s.act e = t.act e) : s = t := by
  have : @Thread.act _ _ _ _ _ s = @Thread.act _ _ _ _ _ t := by
    funext _ _ _ _ e; exact h e
  cases s; cases t; cases this; rfl

def pull (s : Thread G L) {g : Y ⟶ X} (q : GD.Map H G g) : Thread H (L.pull g) :=
  let m := s.line.pull q
  ⟨m.sheaf.act, m.sheaf.act_bij, m.sheaf.act_act, m.sheaf.map_act⟩

variable {d d' : X ⟶ f.land} (u : ∀ {A}, G.arr A → S.Driver A)

def Follows (s : Thread G (f.line.pull d)) : Prop :=
  ∀ {A} {x y : X A} {a} (e : G.Edge a x y),
    ∃ h : f.turn (u a) (d.app x) = d.app y, s.act e = f.spin _ h

lemma line_eq (s : Thread G (f.line.pull d)) (t : Thread G (f.line.pull d'))
    (h : d = d') (hs : s.Follows u) (ht : t.Follows u) : s.line = t.line := by
  subst d'
  exact congrArg _ (ext s t fun e => (hs e).choose_spec.trans (ht e).choose_spec.symm)

end Eiger.Thread

namespace Needle
open Eiger
variable {O O' : Layer S} {hl : 0 < (O.level:ℕ∞)} {T : Trait S}
variable {hl' : 0 < (O'.level:ℕ∞)} {T' : Trait S}
variable (P : Needle O hl T f) (P' : Needle O' hl' T' f)

def spThread : Thread P.farm.special.gd (f.line.pull P.spDir) :=
  P.hor.pull P.farm.gdSp

lemma spL_pull (q : P.farm.Map P'.farm)
    (p : P.Spun) (p' : P'.Spun)
    (h : q.map ≫ P'.dir = P.dir) :
    P'.spL.pull q.special.gdMap = P.spL := by
  have hd : q.special.map ≫ P'.spDir = P.spDir := by
    erw [spDir, ← Category.assoc, q.comm, Category.assoc, h]
    rfl
  refine Thread.line_eq (G := P.farm.special.gd) (f := f)
    (d := q.special.map ≫ P'.spDir) (d' := P.spDir)
    (fun a => steering hl a.fits)
    (P'.spThread.pull q.special.gdMap) P.spThread hd ?_ (fun e => p.on_sp e)
  intro A x y a e
  let b := q.special.gdMap.arr.app a
  have he : steering hl' b.fits = steering hl a.fits :=
    steering_lower a.fits q.layer.le hl' b.fits
  beta_reduce
  rw [← he]
  exact p'.on_sp (e.push q.special.gdMap)

lemma xi_pull (q : P.farm.Map P'.farm)
    (p : P.Spun) (p' : P'.Spun)
    (h : q.map ≫ P'.dir = P.dir) :
    EPicR.pull q.special.gdMap P'.xi = P.xi := by
  rw [xi, xi, map_smul, EPicR.pull_cls, EPicR.pull_cls, EPicR.pull_cls]
  exact congrArg (fun L => _ • EPicR.cls L) (spL_pull P P' q p p' h)

end Needle

lemma Ordnance.PeakBody.dorsal_of_spun {A : Ordnance S} (X : A.PeakBody f)
    (p : X.P.Spun) : X.Dorsal :=
  X.dorsal_of_spin (fun e => p.on_sp e)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

namespace Needle
variable {O : Layer S} {hl : 0 < (O.level:ℕ∞)} {T : Trait S} {f : Fan S}
variable (P : Needle O hl T f) (N : Precision S)
variable {P N} {A B : R.Alg} (z : P.rock N A)

def drive := Animator.driver z.visit

lemma drive_map (φ : A ⟶ B) :
    (drive z).map φ = drive ((P.rock N).map φ z) := by
  refine (Animator.driver_map z.visit φ).trans (Animator.driver_congr rfl ?_)
  exact (f.gnat_map ..).trans (congrArg _ (P.sil.t.naturality ..).symm)

lemma twig_drive (h : P.sil.t.app z.x = (0 : R.Coord A)) :
    (f.air T hl).steer (twig z h).1.1 = drive z := by
  have h' : z.a.Okay hl 0 0 := by
    have v := z.visit
    rwa [Visits, h, f.gnat_zero, T.adjust_at_zero] at v
  refine ((f.air T hl).steer_cast ..).trans ((Actor.driver_steering h').symm.trans
    (Animator.driver_congr rfl ?_))
  rw [h, f.gnat_zero]

namespace Shake
variable (k : P.Shake N)

def Turns : Prop :=
  ∀ {A} (z : P.rock N A),
    f.turn (drive z) (P.dir.app z.x) = P.dir.app (k.dest.app z)

variable {k}

lemma Turns.boundary (p : k.Turns) (hP : P.Spun) :
    k.Carries P.hyper (f.boundary.pull P.dir) := by
  let i : (QC.pull (P.root N)).obj P.hyper.sheaf.val ⟶ (QC.pull k.dest).obj P.hyper.sheaf.val :=
    QC.Hom.mk' (fun z => f.spin _ (p z)) (by
      intro A B z z' φ h v
      exact (f.spin_natural _ _ φ (p z) (p z')
        ((P.dir.naturality ..).symm.trans (congrArg _ (congrArg Jolt.x h)))
        (((k.dest ≫ P.dir).naturality φ z).symm.trans (congrArg _ h))
        ((drive_map z φ).trans (congrArg _ h)) v).symm)
  have : IsIso i :=
    QC.isIso_of_app_bijective _ (by intro _ z; exact f.spin_bij _ (p z))
  refine ⟨asIso i, fun z => f.spin_boundary _ (p z), ?_⟩
  intro A z h v
  change f.spin _ (p z) v = P.hor.act (k.edge z h) v
  rw [hP.choose_spec]
  exact DFunLike.congr_fun (Fan.spin_congr
    (h := p z) (h' := Silo.Aligned.edge hP.choose (k.edge z h))
    (twig_drive z h).symm) v

end Shake
end Needle
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
