module

public import OAI.NumberTheory.Langlands.LatticeModifications.YStamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Lines
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Loaded

/-! # Twin readings with an eventually matching stamp -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG PIT Supply Filter ULPlan

namespace PIT.Viewer

variable {I : Type} {M : Machine I} (v : Viewer M) {i : I}

theorem obj_congr {a b : Batch M.N} (h : a i = b i) : v.obj a i = v.obj b i :=
  congrArg (fun p => (v.lamp i).eval.obj (M.wire i p)) h

theorem wl_congr {a b c d : Batch M.N} (f : MX M a b) (h : c i = d i) :
    ArrowEq (v.map (f.wl c) i) (v.map (f.wl d) i) := by
  have k (x y) (h : x = y) :
      ArrowEq ((v.lamp i).eye.map (M.fire i ((f.val i (v.mask i)).wl x)))
        ((v.lamp i).eye.map (M.fire i ((f.val i (v.mask i)).wl y))) := by
    cases h; exact .rfl
  exact k _ _ h

theorem ww_congr {a b c d : Batch M.N} (f : MX M a b) (e : Batch M.N) (h : c i = d i) :
    ArrowEq (v.map ((f.wl c).wr e) i) (v.map ((f.wl d).wr e) i) := by
  have k (x y) (h : x = y) :
      ArrowEq ((v.lamp i).eye.map (M.fire i (((f.val i (v.mask i)).wl x).wr (e i))))
        ((v.lamp i).eye.map (M.fire i (((f.val i (v.mask i)).wl y).wr (e i)))) := by
    cases h; exact .rfl
  exact k _ _ h

end PIT.Viewer

namespace Emission.Years

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {x : Years K T} {U : UFrame I} {F : Face} {m n : T.Records}

structure Shunt (x : Years K T) (U : UFrame I) (F : Face) (m n : T.Records) : Prop where
  includes : (x.stage U).Includes F m F n
  stamp : x.StampAE U F m n
  setup : ((x.stage U).bill F m).Setup
  left : ((x.stage U).bill F m).Cast
  right : ((x.stage U).bill F n).Cast

namespace Shunt
variable (s : x.Shunt U F m n)

abbrev j := s.includes.seeds F.plainHead.eff

abbrev B (_ : x.Shunt U F m n) := (x.stage U).bill F m
abbrev C (_ : x.Shunt U F m n) := (x.stage U).bill F n

theorem holdStamp : s.B.edict.st.Holds s.B.stamp.batch :=
  (s.setup.stamp.1.marked (D := Idle)).toClear.holds

theorem cover : s.B.edict.st.TwinCover (x.machine m) (x.machine n).R :=
  s.includes.covers

theorem holds (p : s.B.test.Packet) : s.B.edict.st.Holds p.val.box :=
  p.ok.toClear.holds

theorem holdContext (v) : s.B.edict.st.Holds (s.B.context v).sheet.box :=
  s.holdStamp.mul (s.setup.parcel v).toClear.holds

theorem context (v) :
    ∀ᶠ i in U.f, (s.B.context v).sheet.box i = (s.C.context (s.j.obj v)).sheet.box i :=
  s.stamp.mono fun i h =>
    congrArg (·.mul ((s.B.grove.sheet v).box i)) h

variable {p q : s.B.test.Packet} {p' q' : s.C.test.Packet}

theorem ae (e : p.val = p'.val) (v) :
    ∀ᶠ i in U.f,
      x.yearSight U F n (s.j.obj v) p' i = x.yearSight U F m v p i := by
  have a := (x.viewer m).twin_obj s.cover ((s.holdContext v).mul (s.holds p)) rfl
  exact ((s.context v).and a).mono fun i h =>
    (h.2.trans ((x.viewer n).obj_congr (congrArg₂ Pkt.mul h.1
      (congrArg (fun k => k.box i) e)))).symm

def jump (e : p.val = p'.val) (v) :
    s.C.roll.obj (s.j.obj v) p' ≅ s.B.roll.obj v p :=
  jumpIso (rankedJump (s.ae e v))

theorem live (e : p.val = p'.val) (v) :
    s.B.roll.live v p ↔ s.C.roll.live (s.j.obj v) p' := by
  rcases p' with ⟨b,u⟩
  change p.val = b at e
  subst b
  exact Eyelet.live ⟨p,u⟩ s.includes v

theorem stroke (e : p.val = p'.val) {v w} (a : s.B.seeds.edge v w) :
    s.C.roll.stroke (s.j.map a) p' ≫ (s.jump e w).hom =
      (s.jump e v).hom ≫ s.B.roll.stroke a p := by
  have skid := Playbill.skid (.id _) s.setup (C := s.C)
    (M := x.machine m) (R := (x.machine n).R) s.includes.slated (.id _) (fun _ => rfl)
  have edge := skid.edge a
  have view := ((edge.wl s.cover rfl s.holdStamp).wr s.cover (congrArg Sheet.box e)
    (s.holds p)).viewer s.cover (x.viewer m)
  exact rankedJump_square (s.ae e v) (s.ae e w) <|
    (view.and s.stamp).mono fun _ h =>
      (h.1.trans ((x.viewer n).ww_congr _ _ h.2)).symm.jump

def Coupled (a : p ⟶ q) (b : p' ⟶ q') :=
  ∃ f g,
    s.B.edict.program.Go false p.val q.val f ∧
    s.C.edict.program.Go false p'.val q'.val g ∧
    MX.TwinAt (M := x.machine m) (R := (x.machine n).R) s.B.edict.st f g ∧
    a = s.B.edict.program.arrow _ _ f ∧ b = s.C.edict.program.arrow _ _ g

theorem map (e : p.val = p'.val) (d : q.val = q'.val)
    {a : p ⟶ q} {b : p' ⟶ q'} (c : s.Coupled a b)
    {v} (l : s.B.roll.live v p) (r : s.B.roll.live v q) :
    s.C.roll.map (s.j.obj v) b ≫ (s.jump d v).hom =
      (s.jump e v).hom ≫ s.B.roll.map v a := by
  obtain ⟨f,g,A,B,t,rfl,rfl⟩ := c
  rw [s.left.map _ A l r,s.right.map _ B ((s.live e v).mp l) ((s.live d v).mp r)]
  have view := (t.wl s.cover rfl (s.holdContext v)).viewer s.cover (x.viewer m)
  exact rankedJump_square (s.ae e v) (s.ae d v) <|
    (view.and (s.context v)).mono fun _ h =>
      (h.1.trans ((x.viewer n).wl_congr _ h.2)).symm.jump

open Probe

variable {d : F → ℕ} {u : Lab.Stencil F F}

structure Fork (P : s.B.test.Pencil d u) (Q : s.C.test.Pencil d u) : Prop where
  high : s.B.studio.High P
  cover : u.Covers F.cone
  obj (t) : (P.f.obj t).val = (Q.f.obj t).val
  pair {t v} (f : t ⟶ v) : s.Coupled (P.f.map f) (Q.f.map f)

def Plays (p : x.Eyelet U F m n) :=
  ∃ (d : F → ℕ) (u : Lab.Stencil F F)
    (P : s.B.test.Pencil d u) (Q : s.C.test.Pencil d u),
    s.Fork P Q ∧ ∃ t, ∃ (a : p.left ⟶ P.f.obj t) (b : p.right ⟶ Q.f.obj t),
      IsIso (s.B.test.gen.map a) ∧ IsIso (s.C.test.gen.map b) ∧
      s.Coupled a b ∧ ∀ v, s.B.roll.live v p.left → s.B.roll.live v (P.f.obj t)

def forkMatch {P : s.B.test.Pencil d u} {Q : s.C.test.Pencil d u}
    (k : s.Fork P Q) :
    ((s.C.studio.film Q).pre s.j).Match (s.B.studio.film P) where
  live := (s.live (k.obj _) _).mp
  iso v t _ := s.jump (k.obj t) v
  test _ _ _ f := s.map (k.obj _) (k.obj _) (k.pair f)
  edge a _ _ _ := s.stroke (k.obj _) a

-- Control defeq costs
set_option backward.isDefEq.lazyProjDelta false in
theorem yStamp [CanvasLaw] [Pair.Illum.Gear.Gels] {i j}
    (v : s.B.studio.Valid F.cone i) (k : s.C.studio.Valid F.cone j)
    (cost : ∀ c ⦃z⦄, z ∈ F.cone.tube →
      (x.next U c F m F n).Shows ((x.venue U c F m).P.price z)
        ((x.venue U c F n).P.price z) 1)
    (plays : ∀ p : x.Eyelet U F m n, s.B.test.rank p.left = 1 → s.Plays p) :
    x.YStamp U F m n := by
  intro _ c w Y r y l z p one
  obtain ⟨d,u,P,Q,f,t,a,b,ha,_,pair,live⟩ := plays p one
  have : IsIso (s.B.studio.test.gen.map a) := ha
  obtain ⟨i,g,e⟩ := Studio.fieldSquare (P := P) (Q := Q) (R := s.C.roll)
    (U := s.B.studio) (T := s.C.test) (G := s.C.seeds)
    (m := c) (L := F.cone) (Y := Y) (F := x.next U c F m F n)
    (g := s.j) v k w (s.forkMatch f) y l z f.high f.cover (cost c) t a b
  have h : p.left.val = p.right.val := rfl
  exact ⟨i,g,fun j => ⟨s.ae h j,fun x y =>
    e j (live j x) x y _ (s.map h (f.obj t) pair x (live j x))⟩⟩

end Shunt
end Emission.Years
end OAI.NumberTheory.Langlands.LatticeModifications
