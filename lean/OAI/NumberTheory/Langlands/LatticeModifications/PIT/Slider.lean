module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Loaded

/-! # Sliding an abacus across a book revision, kit enlargement or heading change -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open _root_.CategoryTheory DG Filter

variable {I D E ι κ : Type} [AddCommGroup D] [AddCommGroup E]

def Entry.relabel (φ : D →+ E) : Entry I D →+ Entry I E where
  toFun v := ⟨v.width,v.year,φ v.yaw⟩
  map_zero' := by
    change Entry.mk 0 0 (φ 0) = _
    rw [map_zero]
    rfl
  map_add' v w := by
    change Entry.mk _ _ (φ (_ + _)) = _
    rw [map_add]
    rfl

@[instance_reducible]
def Sheet.relabel {N : I → Ac.{0}} (φ : D →+ E) (p : Sheet N D) : Sheet N E :=
  ⟨p.box,Entry.relabel φ p.tag⟩

variable {T : Type} [SmallCategory T] {M : Machine I} {R : M.Revision}
    (B : Playbill M D ι) (C : Playbill (M.revise R) E κ) (φ : D →+ E)
    (f : B.seeds.Map C.seeds)

/-- Agreement on sheets and matrix entries along a seed inclusion. -/
structure Playbill.Skid : Prop where
  covers : B.edict.st.TwinCover M R
  sheet (x : B.seeds.Obj) :
    (B.grove.sheet x).relabel φ = C.grove.sheet (f.obj x)
  edge {x y} (e : B.seeds.edge x y) :
    MX.TwinAt B.edict.st (B.grove.mx _ e) (C.grove.mx _ (f.map e))

variable (a : Abacus M D T) (b : Abacus (M.revise R) E T)

/-- Horizontal-agreement data for two abaci, over a rebooking, on common seeds. -/
structure Slider : Prop extends B.Skid C φ f where
  stamp : a.stamp.batch = b.stamp.batch
  reel : a.ruler.reel.Twin B.edict.st.U b.ruler.reel
  tag (t) : Entry.relabel φ (a.ruler.tag t) = b.ruler.tag t

namespace Slider

variable {B C φ f a b} (s : Slider B C φ f a b)
include s

theorem start (x : B.seeds.Obj) :
    (a.start B x).box = (b.start C (f.obj x)).box :=
  congr (congrArg Batch.mul s.stamp) (congrArg Sheet.box (s.sheet x))

theorem plate (x t) :
    (a.plate B x t).relabel φ = b.plate C (f.obj x) t := by
  apply Sheet.ext
  · exact (congr (congrArg Batch.mul (s.start x)) (s.reel.packet t) : _)
  · change Entry.relabel φ (a.plate B x t).tag = _
    rw [a.plate_tag,b.plate_tag]
    change Entry.relabel φ (_ + a.ruler.tag t) = _
    rw [map_add,s.tag]
    exact congrArg (· + b.ruler.tag t) (congrArg Sheet.tag (s.sheet x))


theorem live
    (l : ∀ w d, B.edict.head.live w d → C.edict.head.live w (φ d))
    {x t} (u : (a.roll B).live x t) :
    (b.roll C).live (f.obj x) t := by
  change C.edict.head.Live (b.plate C _ _).tag
  rw [← s.plate x t]
  exact l _ _ u

variable (h : a.Loaded B (.id _))
include h

theorem nav (x) {t u} (k : t ⟶ u) :
    MX.TwinAt B.edict.st (a.nav B x k) (b.nav C (f.obj x) k) := by
  have m : MX.TwinAt B.edict.st (a.ruler.reel.map k) (b.ruler.reel.map k) :=
    ⟨s.reel.packet _,s.reel.packet _,h.holds_packet _,h.holds_packet _,s.reel.agrees k⟩
  exact m.wl s.covers (s.start x) (h.holds_stamp.mul (h.holds_seed x))

theorem stroke {x y} (e : B.seeds.edge x y) (t) :
    MX.TwinAt B.edict.st (a.stroke B e t) (b.stroke C (f.map e) t) :=
  ((s.edge e).wl s.covers s.stamp h.holds_stamp).wr s.covers
    (s.reel.packet _) (h.holds_packet _)

open Supply

theorem placed (e : B.edict.st.U = C.edict.st.U)
    (k : ∀ᶠ i in B.edict.st.U.f, B.edict.st.K i ≤ C.edict.st.K i)
    {y} (p : 0 < y) (w : b.stamp.Scaled C.edict.st y) :
    b.Placed C y f := by
  obtain ⟨_,q⟩ := h.placed
  have t : a.stamp.text = b.stamp.text :=
    a.stamp.use.symm.trans ((congrArg Batch.use s.stamp).trans b.stamp.use)
  have go {c c' : Batch M.N} (v : c = c')
      (l : Allowed B.edict.st.U B.edict.st.K B.edict.st.F c.use)
      (u : a.stamp.Fits B.edict.st c) : b.stamp.Fits C.edict.st c' := by
    unfold Stamp.Fits Station.Before
    rw [← v, ← t, ← e]
    filter_upwards [k,u,l.valid,q.scaled.allowed.valid] with i k u l m
    intro x hx z hz
    unfold Kit.score
    rw [← k.2 x (l hx), ← k.2 z (m hz)]
    exact u x hx z hz
  refine ⟨p,w, fun t => go (s.reel.packet t) (h.ok t).allowed (q.packet t), fun x => ?_⟩
  have v := congrArg Sheet.box (s.sheet x)
  exact go v (h.setup.parcel x).allowed (q.seed x)

end Slider

variable {B C}

structure Grove.Slated (G : Grove M) (K : Grove (M.revise R))
    (f : G.graph.Map K.graph) : Prop where
  covers : G.hedge.st.TwinCover M R
  grain (x) : G.grain x = K.grain (f.obj x)
  twin {x y} (e : G.graph.edge x y) :
    MX.TwinAt G.hedge.st e.shoot.mx (f.map e).shoot.mx

theorem Hedge.Includes.slated {p : Hedge M} {q : Hedge (M.revise R)} (h : p.Includes q) :
    p.grove.Slated q.grove h.graph := by
  refine ⟨h.covers, fun _ => rfl, fun {x y} e =>
    ⟨rfl,rfl, (x.property.parcel ()).toClear.holds,
      (y.property.parcel ()).toClear.holds, ?_⟩⟩
  exact (h.twin x.property y.property _).mono fun _ t _ _ _ => t

theorem Shoot.twin_id {s : Station I} (c : s.TwinCover M R) {x y : Grain M.N}
    (h : s.Holds x.box) (e : x = y) :
    MX.TwinAt s (Shoot.id M x).mx (Shoot.id (M.revise R) y).mx := by
  subst y
  refine ⟨rfl,rfl,h,h,c.mono fun i u _ _ _ => ?_⟩
  exact Car.Twin.ofEq _ u rfl _


theorem Playbill.skid (s : B.Setup)
    {f : B.grove.graph.Map C.grove.graph} (h : B.grove.Slated C.grove f)
    (g : (relief B.edict.head.eff).Map (relief C.edict.head.eff)) (e : ∀ x, φ x = g.obj x) :
    B.Skid C φ (f.box g) := by
  have c := s.station ▸ h.covers
  refine ⟨c, ?_, ?_⟩
  · rintro ⟨x,d⟩
    change (B.grove.grain x).sheet (φ d) = (C.grove.grain (f.obj x)).sheet _
    rw [e,h.grain]
    rfl
  · intro x y a
    cases a with
    | horizontal a d =>
      rw [← s.station]
      exact h.twin a
    | vertical x a =>
      exact Shoot.twin_id c (s.parcel (x,0)).toClear.holds (h.grain x)

theorem Grove.Good.slated {G : Grove M} (h : G.Good) :
    G.Slated (R := M.R) G (.id _) :=
  ⟨Eventually.of_forall (fun _ => .refl ..), fun _ => rfl, fun {x y} _ =>
    ⟨rfl,rfl, ((h x).parcel ()).toClear.holds, ((h y).parcel ()).toClear.holds,
      Eventually.of_forall (fun _ _ _ _ => Car.Twin.refl _)⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
