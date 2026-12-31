module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Tilt
public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Play
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill
public import OAI.NumberTheory.Langlands.LatticeModifications.Certify
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-! # Sweeping raw stations using relays -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Collapse Lab PIT

variable {D ι κ : Type} [AddCommGroup D] {L : Lab ι} {K : Lab κ}

namespace Chord

variable {eff : D → Prop} {Q : Graph}

def Drives (V : Venue L) (u : Tilt eff) (x : (Q.box (relief eff)).Rep V.C.Obj)
    (v : ι → ℝ) (a : Collapse.Mark V.C) : Prop :=
  ∃ S : Streak V.C, Runs V S v ∧ u.Guides S x ∧ S.Hits a

variable {V : Venue L} {u : Tilt eff} {v : ι → ℝ} {a : Collapse.Mark V.C}

theorem Drives.of_iso {x y : (Q.box (relief eff)).Rep V.C.Obj}
    (h : Drives V u x v a) (e : y ≅ x) : Drives V u y v a :=
  let ⟨S,r,g,h⟩ := h
  ⟨S,r,Tilt.Guides.of_iso e g,h⟩

theorem Drives.reindex {D' : Type} [AddCommGroup D'] {eff' : D' → Prop} {Q' : Graph}
    {x : (Q.box (relief eff)).Rep V.C.Obj} (h : Drives V u x v a)
    (f : Q'.Map Q) (g : (relief eff').Map (relief eff)) {u' : Tilt eff'}
    (e : ∀ d t, g.obj d + u.off t = g.obj (d + u'.off t)) :
    Drives V u' (x.pre (f.box g)) v a :=
  let ⟨S,r,b,h⟩ := h
  ⟨S,r,Tilt.Guides.reindex f g e b,h⟩

namespace Tilt

variable {A B : Type*} [Category* A] [Category* B]
  {x : (Q.box (relief eff)).Rep A}
  {y : Ray ((Q.box (relief eff)).Rep A)}

theorem Steady.of_post (F : A ⥤ B)
    (f : ∀ i j, Function.Injective (F.map (X := x.obj i) (Y := x.obj j)))
    (h : u.Steady (x.post F)) : u.Steady x where
  nat s _ _ e := f _ _ (by rw [F.map_comp,F.map_comp]; exact h.nat s e)
  half s i := f _ _ (by rw [F.map_comp]; exact h.half s i)

theorem Coaches.steady (h : u.Coaches x y) : u.Steady x := by
  obtain ⟨c⟩ := h
  constructor
  · intro s i j e
    apply (cancel_epi (Graph.Rep.isoAt (c.app s.l) i).hom).mp
    change (c.app s.l).hom.app i ≫ (x.pre _).map e ≫ _ =
      (c.app s.l).hom.app i ≫ _ ≫ (x.pre _).map e
    rw [← Category.assoc, ← (c.app s.l).hom.naturality, Category.assoc,
      ← c.nat, ← Category.assoc, (y.seg s).naturality, Category.assoc,
      (c.app s.r).hom.naturality, ← Category.assoc, c.nat, Category.assoc]
  · intro s i
    apply (cancel_epi (Graph.Rep.isoAt (c.app s.l) i).hom).mp
    change (c.app s.l).hom.app i ≫ _ = (c.app s.l).hom.app i ≫ _
    rw [← Category.assoc, ← c.nat s.L, Category.assoc, ← c.nat s.R,
      ← Category.assoc, ← c.nat s]
    rw [← y.half s]
    rfl

end Tilt

end Chord

namespace PIT.Playbill

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

open Chord

variable {J : Type} {M : Machine J} (B : Playbill M D ι)

abbrev Thrust (L : Lab ι) (m : Seal.Mode) (u : Tilt B.edict.head.eff)
    (v : ι → ℝ) (a : Collapse.Mark ((B.scene L).sec m).C) :=
  Drives (Q := B.grove.graph) ((B.scene L).sec m) u ((B.scene L).gen m) v a

abbrev Spark (Y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint B.studio.heart)
    (h : B.test.Feasible Y.metal.C) (u : Tilt B.edict.head.eff)
    (v : ι → ℝ) (a : Collapse.Mark (B.test.Rep Y.metal.C)) :=
  Drives (Q := B.grove.graph) (B.test.venue Y.metal.price h) u (B.studio.shadow Y) v a

variable [CanvasLaw] {B} {b : ℕ} (h : B.studio.Valid L b)
  {m : Seal.Mode} {u : Tilt B.edict.head.eff}
  {v : ι → ℝ} {a : Collapse.Mark ((B.scene L).sec m).C}
include h

section Back

variable [Finite κ] {W : Venue K} {p : Route ι κ}
    {P : ((B.scene L).sec m).C ⟶ W.C} {r : ℝ} {d : ℕ} {c : Collapse.Mark W.C}


theorem relay (e : p.Enters L K) (f : ((B.scene L).sec m).Passport W p r P)
    (k : W.Seated m) (w : W.P.Bench d)
    {x : Score (B.scene L) m}
    (hx : u.Coaches (Q := B.grove.graph) ((B.scene L).gen m) x)
    {T : Streak W.C} (t : Runs W T (p.vec v))
    (g : u.Guides (Q := B.grove.graph) T (((B.scene L).gen m).post P.h)) :
    Relay (B.scene L) m W p P v x T :=
  ⟨h.rich.finite,inferInstance,e,⟨_,f⟩,h.ready,h.tiny m,k,⟨_,h.bench m⟩,⟨_,w⟩,t,
    (hx.post P.h).tracks g⟩

theorem Thrust.backs [PlayLaw]
    (z : B.Thrust L m u v a)
    (e : p.Enters L K) (f : ((B.scene L).sec m).Passport W p r P)
    (k : W.Seated m) (w : W.P.Bench d)
    (g : Drives (Q := B.grove.graph) W u (((B.scene L).gen m).post P.h) (p.vec v) c) :
    a.BacksMap c P := by
  obtain ⟨S,s,i,hS⟩ := z
  obtain ⟨T,t,j,hT⟩ := g
  exact (relay h e f k w i t j).backs ⟨s,.refl⟩ hS hT

end Back

variable [PlayLaw]
    {Y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint B.studio.heart} {r : ℝ} (y : Y.Good r)
    {c : Collapse.Mark (B.test.Rep Y.metal.C)}

theorem Thrust.square (z : B.Thrust L m u v a)
    (q : B.Spark Y (h.priced y).feasible u v c) :
    a.BacksMap c (B.studio.look Y L m) := by
  have : Finite ι := h.rich.finite
  refine z.backs h (.of_maps (fun _ hz => h.inside hz)) (h.passport m y)
    (fun _ hz => m.complete ((h.priced y).complete hz)) (h.priced y).bench ?_
  exact q.of_iso (h.look m y).gen.some

theorem Spark.thrust (m : Seal.Mode)
    (q : B.Spark Y (h.priced y).feasible u v c) :
    ∃ a, B.Thrust L m u v a := by
  have : Finite ι := h.rich.finite
  obtain ⟨T,t,g,_⟩ := q.of_iso (h.look m y).gen.some
  have hx : u.Steady (Q := B.grove.graph) ((B.scene L).gen m) :=
    Tilt.Steady.of_post _ ((h.tiny m).faithful (h.look m y).shows) g.steady
  have r := relay h (v := v)
    (.of_maps (fun _ hz => h.inside hz)) (h.passport m y)
    (fun _ hz => m.complete ((h.priced y).complete hz)) (h.priced y).bench hx.coaches
    t g
  obtain ⟨S,s,i⟩ := r.stage u.base
  exact ⟨S.mark,S,s,hx.coaches.of_tracks i,S.hits⟩

end PIT.Playbill

end OAI.NumberTheory.Langlands.LatticeModifications
