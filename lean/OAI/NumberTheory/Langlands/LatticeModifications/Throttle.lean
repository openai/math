module

public import OAI.NumberTheory.Langlands.LatticeModifications.Thrust
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Licensed
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.MarkTrace
import OAI.NumberTheory.Langlands.LatticeModifications.Sale
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-! # Thrust for deferred tickets -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Collapse Lab Chord

variable {ι κ : Type} {L : Lab ι} {K : Lab κ}

namespace Chord

variable (V : Venue K) (p : Route ι κ)

structure Engraved (L : Lab ι) (v : ι → ℝ) (S : Streak V.C)
    (T : Streak (V.defer L p).C) : Prop where
  runs : Runs (V.defer L p) T v
  tracks {G : Graph} (x : G.Rep V.C.Obj) :
    ((S.on x).post (V.delay L p).h).Tracks (T.on (x.post (V.delay L p).h))
  trace : Mark.Trace (V.deferCat L p).bup (fun _ => S.mark) T.mark

class EngravingLaw : Prop where
  engrave {ι κ : Type} {L : Lab ι} {K : Lab κ} {V : Venue K} {p : Route ι κ}
    (l : V.License L p) {v : ι → ℝ} {S : Streak V.C}
    (s : Runs V S (p.vec v)) : ∃ T, Engraved V p L v S T

variable {V p} {v : ι → ℝ}

section Mark

variable {C D : DGCat.{0}}

theorem rectify {n : Mark D} {x y : D.Obj}
    {f : x ⟶ y} (i : x ≅ x) (j : y ≅ n.obj x)
    (e : f ≫ j.hom = i.hom ≫ n.arrow x) :
    ∃ k : y ≅ n.obj x, f ≫ k.hom = n.arrow x := by
  refine ⟨j ≪≫ n.h.mapIso i.symm,?_⟩
  change f ≫ j.hom ≫ n.h.map i.inv = _
  rw [← Category.assoc,e,Category.assoc,← n.naturality,i.hom_inv_id_assoc]

theorem Streak.Hits.backs {S : Streak C} {a b : Mark C}
    (e : S.Hits a) (f : S.Hits b) :
    a.Backs b (𝟭 C.Obj) := by
  intro x
  change ∃ k : a.obj x ≅ b.obj x, a.arrow x ≫ k.hom = b.arrow x
  obtain ⟨i,j,h⟩ := e x
  obtain ⟨i',j',h'⟩ := f x
  exact rectify (i ≪≫ i'.symm) (j.symm ≪≫ j') (by rw [h,h']; simp)

end Mark

theorem Drives.defer [EngravingLaw]
    (l : V.License L p) {D : Type} [AddCommGroup D] {eff : D → Prop}
    {u : Tilt eff} {G : Graph} {x : (G.box (PIT.relief eff)).Rep V.C.Obj} {c : Mark V.C}
    (h : Drives V u x (p.vec v) c) :
    ∃ n, Drives (V.defer L p) u (x.post (V.delay L p).h) v n ∧
      Mark.Trace (V.deferCat L p).bup (fun _ => c) n := by
  obtain ⟨S,s,g,e⟩ := h
  obtain ⟨T,t⟩ := EngravingLaw.engrave l s
  refine ⟨_,⟨T,t.runs,(g.post _).of_tracks (t.tracks x).symm,T.hits⟩,fun X => ?_⟩
  obtain ⟨Y,f,m,w⟩ := t.trace X
  refine ⟨Y,f,m,w.mono ?_⟩
  rintro i ⟨j,hj⟩
  obtain ⟨k,hk⟩ := S.hits.backs e (X.1 i)
  change (S.mark.arrow _) ≫ _ = _ at hk
  exact ⟨j ≪≫ k, (Category.assoc ..).symm.trans (by rw [hj]; exact hk)⟩

end Chord

namespace PIT.Playbill

variable {J D : Type} [AddCommGroup D] {M : Machine J} {B : Playbill M D ι}
  [CanvasLaw] [PlayLaw] [BookLaw] {b : ℕ} {m : Seal.Mode}
  {u : Tilt B.edict.head.eff} {v : ι → ℝ} {V : Venue K} {p : Route ι κ}
  {a : Collapse.Mark ((B.scene L).sec m).C}
  {x : B.seeds.Rep V.C.Obj}
  {r : ℝ} {P : ((B.scene L).sec m).C ⟶ (V.defer L p).C}

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

theorem Thrust.ticket (h : B.studio.Valid L b) (z : B.Thrust L m u v a)
    (l : V.License L p) (f : (B.scene L).Ticket m V p x r P)
    {n} (d : Drives (Q := B.grove.graph) (V.defer L p) u (x.post (V.delay L p).h) v n) :
    a.BacksMap n P := by
  have := l.localFinite
  have t := Venue.Leg.of_shows (Venue.staffed (h.bench m)) l.staffed f.shows
  exact z.backs h (r := r) (Route.enters_id L) ⟨(Route.enters_id L).toSafe,fun hz => t hz⟩
    (l.seats m) l.staffed.bench (d.of_iso f.gen.some)


theorem Thrust.cross [EngravingLaw]
    (h : B.studio.Valid L b) (z : B.Thrust L m u v a)
    (l : V.License L p) (f : (B.scene L).Ticket m V p x r P)
    {c} (d : Drives (Q := B.grove.graph) V u x (p.vec v) c) :
    ∃ n, a.BacksMap n P ∧ Collapse.Mark.Trace (V.deferCat L p).bup (fun _ => c) n :=
  let ⟨n,d,t⟩ := d.defer l
  ⟨n,z.ticket h l f d,t⟩

end PIT.Playbill

end OAI.NumberTheory.Langlands.LatticeModifications
