module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow.Glacier.Anchor
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow.Avalanche

/-!
# Winter freight plus dial receipts supply a blizzard
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow

open Supply Filter


open PIT Quilt
open scoped Ac

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
variable {A : Face} {q : ℤ} {r : Run A q} {n : ℕ}

namespace Glacier
variable (g : Glacier H r)

open Probe _root_.CategoryTheory
variable {d : A → ℕ}

namespace Mast

variable {g}
variable (m : g.Mast v d)

open Matches DG

variable [Db.Law]

variable (L : Raw H v ⥤ SubLine d r.patch ⥤ (vista H.st.U v).Obj)
variable (J : Raw H v ⥤ SubLine d r.patch ⥤ Pole d ⥤ (vista H.st.U v).Obj)

structure Heard : Prop where
  solo (t : Tilt H.st.U H.region) : Nonempty (Quilt.Solo
    (quill _ v ⊤ g.wide) m.screen (t.shift g.good ⋙ L) t.move (g.crop v d).good)
  joint (t : Tilt H.st.U H.region) : Nonempty (Quilt.Pair
    (quill _ v H.region g.s.inv) m.screen m.dawn (t.shift g.s.good ⋙ J) t.move)
  long c p : Long ((J.obj c).obj p)
  call (p : g.Port) (i : p.Visit) x :
    p.Carries x → Sounding m.dawn (slot M x) i.query

variable [RoofLaw] [BUP.Law] [H.st.U.CI] [Console.RaceLaw] [Filler.Law]
variable [RegionAPI] [GenerationAPI] [ZoomKit] [Console.BudgetLaw]

lemma load (h : m.Heard L J) (t : Tilt H.st.U H.region) :
    ∃ W : I → Heart, Nonempty (Magazine W (g.crop v d)
      (t.shift g.good ⋙ L) (t.shift g.s.good ⋙ J)) := by
  have : Countable (SubLine d r.patch) :=
    Function.Injective.countable (f := fun x => x.level) (by
      rintro ⟨_⟩ ⟨_⟩ e
      congr; ext : 2; exact e)
  obtain ⟨a,e,toll⟩ := allocate _ _ t.move m.bright.live m.bound
  have paid : g.Tickets m.t m.later a := fun i => toll.staked (.inr i)
  obtain ⟨stub,o⟩ := Stub.fill m.bright.aboard m.bright.bal m.dawnAir.feathery m.supply
  obtain ⟨j⟩ := h.joint t
  refine ⟨_,Catalog.magazine (t := m.screen)
    ⟨toll,fun x => toll.staked (.inl x),
      fun _ _ k => paid.free k,g.order,?_,?_,?_,_,m.disj,
      stub, fun c i => o _ (m.pin c i), fun n _ => m.camp n a paid t e⟩⟩
  · rw [e]
    exact (h.solo t).some
  · rw [e]
    exact j
  · rintro c (z|i)
    · exact ⟨_,⟨j.echo c z⟩,h.long _ _⟩
    · exact h.call _ (g.showUp m.t m.later i) _ ((g.pier i).seed c.grown)

variable {D : DGCat.{0}}
variable (j : (cpx (Raw H v) ⇉ D).Obj)
variable (P : (D ⇉ Probe.cat ℚ d (weather H.st.U v).sea).Obj)
variable (R : (D ⇉ Probe.cat ℚ (Sum.elim d d) (weather H.st.U v).sea).Obj)

lemma blizzard (h : m.Heard (cpx.ι _ ⋙ j.h ⋙ P.h ⋙ facet d r.patch _)
    (cpx.ι _ ⋙ j.h ⋙ R.h ⋙ Shuttle.duet d r.patch _)) :
    Blizzard j P R g :=
  m.load _ _ h

end Mast
end Glacier
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow
