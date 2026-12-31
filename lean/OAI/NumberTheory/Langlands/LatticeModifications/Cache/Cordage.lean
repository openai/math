module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Likeness
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Eyelet
public import OAI.NumberTheory.Langlands.Reservoir.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Liner.Bare
public import OAI.NumberTheory.Langlands.CatExact

/-!
# Cord evaluation on a roll

Receipt + Bare liner identify raw evaluation on the X crate with WX's
raw payload, and the map on a seed edge with its stationary drive.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

open _root_.CategoryTheory DG Emission PIT Supply Bench Reservoir

section

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
    [Serre.Available.{0}] {F : Folio M D ι}
    {s : F.Setting} {l : F.Liner s}
    {C A : Type} [Category.{0} C] [Category.{0} A]
    {y : F.seeds.Rep C} {J : s.E ⥤ A} {Γ : C ⥤ A} {p : F.Token}


private abbrev hor (j : D) (x z : F.hedge.grove.V)
    (d : F.hedge.grove.graph.edge x z) :
    F.seeds.edge (x,j) (z,j) := @Graph.BoxEdge.horizontal F.hedge.grove.graph (relief F.eff) x z d j

private lemma evaluate (r : Receipt y F.roll (l.view.cat ⋙ J) Γ p)
    (b : l.Bare) (j : D) (y₀ : F.hedge.grove.graph.Rep C) (he : y₀ = Graph.Rep.row y j) :
    ∃ e : ∀ x hx,
      Γ.obj (y₀.obj x) ≅ J.obj (s.see (l.wire (x,j) p hx)),
    ∀ x z hx hz d (u : Thread.Arr (l.wire (x,j) p hx) (l.wire (z,j) p hz)),
      u = (fun i => (F.stroke (hor j x z d) p).fire i (l.mask i)) →
      Γ.map (@y₀.map x z d) ≫ (e z hz).hom =
        (e x hx).hom ≫ J.map (s.arr u).cat := by
  subst y₀
  refine ⟨fun x h => r.iso _ h ≪≫ J.mapIso (b.iso (x,j) p h).iso.cat, ?_⟩
  rintro x z hx hz d _ rfl
  let f := hor (F := F) j x z d
  have h : CommSq (l.view.cat.map (F.roll.stroke f p))
      (b.iso (x,j) p hx).iso.cat.hom (b.iso (z,j) p hz).iso.cat.hom
      (l.read hx hz (F.stroke f p)).cat :=
    ⟨b.stroke f p hx hz⟩
  exact ((CommSq.mk (r.square f hx hz)).vert_comp (h.map J)).w

end

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]

namespace Perch
variable (h : Perch x U F G m)

abbrev cordage : Folio (x.machine m) Idle F :=
  ⟨h.billX.edict, h.billX.reader, h.hedgeX, h.billX.stamp⟩

abbrev tabX (v : h.seed) : h.cordage.seeds.Obj := (Shuttle.index v, 0)

end Perch

namespace Trolley

variable {h : Perch x U F G m} {M : Type}
    {p : h.tX.Packet}

def Wired (t : Trolley h M) (p : h.tX.Packet) : Prop :=
  ∀ v, t.HotX v p → h.billX.roll.live (h.tabX v) p

variable [GeneralizedBooleanAlgebra M]
    {t : Trolley h M} {n : Nick M h.X h.Y}
    (f : t.Friendly n p)

set_option backward.isDefEq.lazyProjDelta false in
theorem cord_evaluation
    {A : Type} [Category.{0} A]
    {s : h.cordage.Setting} {l : h.cordage.Liner s}
    (b : l.Bare) (J : s.E ⥤ A) (Γ : h.X.Obj ⥤ A)
    (r : Receipt (Stand.gen h.ex U F m) h.billX.roll (l.view.cat ⋙ J) Γ p)
    (hot : t.Wired p) :
    ∃ e : ∀ v hv, Γ.obj (h.Xgen v) ≅ J.obj (s.see (f.cord v hv)),
    ∀ v w hv hw (d : h.Edge v w),
      Γ.map (h.Xmove d) ≫ (e w hw).hom =
        (e v hv).hom ≫ J.map
          (s.arr (x := f.cord v hv) (y := f.cord w hw) (f.weft hv hw d)).cat := by
  obtain ⟨e,k⟩ := evaluate (F := h.cordage) (y := Stand.gen h.ex U F m)
    (p := p) (l := l) (J := J) r b 0 (Stand.posGen h.ex U F m) rfl
  exact ⟨fun v hv => e (Shuttle.index v) (hot v hv),
    fun v w hv hw d => k (Shuttle.index v) (Shuttle.index w) (hot v hv) (hot w hw)
      d (f.weft hv hw d) rfl⟩

end Trolley
end OAI.NumberTheory.Langlands.LatticeModifications.Cache
