module

public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Binding
public import OAI.NumberTheory.Langlands.DG.Control
public import OAI.NumberTheory.Langlands.DG.Graph.Rep.SpanExtend
public import OAI.NumberTheory.Langlands.Price.HalfComplete
public import OAI.NumberTheory.Langlands.Price.MapBounded
public import OAI.NumberTheory.Langlands.DG.DMap.DMapExact

/-! Agreement on a quiver at a single price. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory DG

variable {A : DGCat.{0}} [Stable A] (P : Price A.triCat) {H : Graph} (x : H.Rep A.Obj)

/-- Generator matching criterion for maps out of the price. -/
structure Bonded : Prop where
  binds : ∀ {B : DGCat.{0}} [Stable B] {Q : Price B.triCat} {F G : Enh A B},
    Q.DirectComplete → P.MapBounded Q F.h → P.MapBounded Q G.h →
    (∀ a b, B.NoNeg (F.ob (x.obj a)) (G.ob (x.obj b))) →
    x.Binds F G

namespace Bonded
variable {x P}

theorem lift_iso {B : DGCat.{0}} [Stable B] {Q : Price B.triCat} {F G : Enh A B}
    (h : P.Bonded x) (c : Q.DirectComplete) (f : P.MapBounded Q F.h)
    (g : P.MapBounded Q G.h)
    (n : ∀ a b, B.NoNeg (F.ob (x.obj a)) (F.ob (x.obj b)))
    (e : x.post F.h ≅ x.post G.h) :
    ∃ u : F ≅ G, ∀ a, atV u.hom (x.obj a) = e.hom.app a :=
  (h.binds c f g (fun a b => (n a b).of_iso (.refl _) (Graph.Rep.isoAt e b))).lift_iso
    (h.binds c g f (fun a b => (n a b).of_iso (Graph.Rep.isoAt e a) (.refl _)))
    (h.binds c f f n)
    (h.binds c g g (fun a b => (n a b).of_iso (Graph.Rep.isoAt e a) (Graph.Rep.isoAt e b)))
    e

variable {H' : Graph} {k : H'.Map H}

theorem sparse (h : P.Bonded x) (s : x.Resolves k) : P.Bonded (x.pre k) := by
  constructor
  intro B _ Q F G c f g n
  have b : x.Binds F G := by
    refine h.binds c f g (fun i j => ?_)
    obtain ⟨_,u,_⟩ := s.cover i
    obtain ⟨_,v,_⟩ := s.cover j
    exact (n _ _).of_iso (F.h.mapIso u) (G.h.mapIso v)
  constructor
  · intro u v e
    exact b.injective (s.post_ext (fun i => congrArg (fun t => Graph.Rep.Hom.app t i) e))
  intro e
  obtain ⟨e',t⟩ := s.post_extend e
  obtain ⟨u,rfl⟩ := b.surjective e'
  exact ⟨u,Graph.Rep.hom_ext t⟩

theorem widen (h : P.Bonded (x.pre k)) (s : Function.Surjective k.obj) :
    P.Bonded x := by
  constructor
  intro B _ Q F G c f g n
  have b := h.binds c f g (fun i j => n _ _)
  rw [Graph.Rep.binds_iff]
  constructor
  · exact fun _ _ e => b.ext (fun i => e (k.obj i))
  intro e
  obtain ⟨u,t⟩ := b.lift ((Graph.Rep.preF k).map e)
  exact ⟨u,fun a => by obtain ⟨i,rfl⟩ := s a; exact t i⟩

end Bonded
end OAI.NumberTheory.Langlands.Price
