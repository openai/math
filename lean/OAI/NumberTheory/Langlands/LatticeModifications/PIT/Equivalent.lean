module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Padder
public import OAI.NumberTheory.Langlands.DG.Graph.Rep.SpanBox
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
/-! # Interchangeable stocks give resolving restrictions -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open DG _root_.CategoryTheory Filter
open scoped Ac

variable {I : Type} {M : Machine I} {H : Hedge M}

namespace Hedge

variable {a b : Grain M.N}

structure Exchange (H : Hedge M) (a b : Grain M.N) where
  thru : H.Arrow a b
  fro : H.Arrow b a
  left : (thru.shoot.seq fro.shoot).Same H.st.U (.id M _)
  right : (fro.shoot.seq thru.shoot).Same H.st.U (.id M _)

theorem Basic.exchange (p : H.Basic) (e : a.w = b.w)
    (h : ∀ᶠ i in H.st.U.f, (M.bench i).rank (a.aux i) = (M.bench i).rank (b.aux i)) :
    Nonempty (H.Exchange a b) := by
  obtain ⟨s,hs,c⟩ := eventually_iff_exists_mem.mp <|
    (h.and (p.bank.and p.guard)).mono fun i v =>
      v.2.2.2 Unit (fun _ => a.aux i) (b.aux i) (by simpa using v.1.symm) _ v.2.1
  choose! u v tu tv l _ r using c
  change ∀ᶠ i in H.st.U.f, i ∈ s at hs
  refine ⟨⟨⟨_, Legal.fromWire e (fun i => u i ())
    (hs.mono fun i hi => (tu i hi ()).2) (hs.mono fun i hi => (tu i hi ()).1)⟩,
    ⟨_, Legal.fromWire e.symm (fun i => v i ())
    (hs.mono fun i hi => (tv i hi ()).2) (hs.mono fun i hi => (tv i hi ()).1)⟩,
    ?_,?_⟩⟩
  · filter_upwards [hs] with i hi
    dsimp [Shoot.seq,Shoot.val,Shoot.fromWire]
    erw [Ent.ofEq_seq,l i hi]
    rfl
  · filter_upwards [hs] with i hi
    have j := r i hi; rw [Fintype.sum_unique] at j
    dsimp [Shoot.seq,Shoot.val,Shoot.fromWire]
    erw [Ent.ofEq_seq,j]
    rfl

end Hedge

variable {C : Type} [Category.{0} C] [Preadditive C]

namespace Grove

variable {G : Grove M}

theorem Plants.seq_id {X : G.graph.Rep C} (p : G.Plants X) (k : G.hedge.Coherent)
    {i j} (e : G.edge i j) (f : G.edge j i)
    (l : (e.shoot.seq f.shoot).Same G.hedge.st.U (.id M _)) :
    X.map e ≫ X.map f = 𝟙 _ :=
  (p.seq e f (e.seq k f) rfl).symm.trans <|
    (p.same _ (Hedge.Arrow.id k _) l).trans (p.id _ rfl)

def Plants.iso {X : G.graph.Rep C} (p : G.Plants X) (k : G.hedge.Coherent)
    {i j} (e : G.hedge.Exchange (G.grain i) (G.grain j)) :
    X.obj i ≅ X.obj j :=
  ⟨X.map e.thru, X.map e.fro, p.seq_id k _ _ e.left, p.seq_id k _ _ e.right⟩

variable {A : Graph}

structure Equivalent (G : Grove M) (u : A.Map G.graph) : Prop where
  coherent : G.hedge.Coherent
  surj (i j) : Function.Surjective (u.map (i:=i) (j:=j))
  ess (i) : ∃ j, Nonempty (G.hedge.Exchange (G.grain (u.obj j)) (G.grain i))

theorem Equivalent.resolves {u : A.Map G.graph} (e : G.Equivalent u)
    {X : G.graph.Rep C} (p : G.Plants X) :
    X.Resolves u := by
  choose r s using e.ess
  let t i := (s i).some
  have l {i j} (f : G.edge (u.obj i) (u.obj j)) :
      (X.pre u).Span (i:=i) (j:=j) (X.map f) := by
    obtain ⟨g,rfl⟩ := e.surj i j f
    exact Graph.Rep.Span.edge (X:=X.pre u) g
  apply X.resolves_of u r (fun i => p.iso e.coherent (t i))
    (fun i => Graph.Rep.Span.edge (X:=X) (i:=u.obj (r i)) (j:=i) (t i).thru) (fun i => l (t _).thru)
  intro i j f
  change (X.pre u).Span (X.map (t i).thru ≫ X.map f ≫ X.map (t j).fro)
  rw [← p.seq _ _ (f.seq e.coherent (t j).fro) rfl,
    ← p.seq _ _ ((t i).thru.seq e.coherent _) rfl]
  exact l _


theorem curry_plants {J : Graph} {x : (G.graph.box J).Rep C} (h : x.Quiet)
    (p : ∀ d, G.Plants (x.row d)) :
    G.Plants (x.curry h) where
  same e f t := Graph.Rep.hom_ext fun d => (p d).same e f t
  id e t := Graph.Rep.hom_ext fun d => (p d).id e t
  seq e f g t := Graph.Rep.hom_ext fun d => (p d).seq e f g t
  sums {i j} _ _ e f t := Graph.Rep.hom_ext fun d => by
    change _ = (Graph.Rep.atObj d).map (∑ k, (x.curry h).map (i:=i) (j:=j) (e k))
    rw [Functor.map_sum]
    exact (p d).sums (i:=i) (j:=j) e f t

end Grove
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
