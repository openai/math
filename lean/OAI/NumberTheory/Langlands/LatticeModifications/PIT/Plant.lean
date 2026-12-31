module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneGrain
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar

/-! # Seed algebra -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open DG _root_.CategoryTheory
open scoped Ac

variable {I : Type} {M : Machine I} {H : Hedge M}
variable {a b c : Grain M.N} {U : UFrame I}

theorem Shoot.ext {f g : Shoot M a b} (h : ∀ i, f.val i = g.val i) : f = g := funext h

namespace Shoot

theorem val_add (f g : Shoot M a b) (i) :
    (f+g).val i = f.val i + g.val i := rfl

theorem val_sum {κ : Type*} (s : Finset κ) (f : κ → Shoot M a b) (i) :
    (∑ k ∈ s, f k).val i = ∑ k ∈ s, (f k).val i :=
  map_sum (⟨⟨fun f : Shoot M a b => f.val i, rfl⟩, fun _ _ => rfl⟩ :
    Shoot M a b →+ _) _ _

@[refl]
theorem Same.refl (U : UFrame I) (f : Shoot M a b) : f.Same U f :=
  .of_forall fun _ => rfl

theorem Same.symm {f g : Shoot M a b} (h : f.Same U g) : g.Same U f :=
  h.mono fun _ h => h.symm

theorem Same.trans {f g k : Shoot M a b} (h : f.Same U g) (j : g.Same U k) : f.Same U k :=
  (h.and j).mono fun _ ⟨a,b⟩ => a.trans b

theorem Same.seq {f f' : Shoot M a b} {g g' : Shoot M b c}
    (h : f.Same U f') (j : g.Same U g') : (f.seq g).Same U (f'.seq g') :=
  (h.and j).mono fun _ z => congrArg₂ Ent.seq z.1 z.2

theorem seq_id (f : Shoot M a b) : f.seq (.id M b) = f :=
  Shoot.ext fun _ => Ent.seq_id _

theorem id_seq (f : Shoot M a b) : (id M a).seq f = f :=
  Shoot.ext fun _ => Ent.id_seq _

theorem seq_assoc {d} (f : Shoot M a b) (g : Shoot M b c) (h : Shoot M c d) :
    (f.seq g).seq h = f.seq (g.seq h) :=
  Shoot.ext fun _ => Ent.seq_assoc ..

end Shoot

namespace Guard.Coherent

variable {G : Guard M} {i : I} (g : G.Coherent i)
include g

theorem pipe {X Y Z : Atom (M.N i) Grade}
    {x : Ent (M.R i) (M.bench i).A X Y}
    {y : Ent (M.R i) (M.bench i).A Y Z}
    (u : G.accepts i x) (v : G.accepts i y) :
    G.accepts i (x.seq y) := g.seq u v _

theorem identity (X : Atom (M.N i) Grade) :
    G.accepts i (Ent.id _ _ X) := (g.id _).ofEq rfl

theorem safe_seq {X Y Z : M.N i}
    {x : (M.bench i).Arr X Y} {y : (M.bench i).Arr Y Z}
    (u : G.Safe i x) (v : G.Safe i y) :
    G.Safe i (x ≫ₐ y) := by
  rw [Guard.Safe, ← Car.thenTo_pure]
  exact g.seq u v _

end Guard.Coherent


namespace Hedge

abbrev Coherent (H : Hedge M) := H.guard.Good H.st.U

variable (h : H.Coherent)
include h

theorem legal_id (a : Grain M.N) : H.Legal (Shoot.id M a) :=
  ⟨.of_forall fun _ => le_rfl, .of_forall fun _ =>
    (Guard.coherent_ofRegion H.region).identity (a.atom _),
    h.mono fun _ g => g.identity (a.atom _)⟩

theorem Legal.seq {x : Shoot M a b} {y : Shoot M b c}
    (u : H.Legal x) (v : H.Legal y) : H.Legal (x.seq y) where
  width := (u.width.and v.width).mono fun _ p => p.1.trans p.2
  supports := (u.supports.and v.supports).mono fun _ p =>
    (Guard.coherent_ofRegion H.region).pipe (x := x.val _) (y := y.val _) p.1 p.2
  accepts := (h.and (u.accepts.and v.accepts)).mono fun _ p =>
    p.1.pipe (x := x.val _) (y := y.val _) p.2.1 p.2.2

def Arrow.id (h : H.Coherent) (a) : H.Arrow a a :=
  ⟨_, legal_id h a⟩

def Arrow.seq (x : H.Arrow a b) (h : H.Coherent) (y : H.Arrow b c) : H.Arrow a c :=
  ⟨_, Legal.seq h x.legal y.legal⟩

end Hedge


variable {C : Type} [Category.{0} C] [Preadditive C]

namespace Grove

structure Plants (G : Grove M) (X : G.graph.Rep C) : Prop where
  same {i j} (x y : G.edge i j) :
    x.shoot.Same G.hedge.st.U y.shoot → X.map x = X.map y
  id {i} (x : G.edge i i) :
    x.shoot = .id M _ → X.map x = 𝟙 _
  seq {i j k} (x : G.edge i j) (y : G.edge j k) (z : G.edge i k) :
    z.shoot = x.shoot.seq y.shoot → X.map z = X.map x ≫ X.map y
  sums {i j} {κ : Type} [Fintype κ] (x : κ → G.edge i j) (y : G.edge i j) :
    y.shoot.Same G.hedge.st.U (∑ k, (x k).shoot) →
    X.map y = ∑ k, X.map (x k)

end Grove
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
