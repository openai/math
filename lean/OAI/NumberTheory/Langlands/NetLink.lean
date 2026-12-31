module

public import OAI.NumberTheory.Langlands.BankAPI
import OAI.NumberTheory.Langlands.Price.Product.ProductBasic
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Link axioms and compatibility for framed probe nets

`Projector`: compare by adding a specific lane (display).
`Tensor`: combine on disjoint lane sets.

Both are Prop-valued on given functor families (ordinary, on the
triangle categories). Require enhancement existence but no coherence
of it; only object comparison for squares.
-/

public section

namespace OAI.NumberTheory.Langlands.Probe

open Price DG CategoryTheory Fock

variable {α : Type}

lemma Enhances.exact {C D : DGCat.{0}} [Stable C] [Stable D]
    {f : C.triCat ⥤ D.triCat} (e : Enhances f) : TriCat.Exact f := by
  obtain ⟨F,⟨i⟩⟩ := e
  exact F.exact.of_iso i

namespace Net

variable {L : α → Dial} {C D E : Finset α → DGCat.{0}}
  [∀ s, Stable (C s)] [∀ t, Stable (D t)] [∀ u, Stable (E u)]
  (m : Net L C) (n : Net L D) (o : Net L E)
  (P : Val (C ∅)) (Q : Val (D ∅)) (R : Val (E ∅))

variable {m n o P Q R} {s t u : Finset α} {z : α → ℂ}

lemma Projector.display [FrontAPI] {i} {f : AddFun C D i}
    (h : m.Projector n P Q i f) (e : Step s i t) (hz : z ∈ domain t) (zi : z i = Complex.I) :
    (m.price P s z).1.Display (n.price Q t z).1 (f e) := by
  induction s using Step.induction generalizing t with
  | empty =>
    obtain rfl := e.first_eq
    rw [n.price_edge Q e hz,price_empty,price_empty,zi]
    exact h.base
  | edge p ih =>
    obtain ⟨_,a,q⟩ := p.exchange e
    rw [m.price_edge P p (domain_mono e.subset hz), n.price_edge Q q hz]
    exact law.display (h.square a e p q) (h.enhances e)
      (ih a (domain_mono q.subset hz)) (hz _ q.here)

section Cut

lemma _root_.OAI.NumberTheory.Langlands.Fock.Cut.step_left {i} {v : Finset α} (e : Cut s t v)
    (p : Step u i v) (h : i ∈ s) :
    ∃ a, Cut a t u ∧ Step a i s := by
  obtain ⟨a,k⟩ := Step.exists_of_mem h
  refine ⟨a,⟨e.disjoint.mono_left k.subset,?_⟩,k⟩
  intro j
  rw [p.before,e.mem,k.before,or_and_right]
  refine or_congr Iff.rfl ⟨And.left,fun m => ⟨m,?_⟩⟩
  rintro rfl
  exact Finset.disjoint_left.mp e.disjoint h m

lemma _root_.OAI.NumberTheory.Langlands.Fock.Cut.lane_induction
    {r : ∀ s t u : Finset α, Cut s t u → Prop}
    (empty : r ∅ ∅ ∅ (.lunit ∅))
    (left : ∀ {s s' t u u' i} (e : Cut s t u) (e' : Cut s' t u'),
      Step s i s' → Step u i u' → r _ _ _ e → r _ _ _ e')
    (right : ∀ {s t t' u u' i} (e : Cut s t u) (e' : Cut s t' u'),
      Step t i t' → Step u i u' → r _ _ _ e → r _ _ _ e')
    (s t u) (e : Cut s t u) : r _ _ _ e := by
  induction u using Step.induction generalizing s t with
  | empty =>
    obtain rfl := Finset.subset_empty.mp e.left
    obtain rfl := Finset.subset_empty.mp e.right
    exact empty
  | edge p ih =>
    rcases e.mem.mp p.here with l|r
    · obtain ⟨_,w,k⟩ := e.step_left p l
      exact left w e k p (ih _ _ w)
    · obtain ⟨_,w,k⟩ := e.flip.step_left p r
      exact right w.flip e k p (ih _ _ w.flip)

end Cut

namespace Tensor

variable [FrontAPI] {F : MulFun C D E} (h : m.Tensor n o P Q R F)
include h

lemma product (e : Cut s t u) (hz : z ∈ domain u) :
    (m.price P s z).1.Product (n.price Q t z).1 (o.price R u z).1 (F e) := by
  induction s,t,u,e using Cut.lane_induction with
  | empty =>
    simp only [price_empty]
    exact h.base
  | left a b p q ih =>
    rw [m.price_edge P p (domain_mono b.left hz), o.price_edge R q hz]
    exact law.product (h.left_square a b p q) (h.left b) (fun X => (h.right b X).exact)
      (ih (domain_mono q.subset hz)) (hz _ q.here)
  | right a b p q ih =>
    rw [n.price_edge Q p (domain_mono b.right hz), o.price_edge R q hz]
    exact (law.product (f := (F a).flip) (g := (F b).flip) (h.right_square a b p q)
      (h.right b) (fun Y => (h.left b Y).exact)
      (ih (domain_mono q.subset hz)).flip (hz _ q.here)).flip

lemma lin_mul {U : Labels (C ∅)} {V : Labels (D ∅)} {W : Labels (E ∅)}
    (c : IsCharge U) (d : IsCharge V) (w : IsCharge W)
    (k : ∀ X Y, W (((F (.lunit ∅)).obj X).obj Y) = U X * V Y)
    (e : Cut s t u) (z) :
    ∀ X Y, o.lin u z W (((F e).obj X).obj Y) = m.lin s z U X * n.lin t z V Y := by
  induction s,t,u,e using Cut.lane_induction with
  | empty =>
    simp only [lin_empty]
    exact k
  | @left s s' t u u' i a b p q ih =>
    intro X Y
    have v : o.lin u z W ∘ ((F a).flip.obj Y).obj = n.lin t z V Y • m.lin s z U :=
      funext fun X => (ih X Y).trans (mul_comm _ _)
    have eq : (m.edge p).lin (z i) (o.lin u z W ∘ ((F a).flip.obj Y).obj) =
        (o.edge q).lin (z i) (o.lin u z W) ∘ ((F b).flip.obj Y).obj :=
      law.natural (h.left_square a b p q Y) (o.isCharge w _ _) _
    rw [v,map_smul] at eq
    rw [o.lin_edge q w,m.lin_edge p c]
    exact (congrFun eq X).symm.trans (mul_comm _ _)
  | @right s t t' u u' i a b p q ih =>
    intro X Y
    have v : o.lin u z W ∘ ((F a).obj X).obj = m.lin s z U X • n.lin t z V :=
      funext fun Y => ih X Y
    have eq : (n.edge p).lin (z i) (o.lin u z W ∘ ((F a).obj X).obj) =
        (o.edge q).lin (z i) (o.lin u z W) ∘ ((F b).obj X).obj :=
      law.natural (h.right_square a b p q X) (o.isCharge w _ _) _
    rw [v,map_smul] at eq
    rw [o.lin_edge q w,n.lin_edge p d]
    exact (congrFun eq Y).symm

end Tensor
end Net
end OAI.NumberTheory.Langlands.Probe
