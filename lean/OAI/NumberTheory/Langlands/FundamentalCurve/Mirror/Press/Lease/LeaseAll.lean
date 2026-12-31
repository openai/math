module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Lease
public import OAI.CategoryTheory.Langlands.TensorAll

/-!
Leases on a finite tensor
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Lease

open CategoryTheory.Langlands

open scoped Ac

variable {τ L : Type} {N : Ac.{0}} [Tensor N]

def paste (s : Shape) {X : s.pos → N} (a : ∀ j, Lease τ L (X j)) : Lease τ L (s.eval X) :=
  Shape.rec
    (motive := fun s => (X : s.pos → N) → (∀ j, Lease τ L (X j)) → Lease τ L (s.eval X))
    (fun _ _ => idle τ L _)
    (fun _ v => v ())
    (fun _ _ l r _ v => (l _ fun j => v (.inl j)).tensor (r _ fun j => v (.inr j)))
    s X a

variable {p : Signs τ N}

private lemma signs_paste [AddCommGroup L] (hp : Signs.Closed p)
    (s : Shape) {X : s.pos → N} (a : ∀ j, Lease τ L (X j)) (ha : ∀ j, p (a j)) :
    p (paste s a) := by
  induction s with
  | one => exact hp.idle ..
  | leaf => exact ha ()
  | pair s t l r =>
    exact hp.tensor
      (l (fun j => a (.inl j)) (fun j => ha (.inl j)))
      (r (fun j => a (.inr j)) (fun j => ha (.inr j)))

private lemma paste_q (s : Shape) {X : s.pos → N} (a : ∀ j, Lease τ L (X j)) (x : L) :
    (paste s a).q x = ∑ j, (a j).q x := by
  induction s with
  | one => exact (Fintype.sum_empty _).symm
  | leaf => exact (Fintype.sum_unique (fun j => (a j).q x)).symm
  | pair s t l r =>
    let v : s.pos ⊕ t.pos → ℤ := fun j => (a j).q x
    exact (congrArg₂ (· + ·)
      (l (fun j => a (.inl j))) (r (fun j => a (.inr j)))).trans
        (Fintype.sum_sum_type v).symm

private lemma paste_emits (s : Shape) {X : s.pos → N} (a : ∀ j, Lease τ L (X j))
    (x : L) (d : s.pos → ℤ) (v : ∀ j, τ → Mor (X j) (X j))
    (h : ∀ j, (a j).emits x (d j) (v j)) :
    (paste s a).emits x (∑ j, d j) (fun t => s.map fun j => v j t) := by
  induction s with
  | one => exact ⟨Fintype.sum_empty _, rfl⟩
  | leaf =>
    rw [Fintype.sum_unique]
    exact h ()
  | pair s t l r =>
    exact ⟨_, _, _, _,
      l (fun j => a (.inl j)) _ _ (fun j => h (.inl j)),
      r (fun j => a (.inr j)) _ _ (fun j => h (.inr j)),
      Fintype.sum_sum_type (α₁ := s.pos) (α₂ := t.pos) d, rfl⟩

variable {J : Type} [Fintype J] {X : J → N}
variable (a : ∀ j, Lease τ L (X j))

def all : Lease τ L (tAll X) :=
  paste (tAll.shape J) fun j => a (tAll.index J j)

lemma signs_all [AddCommGroup L] (hp : Signs.Closed p) (h : ∀ j, p (a j)) :
    p (all a) :=
  signs_paste hp _ _ fun _ => h _

lemma all_q (x) : (all a).q x = ∑ j, (a j).q x :=
  (paste_q ..).trans ((tAll.index J).sum_comp (fun j => (a j).q x))

lemma all_emits (x) (d : J → ℤ) (v : ∀ j, τ → Mor (X j) (X j))
    (h : ∀ j, (a j).emits x (d j) (v j)) :
    (all a).emits x (∑ j, d j) (fun t => tAllMap fun j => v j t) := by
  rw [← (tAll.index J).sum_comp d]
  exact paste_emits _ _ _ _ _ (fun _ => h _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Lease
