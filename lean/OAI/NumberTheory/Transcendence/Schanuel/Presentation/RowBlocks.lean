module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorSolution

/-!
# Rectangles of rows

Static algebra for the tensor defect comparison.
Given generators G on K+X and H on L+Y, look at PP on K×Y
by conditioning on (K+X)×L, vs conditioning only on K×L.
When G increases (enlarging X-row span), first system can only shrink.
-/

@[expose] public noncomputable section

open Function Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace TensorBound

variable {K X L Y : Type}

/-- Shape of corner rows: the conditioning shape in a tensor product. -/
def cut (K X L Y : Type) :
    (((K ⊕ X) × L) ⊕ K × Y) → (K ⊕ X) × (L ⊕ Y)
  | Sum.inl (z,l) => (z, Sum.inl l)
  | Sum.inr (k,y) => (Sum.inl k, Sum.inr y)

/-- The corner rows are exactly the conditioning rows. -/
def cutEqv (K X L Y : Type) :
    (((K ⊕ X) × L) ⊕ K × Y) ≃ ((K × (L ⊕ Y)) ⊕ X × L) where
  toFun
    | Sum.inl (Sum.inl k,l) => Sum.inl (k, Sum.inl l)
    | Sum.inl (Sum.inr x,l) => Sum.inr (x,l)
    | Sum.inr (k,y) => Sum.inl (k, Sum.inr y)
  invFun
    | Sum.inl (k, Sum.inl l) => Sum.inl (Sum.inl k,l)
    | Sum.inl (k, Sum.inr y) => Sum.inr (k,y)
    | Sum.inr (x,l) => Sum.inl (Sum.inr x,l)
  left_inv := by rintro (⟨(_|_),_⟩|_) <;> rfl
  right_inv := by rintro (⟨_,(_|_)⟩|_) <;> rfl

theorem cut_eq : cut K X L Y =
    PP.zip K X L Y ∘ Sum.inl ∘ cutEqv K X L Y := by
  funext z
  rcases z with (⟨(_|_),_⟩|_) <;> rfl

theorem cut_injective : Injective (cut K X L Y) := by
  rw [cut_eq]
  exact (PP.zip ..).injective.comp (Sum.inl_injective.comp (cutEqv ..).injective)

/-- Rows in K×Y, conditioning on (K+X)×L. -/
@[implicit_reducible]
def photo [Fintype K] [Fintype X] [Fintype L]
    (g : Gen (K ⊕ X)) (h : Gen (L ⊕ Y)) : PP (K × Y) where
  K := (K ⊕ X) × L
  gen := (g.prod h).rows _ cut_injective

@[implicit_reducible]
def front (g : Gen (K ⊕ X)) : Gen K :=
  g.rows _ Sum.inl_injective

/-- Same outputs, conditioning only on K×L. -/
@[implicit_reducible]
def negative [Fintype K] [Fintype L]
    (g : Gen (K ⊕ X)) (h : Gen (L ⊕ Y)) : PP (K × Y) where
  K := K × L
  gen := ((front g).prod h).rows _ (Equiv.prodSumDistrib K L Y).symm.injective

lemma cond_photo [Fintype K] [Fintype X] [Fintype L]
    (g : Gen (K ⊕ X)) (h : Gen (L ⊕ Y)) :
    (photo g h).cond = g.prod (front h) := rfl

lemma cond_negative [Fintype K] [Fintype L]
    (g : Gen (K ⊕ X)) (h : Gen (L ⊕ Y)) :
    (negative g h).cond = (front g).prod (front h) := rfl

lemma gen_photo [Fintype X] [Fintype Y] (p : PP X) (q : PP Y) :
    (photo p.gen q.gen).gen =
      ((p.prod q).cond.rows _ (cutEqv p.K X q.K Y).injective) := by
  suffices ∀ i a, (photo p.gen q.gen).gen.mat i a =
      (((p.prod q).cond.rows _ (cutEqv p.K X q.K Y).injective)).mat i a from by
    exact Gen.mk.injEq .. |>.mpr ⟨rfl, heq_of_eq (Matrix.ext this)⟩
  rintro (⟨(_|_),_⟩|_) a <;> rfl

/-- Certificate that we enlarged the width of g, increasing row span
without changing span of conditioned rows K. -/
structure Lift [Fintype K] (g : Gen (K ⊕ X)) where
  Z : Type
  [fintype : Fintype Z]
  full : Matrix (K ⊕ Z) g.portLayout.port ℂ
  surj : Surj full
  sub : ∀ v, full *ᵥ v = 0 → g.mat *ᵥ v = 0
  rot : Matrix K K ℂ
  bij : Bijective rot.mulVec
  top : ∀ v, rot *ᵥ ((full *ᵥ v) ∘ Sum.inl) = (g.mat *ᵥ v) ∘ Sum.inl

attribute [instance] Lift.fintype

@[implicit_reducible]
def Lift.big [Fintype K] {g : Gen (K ⊕ X)} (c : Lift g) : Gen (K ⊕ c.Z) :=
  ⟨_, c.full, c.surj⟩

/-- Output basis change after enlarging in the first direction. -/
def Lift.spin [Fintype K] {g : Gen (K ⊕ X)} (c : Lift g) (Y : Type) :
    Matrix (K × Y) (K × Y) ℂ :=
  c.rot ⊗ₖ (1 : Matrix Y Y ℂ)

section

variable [Fintype K] [Fintype Y] {g : Gen (K ⊕ X)} (c : Lift g)

theorem Lift.spin_apply (x : K × Y → ℂ) (k : K) (y : Y) :
    (c.spin Y *ᵥ x) (k,y) = (c.rot *ᵥ (fun t => x (t,y))) k := by
  simp only [Lift.spin, kron_mulVec, one_mulVec]

theorem Lift.surj_spin : Surj (c.spin Y) :=
  Surj.kron c.bij.surjective Surj.one

end

variable [Fintype K] [Fintype L] {g : Gen (K ⊕ X)} {h : Gen (L ⊕ Y)}

def col {A : Type} (h : Gen (L ⊕ Y)) (v : A × h.portLayout.port → ℂ)
    (j : L ⊕ Y) (a : A) : ℂ := (h.mat *ᵥ (fun b => v (a,b))) j

def image (g : Gen (K ⊕ X)) (h : Gen (L ⊕ Y))
    (v : g.portLayout.port × h.portLayout.port → ℂ) (p : K × Y) : ℂ :=
  (g.mat *ᵥ col h v (Sum.inr p.2)) (Sum.inl p.1)

theorem photo_iff [Fintype X] (v : g.portLayout.port × h.portLayout.port → ℂ) (x : K × Y → ℂ) :
    (photo g h).Sol v x ↔
      (∀ l, g.mat *ᵥ col h v (Sum.inl l) = 0) ∧ image g h v = x := by
  rw [PP.Sol, funext_iff, Sum.forall]
  apply and_congr
  · erw [Prod.forall, forall_comm]
    exact forall_congr' fun l => Iff.trans
      (forall_congr' fun z => Eq.congr_left (kron_mulVec g.mat h.mat v z (Sum.inl l))) funext_iff.symm
  · refine Iff.trans (forall_congr' ?_) funext_iff.symm
    rintro ⟨k,y⟩
    exact Eq.congr_left (kron_mulVec g.mat h.mat v (Sum.inl k) (Sum.inr y))

theorem negative_iff (v : g.portLayout.port × h.portLayout.port → ℂ) (x : K × Y → ℂ) :
    (negative g h).Sol v x ↔
      (∀ l, (g.mat *ᵥ col h v (Sum.inl l)) ∘ Sum.inl = 0) ∧ image g h v = x := by
  rw [PP.Sol, funext_iff, Sum.forall]
  apply and_congr
  · erw [Prod.forall, forall_comm]
    exact forall_congr' fun l => Iff.trans
      (forall_congr' fun z => Eq.congr_left (kron_mulVec g.mat h.mat v (Sum.inl z) (Sum.inl l))) funext_iff.symm
  · refine Iff.trans (forall_congr' ?_) funext_iff.symm
    rintro ⟨k,y⟩
    exact Eq.congr_left (kron_mulVec g.mat h.mat v (Sum.inl k) (Sum.inr y))

theorem photo_implies_negative [Fintype X] (v : g.portLayout.port × h.portLayout.port → ℂ)
    (x : K × Y → ℂ) : (photo g h).Sol v x → (negative g h).Sol v x := by
  rw [photo_iff, negative_iff]
  exact fun ⟨a,b⟩ => ⟨fun l => by rw [a]; rfl, b⟩

omit [Fintype L] in
theorem Lift.image_big [Fintype Y] (c : Lift g) (v : g.portLayout.port × h.portLayout.port → ℂ) :
    c.spin Y *ᵥ image c.big h v = image g h v := by
  ext ⟨k,y⟩
  rw [c.spin_apply]
  exact congrFun (c.top (col h v (Sum.inr y))) k

private theorem pushed {A B : Type} [Fintype A] (p : PP A)
    (M : Matrix B A ℂ) (h : Surj M) (v : p.portLayout.port → ℂ) (x : B → ℂ) :
    (p.push M h).Sol v x ↔ ∃ y, p.Sol v y ∧ M *ᵥ y = x := by
  simp only [PP.Sol, PP.push, Gen.push, ← mulVec_mulVec, fromBlocks_mulVec]

  simp only [one_mulVec, zero_mulVec, zero_add, add_zero]
  constructor
  · intro h
    exact ⟨_, funext (by rintro (i|i); exact congrFun h (Sum.inl i); rfl),
      funext fun i => congrFun h (Sum.inr i)⟩
  · rintro ⟨y,e,rfl⟩
    rw [e]
    rfl

theorem Lift.photo_implies [Fintype X] [Fintype Y] (c : Lift g)
    (v : g.portLayout.port × h.portLayout.port → ℂ) (x : K × Y → ℂ) :
    ((photo c.big h).push _ c.surj_spin).Sol v x → (photo g h).Sol v x := by
  rw [pushed]
  rintro ⟨y, t, rfl⟩
  rw [photo_iff] at t ⊢
  exact ⟨fun l => c.sub _ (t.1 l), by rw [← t.2, c.image_big]⟩

theorem Lift.implies_negative [Fintype Y] (c : Lift g)
    (v : g.portLayout.port × h.portLayout.port → ℂ) (x : K × Y → ℂ) :
    (negative g h).Sol v x → ((negative c.big h).push _ c.surj_spin).Sol v x := by
  rw [negative_iff, pushed]
  rintro ⟨t,rfl⟩
  refine ⟨_, ?_, c.image_big v⟩
  rw [negative_iff]
  refine ⟨fun l => c.bij.injective ?_, rfl⟩
  rw [mulVec_zero]
  exact (c.top _).trans (t l)
