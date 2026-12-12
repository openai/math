/-
Includes adaptations (modified code) from
OAI.NumberTheory.Transcendence.Schanuel.Presentation.Core and .Ops
(the normal-form operations and their solution semantics).
Also builds on TensorArrays.Slate. See further credits upstream.
-/
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.TagCalculus

/-!
# Operations on presentations

* Rearranging or applying independent rows to the output;
  conditioning.
* Block sums and products of presentations.
* Generators.
* Selected solution semantics, and their normal forms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays

open OAI.NumberTheory.Transcendence.Schanuel.Presentation Matrix
open scoped Classical Kronecker

namespace Tablet

variable {X Y Z I : Type} {k : Subfield ℂ}

/-! ### Changing rows -/

section

@[implicit_reducible]
def push [Fintype X] (p : Tablet X) (M : Matrix Y X ℂ) (h : Surj M) : Tablet Y where
  clay := p.clay
  K := p.K
  rs := fromBlocks 1 0 0 M * p.rs
  surj := (Surj.one.blocks h).mul p.surj

lemma Over.push [Fintype X] {p : Tablet X} (f : p.Over k) {M : Matrix Y X ℂ}
    (m : InMat k M) (h : Surj M) : (p.push M h).Over k :=
  ⟨f.1, (InMat.one.blocks .zero .zero m).mul f.2⟩

lemma push_pack [Fintype X] (p : Tablet X) (M : Matrix Y X ℂ) (h : Surj M) (s) :
    (p.push M h).pack s = (p.pack s).push M h :=
  congrArg (PP.mk p.K) (p.clay.panel_mul s p.rs p.surj _ (Surj.one.blocks h))

lemma sol_push [Fintype X] (p : Tablet X) (M : Matrix Y X ℂ) (h : Surj M) (v y) :
    (p.push M h).Sol v y ↔ ∃ x, p.Sol v x ∧ M *ᵥ x = y := by
  unfold Sol push
  dsimp
  rw [← mulVec_mulVec, fromBlocks_mulVec, one_mulVec, zero_mulVec, zero_mulVec,
    add_zero, zero_add]
  constructor
  · intro e
    refine ⟨(p.rs *ᵥ v) ∘ Sum.inr, ?_, funext fun i => congrFun e (.inr i)⟩
    ext (i|i)
    · exact congrFun e (.inl i)
    · rfl
  · rintro ⟨x,e,rfl⟩
    rw [e]
    rfl

@[implicit_reducible]
def reindex (p : Tablet X) (e : X ≃ Y) : Tablet Y where
  clay := p.clay
  K := p.K
  rs := p.rs.submatrix ((Equiv.refl _).sumCongr e.symm) id
  surj := p.surj.rows (Equiv.injective _)

lemma Over.reindex {p : Tablet X} (f : p.Over k) (e : X ≃ Y) :
    (p.reindex e).Over k :=
  ⟨f.1, f.2.submatrix _ _⟩

lemma reindex_pack (p : Tablet X) (e : X ≃ Y) (s) :
    (p.reindex e).pack s = (p.pack s).reindex e := rfl

lemma sol_reindex (p : Tablet X) (e : X ≃ Y) (v y) :
    (p.reindex e).Sol v y ↔ p.Sol v (y ∘ e) := by
  obtain ⟨w,rfl⟩ := p.clay.stack.surj v
  exact ((p.reindex e).pack_sol p.clay.std w y).symm.trans
    ((p.pp.sol_reindex e w y).trans (p.pack_sol _ _ _))

variable [Fintype Z]

@[implicit_reducible]
def fiber (p : Tablet (Z ⊕ Y)) : Tablet Y where
  clay := p.clay
  K := p.K ⊕ Z
  rs := p.rs.submatrix (Equiv.sumAssoc ..) id
  surj := p.surj.rows (Equiv.injective _)

lemma Over.fiber {p : Tablet (Z ⊕ Y)} (f : p.Over k) : p.fiber.Over k :=
  ⟨f.1, f.2.submatrix _ _⟩

lemma fiber_pack (p : Tablet (Z ⊕ Y)) (s) :
    p.fiber.pack s = (p.pack s).fiber := rfl

lemma sol_fiber (p : Tablet (Z ⊕ Y)) (v y) :
    p.fiber.Sol v y ↔ p.Sol v (PP.pad Z y) := by
  obtain ⟨w,rfl⟩ := p.clay.stack.surj v
  exact (p.fiber.pack_sol p.clay.std w y).symm.trans
    ((p.pp.sol_fiber w y).trans (p.pack_sol _ _ _))

variable [Fintype X]

/-- Linear subquotient by independent rows, equations first. -/
abbrev slice (p : Tablet X) (M : Matrix (Z ⊕ Y) X ℂ) (h : Surj M) : Tablet Y :=
  (p.push M h).fiber

lemma sol_slice (p : Tablet X) (M : Matrix (Z ⊕ Y) X ℂ) (h : Surj M) (v y) :
    (p.slice M h).Sol v y ↔ ∃ x, p.Sol v x ∧ M *ᵥ x = PP.pad Z y := by
  exact (sol_fiber ..).trans (sol_push ..)

end

/-! ### Sums -/

section

variable [Fintype I] {V : I → Type} (p : ∀ i, Tablet (V i))

abbrev bricks (i : I) := (p i).clay

@[implicit_reducible]
def sigma : Tablet (Sigma V) where
  clay := Clay.sigma (bricks p)
  K := Σ i, (p i).K
  rs := (Clay.diag (bricks p) (fun i => (p i).rs)).submatrix
    (Equiv.sigmaSumDistrib _ _).symm id
  surj := (Clay.diag_surj _ _ (fun i => (p i).surj)).rows (Equiv.injective _)

lemma Over.sigma (f : ∀ i, (p i).Over k) : (sigma p).Over k :=
  ⟨Clay.Over.sigma (fun i => (f i).1),
    (Clay.diag_over _ _ (fun i => (f i).2)).submatrix _ _⟩

variable (s : ∀ i, (p i).clay.Ink)

abbrev nestBook [Nonempty I] : (sigma p).clay.Ink :=
  Clay.nest (bricks p) s (Stamp.book _)

lemma sigma_pack [Nonempty I] :
    (sigma p).pack (nestBook p s) = PP.sigma (fun i => (p i).pack (s i)) :=
  congrArg (fun g => PP.mk _ (Gen.rows g _
    (Equiv.sigmaSumDistrib (fun i => (p i).K) V).symm.injective))
    (Clay.sigma_panel_book (bricks p) _ s (fun i => (p i).surj))

abbrev slot (i : I) : (p i).clay.Var → (sigma p).clay.Var := Clay.slot (bricks p) i

lemma sol_sigma (v x) :
    (sigma p).Sol v x ↔ ∀ i, (p i).Sol (v ∘ slot p i) (x ∘ Sigma.mk i) := by
  have e := Clay.diag_mulVec (bricks p) (fun i => (p i).rs) v
  constructor
  · intro h i
    ext (k|a)
    · exact (e i (.inl k)).symm.trans (congrFun h (.inl ⟨i,k⟩))
    · exact (e i (.inr a)).symm.trans (congrFun h (.inr ⟨i,a⟩))
  · intro h
    ext (⟨i,k⟩|⟨i,a⟩)
    · exact (e i (.inl k)).trans (congrFun (h i) (.inl k))
    · exact (e i (.inr a)).trans (congrFun (h i) (.inr a))

end

section

variable (p : Tablet X) (q : Tablet Y)

@[implicit_reducible]
def sides (b : Bool) : Tablet (bif b then Y else X) :=
  Bool.rec (motive := fun b => Tablet (bif b then Y else X)) p q b

@[implicit_reducible]
def sum : Tablet (X ⊕ Y) :=
  (sigma (sides p q)).reindex (Equiv.sumEquivSigmaBool X Y).symm

lemma Over.sum {p : Tablet X} {q : Tablet Y} (f : p.Over k) (g : q.Over k) :
    (p.sum q).Over k :=
  (Over.sigma (sides p q) (by rintro (_|_); exact f; exact g)).reindex _

abbrev left : p.clay.Var → (p.sum q).clay.Var := slot (sides p q) false

abbrev right : q.clay.Var → (p.sum q).clay.Var := slot (sides p q) true

lemma sol_sum (v x) :
    (p.sum q).Sol v x ↔
      p.Sol (v ∘ left p q) (x ∘ Sum.inl) ∧ q.Sol (v ∘ right p q) (x ∘ Sum.inr) := by
  unfold sum
  rw [sol_reindex, sol_sigma, Bool.forall_bool]
  rfl

variable (s : p.clay.Ink) (t : q.clay.Ink)

@[implicit_reducible]
def sidesInk : ∀ b, (sides p q b).clay.Ink :=
  Bool.rec s t

abbrev sumInk : (p.sum q).clay.Ink := nestBook (sides p q) (sidesInk p q s t)

lemma sum_pack :
    (p.sum q).pack (p.sumInk q s t) = (p.pack s).sum (q.pack t) := by
  have e : (fun b => (sides p q b).pack (sidesInk p q s t b)) =
      PP.sides (p.pack s) (q.pack t) := by funext b; cases b <;> rfl
  unfold sumInk sum
  rw [reindex_pack, sigma_pack, e]
  rfl

end

section

variable [Fintype X] [Fintype Y] [DecidableEq Y]
    (p : Tablet X) (q : Tablet Y) (M : Matrix Y X ℂ)

/-- Sum / adjoin. -/
@[implicit_reducible]
def merge : Tablet Y := (p.sum q).push _ (Surj.codiag M)

lemma sol_merge (v y) :
    (p.merge q M).Sol v y ↔ ∃ a b, p.Sol (v ∘ left p q) a ∧
      q.Sol (v ∘ right p q) b ∧ M *ᵥ a + b = y := by
  unfold merge
  simp only [sol_push, sol_sum, fromCols_mulVec, one_mulVec]
  constructor
  · rintro ⟨_,⟨h,g⟩,e⟩
    exact ⟨_,_,h,g,e⟩
  · rintro ⟨a,b,h,g,e⟩
    exact ⟨Sum.elim a b, ⟨h,g⟩, e⟩

lemma merge_pack (s t) :
    (p.merge q M).pack (p.sumInk q s t) = (p.pack s).merge (q.pack t) M := by
  unfold merge
  rw [push_pack, sum_pack]; rfl

end

/-! ### Products (zipped equations)

For ordered sequential products using *all* equations of the first
presentation across *all* variables of the second, use subquotients
of the full product of variable data instead.
-/

section

variable [Fintype X] [Fintype Y] (p : Tablet X) (q : Tablet Y)

@[implicit_reducible]
def prod : Tablet (X × Y) where
  clay := p.clay.prod q.clay
  K := p.K × (q.K ⊕ Y) ⊕ X × q.K
  rs := (p.clay.rect q.clay p.rs q.rs).submatrix (PP.zip ..) id
  surj := (Clay.rect_surj _ _ _ _ p.surj q.surj).rows (Equiv.injective _)

lemma Over.prod {p : Tablet X} {q : Tablet Y} (f : p.Over k) (g : q.Over k) :
    (p.prod q).Over k :=
  ⟨f.1.prod g.1, (Clay.rect_over _ _ _ _ f.2 g.2).submatrix _ _⟩

lemma prod_pack (s t) :
    (p.prod q).pack (p.clay.pair q.clay s t) = (p.pack s).prod (q.pack t) :=
  congrArg (fun g => PP.mk _ (Gen.rows g _ (PP.zip p.K X q.K Y).injective))
    (Clay.prod_panel _ _ _ _ _ _ p.surj q.surj)

end

/-! ### Generators -/

section

variable (c : Clay) (A : Matrix X c.Var ℂ) (ha : Surj A)

@[implicit_reducible]
def fresh (ha : Surj A) : Tablet X where
  clay := c
  K := Empty
  rs := A.submatrix (Equiv.emptySum ..) id
  surj := ha.rows (Equiv.injective _)

lemma fresh_over (f : c.Over k) (m : InMat k A) : (fresh c A ha).Over k :=
  ⟨f, m.submatrix _ _⟩

lemma sol_fresh (v x) : (fresh c A ha).Sol v x ↔ A *ᵥ v = x := by
  rw [sol_iff]
  exact and_iff_right (funext (fun i => Empty.elim i))

lemma fresh_pack (s) : (fresh c A ha).pack s = (c.panel s A ha).pp := rfl

/-- All variables as output. -/
@[implicit_reducible]
def frame : Tablet c.Var := fresh c 1 Surj.one

lemma frame_over (f : c.Over k) : (frame c).Over k :=
  fresh_over _ _ _ f .one

lemma sol_frame (v x) : (frame c).Sol v x ↔ v = x :=
  (sol_fresh ..).trans (by rw [one_mulVec])

lemma frame_pack (s) : (frame c).pack s = (s.stack c.g).pp :=
  (fresh_pack ..).trans (congrArg Gen.pp (c.panel_one s))

lemma sol_frame_slice (p : Tablet X) (v x) :
    ((frame p.clay).slice p.rs p.surj).Sol v x ↔ p.Sol v x := by
  rw [sol_slice]
  simp only [sol_frame, exists_eq_left']
  rfl

variable [Fintype X] (g : Gen X)

/-- Single variable as output. -/
@[implicit_reducible]
def single : Tablet X := fresh (Clay.once g) (Clay.eye g) (Clay.eye_surj g)

lemma single_over (m : InMat k g.mat) : (single g).Over k :=
  fresh_over _ _ _ (fun _ => m) (Clay.eye_over _)

lemma sol_single (v x) :
    (single g).Sol v x ↔ v ∘ (Clay.onceE g).symm = x :=
  (sol_fresh ..).trans (by rw [Clay.eye_mulVec])

lemma single_pack : (single g).pack (Clay.solo g) = g.pp :=
  (fresh_pack ..).trans (congrArg Gen.pp (Clay.eye_panel _))

end

end Tablet
end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays
