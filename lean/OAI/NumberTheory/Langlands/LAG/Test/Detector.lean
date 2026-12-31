module

public import OAI.NumberTheory.Langlands.LAG.Group
public import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Coefficient tests detect closed sets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LAG

open Matrix Set
open scoped Kronecker

/-- Star-compatible action of GL on the standard coordinate space. -/
structure Test (n : Type) [Fintype n] [DecidableEq n] where
  I : Type
  [fin : Fintype I]
  [de : DecidableEq I]
  r : (Matrix n n ℂ)ˣ →* Matrix I I ℂ
  star_eq (x) : r (star x) = star (r x)

namespace Test
attribute [instance] fin de

variable {n : Type} [Fintype n] [DecidableEq n]
local notation "G" => (Matrix n n ℂ)ˣ

variable (X Y : Test n)

/-- Functions expressible as a single matrix coefficient. -/
def Has (p : G → ℂ) : Prop :=
  ∃ u v : X.I → ℂ, ∀ g, p g = u ⬝ᵥ (X.r g *ᵥ v)

lemma zero : X.Has 0 :=
  ⟨0,0, fun g => by simp⟩

lemma entry (i j) : X.Has (fun g => X.r g i j) :=
  ⟨Pi.single i 1, Pi.single j 1, fun g => by simp⟩

private def trivial (n : Type) [Fintype n] [DecidableEq n] : Test n where
  I := Unit
  r := 1
  star_eq := by simp

private lemma const (c : ℂ) : (trivial n).Has (fun _ => c) := by
  refine ⟨fun _ => c, fun _ => 1, fun g => ?_⟩
  change c = (fun _ => c) ⬝ᵥ ((1 : Matrix Unit Unit ℂ) *ᵥ (fun _ => 1))
  simp [dotProduct]

private def standard (n : Type) [Fintype n] [DecidableEq n] : Test n where
  I := n
  r := Units.coeHom _
  star_eq _ := rfl

private def dual (n : Type) [Fintype n] [DecidableEq n] : Test n where
  I := n
  r :=
    { toFun := fun x => (x⁻¹).valᵀ
      map_one' := by simp
      map_mul' := by intros; simp }
  star_eq x := by
    change ((star x)⁻¹).valᵀ = star (x⁻¹).valᵀ
    rw [← star_inv]
    rfl

private def plus : Test n where
  I := X.I ⊕ Y.I
  r :=
    { toFun := fun g => fromBlocks (X.r g) 0 0 (Y.r g)
      map_one' := by simp [fromBlocks_one]
      map_mul' := by intros; simp [fromBlocks_multiply] }
  star_eq g := by
    simp [star_eq, star_eq_conjTranspose, fromBlocks_conjTranspose]

private def times : Test n where
  I := X.I × Y.I
  r :=
    { toFun := fun g => (X.r g) ⊗ₖ (Y.r g)
      map_one' := by simp
      map_mul' := by intros; simp [mul_kronecker_mul] }
  star_eq g := by
    simp [star_eq, star_eq_conjTranspose, conjTranspose_kronecker]

variable {X Y}

set_option backward.isDefEq.respectTransparency.types false in
private lemma Has.add {p q} (hx : X.Has p) (hy : Y.Has q) : (plus X Y).Has (p + q) := by
  obtain ⟨a,b,hx⟩ := hx
  obtain ⟨c,d,hy⟩ := hy
  refine ⟨Sum.elim a c, Sum.elim b d, fun g => ?_⟩
  change p g + q g = Sum.elim a c ⬝ᵥ (fromBlocks (X.r g) 0 0 (Y.r g) *ᵥ Sum.elim b d)
  simp [hx, hy, dotProduct, fromBlocks_mulVec, Fintype.sum_sum_type, Function.comp_def]

private lemma kron_dot {i j : Type} [Fintype i] [Fintype j]
    (a b : i → ℂ) (c d : j → ℂ) :
    (fun k : i × j => a k.1 * c k.2) ⬝ᵥ (fun k => b k.1 * d k.2) =
    (a ⬝ᵥ b) * (c ⬝ᵥ d) := by
  rw [dotProduct, dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _
  exact mul_mul_mul_comm _ _ _ _

private lemma Has.mul {p q} (hx : X.Has p) (hy : Y.Has q) : (times X Y).Has (p * q) := by
  obtain ⟨a,b,hx⟩ := hx
  obtain ⟨c,d,hy⟩ := hy
  let A (k : X.I × Y.I) := a k.1 * c k.2
  let B (k : X.I × Y.I) := b k.1 * d k.2
  refine ⟨A,B, fun g => ?_⟩
  rw [Pi.mul_apply, hx, hy, ← kron_dot]
  symm
  apply congrArg (A ⬝ᵥ ·)
  funext k
  exact kron_dot _ _ _ _

private def Src (n : Type) [Fintype n] [DecidableEq n] := (Matrix n n ℂ)ˣ

private instance : Coord ℂ (Src n) :=
  ⟨({ carrier := {p | ∃ X : Test n, X.Has p}
      algebraMap_mem' := fun c => ⟨_, const c⟩
      add_mem' := by rintro p q ⟨X,h⟩ ⟨Y,k⟩; exact ⟨_, h.add k⟩
      mul_mem' := by rintro p q ⟨X,h⟩ ⟨Y,k⟩; exact ⟨_, h.mul k⟩
    } : Subalgebra ℂ (G → ℂ)), by
    intro x y h
    change (@Eq G) x y
    apply Units.ext; ext i j : 2
    exact h _ ⟨_, (standard n).entry i j⟩⟩

theorem of_regular {p : G → ℂ} (h : Regular ℂ p) : ∃ X : Test n, X.Has p := by
  have he : Regular ℂ (Y := G) (fun x : Src n => x) := by
    erw [regular_units_iff, regular_matrix_iff, regular_matrix_iff]
    exact ⟨fun i j => regular_iff_mem.mpr ⟨_, (standard n).entry i j⟩,
      fun i j => regular_iff_mem.mpr ⟨_, (dual n).entry j i⟩⟩
  exact regular_iff_mem.mp (h.comp he)

/-- The point obeys all vanishing conditions on the set at this test. -/
def Fits (X : Test n) (s : Set G) (x : G) : Prop :=
  ∀ p, X.Has p → (∀ y ∈ s, p y = 0) → p x = 0

/-- One test suffices to detect a closed set. -/
theorem detector {s : Set G} (hs : ZClosed ℂ s) :
    ∃ X : Test n, ∀ x, X.Fits s x → x ∈ s := by
  let P (t : Set G) := ∃ X : Test n, ∀ x ∈ t, X.Fits s x → x ∈ s
  suffices P univ by
    obtain ⟨X,h⟩ := this
    exact ⟨X, fun x => h x (mem_univ _)⟩
  refine zClosed_induction (P := P) ?_ (k := ℂ) zClosed_univ
  intro t ht ih
  by_cases h : t ⊆ s
  · exact ⟨standard n, fun x hx _ => h hx⟩
  obtain ⟨x, hx, hn⟩ := not_subset.mp h
  obtain ⟨p, hp, van, ne⟩ := hs.exists_regular hn
  obtain ⟨X, hX⟩ := of_regular hp

  obtain ⟨Y,hY⟩ := ih (t ∩ {y | p y = 0})
    (ht.inter (zClosed_eq hp regular_const)) ⟨inter_subset_left, fun h => ne (h hx).2⟩
  refine ⟨plus X Y, fun y hy fy =>
    hY y ⟨hy, fy p (by simpa using hX.add Y.zero) van⟩ ?_⟩
  intro q hq
  exact fy q (by simpa using X.zero.add hq)


variable {A : Type} [Group A]

/-- Star-stability of all invariant subspaces for the test action. -/
def Stable (X : Test n) (f : A → G) : Prop :=
  ∀ S : Submodule ℂ (X.I → ℂ),
    (∀ a : A, ∀ w ∈ S, (X.r (f a)) *ᵥ w ∈ S) →
    ∀ a : A, ∀ w ∈ S, (star (X.r (f a))) *ᵥ w ∈ S

lemma Stable.fits {f : A →* G} {p : G}
    (h : X.Stable (fun a => p * f a * p⁻¹)) (a : A) :
    X.Fits (range f) (p⁻¹ * star (p * f a * p⁻¹) * p) := by
  rintro q ⟨u,v,e⟩ vanish
  let t (b : A) := X.r (p * f b) *ᵥ v
  let S := Submodule.span ℂ (range t)
  have tmem (b) : t b ∈ S := Submodule.subset_span (mem_range_self _)
  have emul (x y) (w : X.I → ℂ) :
      X.r x *ᵥ (X.r y *ᵥ w) = X.r (x * y) *ᵥ w := by rw [mulVec_mulVec, map_mul]
  have act (g) : ∀ w ∈ S, X.r (p * f g * p⁻¹) *ᵥ w ∈ S := by
    intro w hw
    induction hw using Submodule.span_induction with

    | mem y hy =>
      obtain ⟨b,rfl⟩ := hy
      simp only [t, emul, mul_assoc, inv_mul_cancel_left, ← map_mul f]
      exact tmem (g*b)
    | zero => simp
    | add => rw [mulVec_add]; exact S.add_mem ‹_› ‹_›
    | smul => rw [mulVec_smul]; exact S.smul_mem _ ‹_›
  have obs : ∀ w ∈ S, u ⬝ᵥ (X.r p⁻¹ *ᵥ w) = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b,rfl⟩ := hy
      simp only [t, emul, inv_mul_cancel_left, ← e]
      exact vanish _ (mem_range_self _)
    | zero => simp
    | add _ _ _ _ h k => rw [mulVec_add, dotProduct_add, h, k, add_zero]
    | smul _ _ _ h => rw [mulVec_smul, dotProduct_smul, h, smul_zero]
  have start : X.r p *ᵥ v ∈ S := by simpa [t] using tmem 1
  rw [e, mul_assoc, ← emul, ← emul, X.star_eq]
  exact obs _ (h S act a _ start)

end Test
end OAI.NumberTheory.Langlands.LAG
