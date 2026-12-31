module

public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel

/-!
# Small-range functions

Simple cardinality bounds for keeping track of finite sets of errors (e.g. failure
of additivity). We take bounds in ℕ but do not silently identify infinite with empty.
-/

@[expose] public section

namespace OAI.SetTheory.Langlands

variable {A B C X I : Type*}

/-- Function `f` takes at most `n` values. -/
def Few (n : ℕ) (f : X → A) : Prop := (Set.range f).encard ≤ n

variable {m n : ℕ}

namespace Few

variable {f : X → A} {g : X → B}

lemma iff_finite_ncard : Few n f ↔ (Set.range f).Finite ∧ (Set.range f).ncard ≤ n :=
  Set.encard_le_coe_iff_finite_ncard_le

lemma finite (h : Few n f) : (Set.range f).Finite := (iff_finite_ncard.mp h).1

lemma ncard_le (h : Few n f) : (Set.range f).ncard ≤ n := (iff_finite_ncard.mp h).2

lemma iff_ncard [Finite X] : Few n f ↔ (Set.range f).ncard ≤ n :=
  iff_finite_ncard.trans (and_iff_right (Set.image_univ ▸ (Set.finite_univ.image f)))

lemma weaken (h : Few n f) (hle : n ≤ m) : Few m f :=
  le_trans h (Nat.cast_le.mpr hle)

lemma of_subset {S : Set A} (h : ∀ x, f x ∈ S) (hS : S.encard ≤ n) : Few n f :=
  (Set.encard_le_encard (Set.range_subset_iff.mpr h)).trans hS

lemma congr (h : Few n f) {k : X → A} (he : ∀ x, f x = k x) : Few n k :=
  (funext he) ▸ h

lemma const (a : A) : Few 1 (fun _ : X => a) :=
  of_subset (S := {a}) (fun _ => rfl) (by simp)

lemma comp (h : Few n f) (p : I → X) : Few n (fun i => f (p i)) :=
  of_subset (fun _ => Set.mem_range_self _) h

lemma map (h : Few n f) (p : A → B) : Few n (fun x => p (f x)) :=
  of_subset (S := p '' Set.range f) (fun x => ⟨_, Set.mem_range_self x, rfl⟩)
    ((Set.encard_image_le p _).trans h)

lemma of_ker (h : Few n f) (hh : ∀ x y, f x = f y → g x = g y) : Few n g := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact of_subset (S := ∅) (fun x => isEmptyElim x) (by simp)
  · exact (h.map (fun y => g (Function.invFun f y))).congr (fun x =>
      hh _ _ (Function.invFun_eq (Set.mem_range_self x)))

lemma pair (hf : Few m f) (hg : Few n g) :
    Few (m * n) (fun x => (f x, g x)) := by
  apply of_subset (S := Set.range f ×ˢ Set.range g)
  · exact fun x => ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩
  rw [Set.encard_prod, Nat.cast_mul]
  exact mul_le_mul' hf hg

lemma map₂ (hf : Few m f) (hg : Few n g) (p : A → B → C) :
    Few (m * n) (fun x => p (f x) (g x)) :=
  (hf.pair hg).map (fun z => p z.1 z.2)

lemma pi [Fintype I] {T : I → Type*} {N : I → ℕ} {f : X → ∀ i, T i}
    (h : ∀ i, Few (N i) (fun x => f x i)) : Few (∏ i, N i) f := by
  apply of_subset (S := Set.univ.pi fun i => Set.range (fun x => f x i))
  · exact fun x i _ => ⟨x, rfl⟩
  rw [Set.encard_pi_eq_prod_encard,
    show ((∏ i, N i : ℕ) : ℕ∞) = ∏ i, (N i : ℕ∞) from map_prod (Nat.castRingHom ℕ∞) _ _]
  exact Finset.prod_le_prod fun i _ => h i

lemma neg [Neg A] (hf : Few n f) : Few n (fun x => -f x) :=
  hf.map _

lemma add [Add A] {g : X → A} (hf : Few m f) (hg : Few n g) :
    Few (m * n) (fun x => f x + g x) :=
  hf.map₂ hg _

lemma sub [Sub A] {g : X → A} (hf : Few m f) (hg : Few n g) :
    Few (m * n) (fun x => f x - g x) :=
  hf.map₂ hg _

end Few

variable [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- The additivity error takes at most `n` values. -/
def FewAdd (n : ℕ) (f : A → B) : Prop :=
  Few n (fun p : A × A => f (p.1 + p.2) - f p.1 - f p.2)

namespace FewAdd

variable {f : A → B}

lemma weaken (h : FewAdd n f) (hle : n ≤ m) : FewAdd m f :=
  Few.weaken h hle

lemma errors (h : FewAdd n f) (x y : X → A) :
    Few n (fun t => f (x t + y t) - f (x t) - f (y t)) :=
  Few.comp h (fun t => (x t, y t))

lemma one (h : ∀ x y, f (x + y) = f x + f y) : FewAdd 1 f :=
  (Few.const 0).congr fun x => by rw [h]; abel

lemma neg (h : FewAdd n f) : FewAdd n (fun x => -f x) :=
  (Few.neg h).congr (fun _ => by dsimp only; abel)

lemma add {g : A → B} (hf : FewAdd m f) (hg : FewAdd n g) :
    FewAdd (m * n) (fun x => f x + g x) :=
  (Few.add hf hg).congr (fun _ => by dsimp only; abel)

lemma sub {g : A → B} (hf : FewAdd m f) (hg : FewAdd n g) :
    FewAdd (m * n) (fun x => f x - g x) :=
  (Few.sub hf hg).congr (fun _ => by dsimp only; abel)

lemma sub_errors (h : FewAdd n f) (x y : X → A) :
    Few n (fun t => f (x t - y t) - f (x t) + f (y t)) :=
  (h.errors (fun t => x t - y t) y).neg.congr fun _ => by
    rw [sub_add_cancel]; abel

lemma precomp (h : FewAdd n f) {F : Type*} [FunLike F C A] [AddMonoidHomClass F C A]
    (g : F) : FewAdd n (fun x => f (g x)) :=
  (h.errors (X := C × C) (fun t => g t.1) (fun t => g t.2)).congr fun _ => by
    rw [← map_add]

lemma postcomp (h : FewAdd n f) {F : Type*} [FunLike F B C] [AddMonoidHomClass F B C]
    (g : F) : FewAdd n (fun x => g (f x)) :=
  (Few.map h g).congr fun _ => by rw [map_sub, map_sub]

lemma of_postcomp {F : Type*} [FunLike F B C] [AddMonoidHomClass F B C]
    (g : F) (hinj : Function.Injective g) (h : FewAdd n (fun x => g (f x))) :
    FewAdd n f :=
  Few.of_ker h fun _ _ e => hinj (by simpa using e)

lemma differences (h : FewAdd m f) {x y : X → A}
    (hxy : Few n (fun t => x t - y t)) :
    Few (n * m) (fun t => f (x t) - f (y t)) :=
  ((hxy.map f).sub (h.sub_errors x y)).congr fun _ => by abel

lemma comp {g : B → C} (hg : FewAdd m g) (hf : FewAdd n f) :
    FewAdd (n * m * m) (fun x => g (f x)) := by
  have h : Few n (fun p : A × A => f (p.1 + p.2) - (f p.1 + f p.2)) :=
    Few.congr hf fun _ => by abel
  have h₁ := hg.differences h
  have h₂ := hg.errors (X := A × A) (fun p => f p.1) (fun p => f p.2)
  exact (h₁.add h₂).congr fun _ => by dsimp only; abel

lemma pair {g : A → C} (hf : FewAdd m f) (hg : FewAdd n g) :
    FewAdd (m * n) (fun x => (f x, g x)) :=
  Few.pair hf hg

lemma pi [Fintype I] {T : I → Type*} [∀ i, AddCommGroup (T i)]
    {N : I → ℕ} {f : A → ∀ i, T i}
    (h : ∀ i, FewAdd (N i) (fun x => f x i)) : FewAdd (∏ i, N i) f :=
  Few.pi h

end FewAdd
end OAI.SetTheory.Langlands
