module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.Data.Finset.Card

/-! # Simultaneous pullbacks

The operation: start with X; for each i give a map X→Yᵢ and an object
Zᵢ→Yᵢ. Pull all back to X, then take product over X.
We package by its universal property. It exists for finite
index in any category with pullbacks, and the base map has
any good property stable under base change and composition held by all Zᵢ→Yᵢ.

Used to refine a whole finite diagram compatibly along every arrow,
and to make cubical diagrams themselves.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.Refine

variable {ι : Type*} {C : Type*} [Category* C]
  {X : C} {Y Z : ι → C} {s : ∀ i, X ⟶ Y i} {f : ∀ i, Z i ⟶ Y i}

/-- A family pullback. -/
structure AllPull (s : ∀ i, X ⟶ Y i) (f : ∀ i, Z i ⟶ Y i) where
  W : C
  p : W ⟶ X
  q : ∀ i, W ⟶ Z i
  comm (i : ι) : q i ≫ f i = p ≫ s i
  up : ∀ {T : C} (a : T ⟶ X) (b : ∀ i, T ⟶ Z i), (∀ i, b i ≫ f i = a ≫ s i) →
    ∃! g, g ≫ p = a ∧ ∀ i, g ≫ q i = b i

namespace AllPull

attribute [reassoc] comm

section

variable (U : AllPull s f) {T : C} (a : T ⟶ X) (b : ∀ i, T ⟶ Z i)
  (h : ∀ i, b i ≫ f i = a ≫ s i)

include h in
def lift : T ⟶ U.W := (U.up a b h).exists.choose

@[reassoc (attr := simp)] theorem lift_p : U.lift a b h ≫ U.p = a :=
  (U.up a b h).exists.choose_spec.1

@[reassoc (attr := simp)] theorem lift_q (i : ι) : U.lift a b h ≫ U.q i = b i :=
  (U.up a b h).exists.choose_spec.2 _

theorem hom_ext {g g' : T ⟶ U.W} (hp : g ≫ U.p = g' ≫ U.p)
    (hq : ∀ i, g ≫ U.q i = g' ≫ U.q i) : g = g' := by
  exact (U.up (g' ≫ U.p) (fun i ↦ g' ≫ U.q i) (fun i ↦ by rw [Category.assoc, U.comm,
    Category.assoc])).unique ⟨hp, hq⟩ ⟨rfl, fun _ ↦ rfl⟩
end

def iso (U V : AllPull s f) : U.W ≅ V.W where
  hom := V.lift U.p U.q U.comm
  inv := U.lift V.p V.q V.comm
  hom_inv_id := U.hom_ext (by simp) (by simp)
  inv_hom_id := V.hom_ext (by simp) (by simp)

@[reassoc (attr := simp)] theorem iso_p (U V : AllPull s f) : (iso U V).hom ≫ V.p = U.p :=
  V.lift_p U.p U.q U.comm

@[reassoc (attr := simp)] theorem iso_q (U V : AllPull s f) (i : ι) :
    (iso U V).hom ≫ V.q i = U.q i :=
  V.lift_q U.p U.q U.comm i

def empty (s : ∀ i, X ⟶ Y i) (f : ∀ i, Z i ⟶ Y i) [IsEmpty ι] : AllPull s f where
  W := X
  p := 𝟙 X
  q i := isEmptyElim i
  comm i := isEmptyElim i
  up a _ _ := ⟨a, ⟨Category.comp_id a, isEmptyElim⟩,
    fun g hg ↦ (Category.comp_id g).symm.trans hg.1⟩

private theorem add {i : ι} {B : C} {π : B ⟶ X} {r : B ⟶ Z i}
    (pb : IsPullback π r (s i) (f i))
    (U : AllPull (fun j : {j // j ≠ i} ↦ π ≫ s j) (fun j ↦ f j)) :
    ∃ V : AllPull s f, ∃ e : U.W ≅ V.W, e.hom ≫ V.p = U.p ≫ π ∧
      e.hom ≫ V.q i = U.p ≫ r := by
  classical
  let b (j) : U.W ⟶ Z j := if h : j = i then h.symm ▸ U.p ≫ r else U.q ⟨j,h⟩
  have bi : b i = U.p ≫ r := by simp [b]
  have bj (j : {j // j ≠ i}) : b j = U.q j := dite_eq_right j.2

  refine ⟨⟨U.W, U.p ≫ π, b, ?_, ?_⟩, Iso.refl _, Category.id_comp _,
    (Category.id_comp _).trans bi⟩
  · intro j
    rw [Category.assoc]
    by_cases he : j = i
    · rw [he, bi, Category.assoc, pb.w]
    · simpa only [← bj] using U.comm ⟨j,he⟩
  · intro T x y h
    let a := pb.lift x (y i) (h i).symm
    obtain ⟨g, ⟨gp,gq⟩, gu⟩ := U.up a (fun j ↦ y j) (fun j ↦ by
        rw [← Category.assoc, h, pb.lift_fst])
    refine ⟨g, ⟨?_, ?_⟩, ?_⟩
    · rw [← Category.assoc, gp, pb.lift_fst]
    · intro j
      by_cases he : j = i
      · rw [he, bi, ← Category.assoc, gp, pb.lift_snd]
      · simpa only [← bj] using gq ⟨j,he⟩
    · rintro g' ⟨gp',gq'⟩
      refine gu g' ⟨pb.hom_ext ?_ ?_, fun j ↦ by rw [← bj, gq']⟩
      · rw [pb.lift_fst, Category.assoc, gp']
      · rw [pb.lift_snd, Category.assoc, ← bi, gq']

section
variable [HasPullbacks C]
variable (P : MorphismProperty C) [P.IsMultiplicative] [P.IsStableUnderBaseChange]

private theorem exists_aux (s : ∀ i, X ⟶ Y i) (f : ∀ i, Z i ⟶ Y i) [Fintype ι]
    (n : ℕ) (hn : Fintype.card ι ≤ n) (hf : ∀ i, P (f i)) :
    ∃ U : AllPull s f, P U.p := by
  classical
  induction n using Nat.strong_induction_on generalizing ι X with
  | h n ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ => exact ⟨empty s f, P.id_mem _⟩
    | inr hi =>
      let i := hi.some
      have lt : Fintype.card {j : ι // j ≠ i} < n :=
        lt_of_lt_of_le (Fintype.card_subtype_lt (not_not.mpr (rfl : i = i))) hn
      let a := pullback.fst (s i) (f i)
      obtain ⟨U, hu⟩ := ih _ lt (fun j ↦ a ≫ s j.val) (fun j ↦ f j.val) le_rfl (fun j ↦ hf _)
      obtain ⟨V,e,hp,_⟩ := add (IsPullback.of_hasPullback _ _) U
      refine ⟨V, (P.cancel_left_of_respectsIso e.hom _).mp ?_⟩
      rw [hp]
      exact P.comp_mem _ a hu (P.pullback_fst _ _ (hf _))

theorem property_p [Finite ι] (U : AllPull s f) (hf : ∀ i, P (f i)) : P U.p := by
  cases nonempty_fintype ι
  obtain ⟨V,hv⟩ := exists_aux P s f _ le_rfl hf
  rw [← P.cancel_left_of_respectsIso (iso V U).hom, iso_p]
  exact hv

theorem property_q [Finite ι] (U : AllPull s f) (i : ι)
    (hf : ∀ j, j ≠ i → P (f j)) (hs : P (s i)) : P (U.q i) := by
  cases nonempty_fintype ι
  classical
  obtain ⟨V,hv⟩ := exists_aux P
    (fun j : {j // j ≠ i} ↦ pullback.fst (s i) (f i) ≫ s j.val)
    (fun j ↦ f j.val) _ le_rfl (fun j ↦ hf _ j.prop)
  obtain ⟨W,e,_,hq⟩ := add (IsPullback.of_hasPullback _ _) V
  rw [← P.cancel_left_of_respectsIso (iso W U).hom, iso_q,
      ← P.cancel_left_of_respectsIso e.hom, hq]
  exact P.comp_mem _ _ hv (P.pullback_snd _ _ hs)

instance [Finite ι] : Nonempty (AllPull s f) := by
  cases nonempty_fintype ι
  obtain ⟨U,_⟩ := exists_aux ⊤ s f _ le_rfl (fun _ ↦ trivial)
  exact ⟨U⟩

end
end AllPull
end OAI.NumberTheory.Transcendence.Refine
