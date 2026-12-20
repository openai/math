module

public import OAI.NumberTheory.RankCircuits.Chip.Interface
public import OAI.NumberTheory.RankCircuits.Config.Basic
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import OAI.NumberTheory.RankCircuits.Cash

/-!
# Rows, literals and names
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

abbrev Line (X : Type) := ℕ → Pair X
abbrev Shape (X : Type) := ℕ → Split X

abbrev Aux (S : Scene) (L : Type) := ℕ ⊕ L ⊕ Shape S.Site
abbrev Row (S : Scene) (L : Type) := ℕ ⊕ Aux S L
abbrev rows (S : Scene) (L : Type) : Set (Row S L) := range Sum.inl

abbrev Sig (S : Scene) (L α : Type) [Field L] := Signal (Row S L) L α
abbrev Tape (S : Scene) (L α : Type) [Field L] := Extras S (Row S L) L α

lemma rows_infinite (S : Scene) (L : Type) : (rows S L).Infinite :=
  infinite_range_of_injective Sum.inl_injective

variable {α β : Type}
open Cardinal

section
variable [Finite α]

def key : Sig S L α × Shape S.Site ↪ Aux S L :=
  Classical.choice (show #(Sig S L α × Shape S.Site) ≤ #(Aux S L) by
    have h := aleph0_le_mk (Aux S L)
    have hl : #L ≤ #(Aux S L) :=
      ⟨⟨Sum.inr ∘ Sum.inl, Sum.inr_injective.comp Sum.inl_injective⟩⟩
    have hs : #(Shape S.Site) ≤ #(Aux S L) :=
      ⟨⟨Sum.inr ∘ Sum.inr, Sum.inr_injective.comp Sum.inr_injective⟩⟩
    rw [mk_prod,lift_id,lift_id]
    refine mul_le_of_le h (MvPolynomial.cardinalMk_le_max.trans ?_) hs
    refine sup_le (sup_le ?_ ?_) h
    · rw [mk_arrow,lift_id,lift_id]
      refine (power_le_power_right hl).trans ?_
      cases nonempty_fintype α
      rw [mk_fintype α,power_natCast]
      exact power_nat_le h
    · rw [Row,mk_sum,lift_id,lift_id,mk_nat]
      exact add_le_of_le h h le_rfl)

def name (z : Sig S L α) (s : Shape S.Site) : Row S L := .inr (key (z,s))

lemma not_rows (z : Sig S L α) (s) : name z s ∉ rows S L := by simp [name,rows]

lemma name_inj {z w : Sig S L α} {s t} (h : name z s = name w t) : z = w ∧ s = t :=
  Prod.mk.inj (key.injective (Sum.inr.inj h))

end

variable {t u : Tape S L α} {z w : Sig S L α} {D : Set (Row S L)}

lemma vars_ofFun (f : α → L) : vars (ofFun f : Sig S L α) = ∅ := by
  simp [vars,ofFun]

lemma vars_var [Nonempty α] (r) : vars (variableAt r : Sig S L α) = {r} := by
  simp [vars,variableAt,MvPolynomial.vars_X]

lemma vars_sub (hz : vars z ⊆ D) (hw : vars w ⊆ D) : vars (z-w) ⊆ D :=
  fun _ h => (Finset.mem_union.mp (MvPolynomial.vars_sub_subset z h)).elim (fun h => hz h) (fun h => hw h)

lemma vars_mul (hz : vars z ⊆ D) (hw : vars w ⊆ D) : vars (z*w) ⊆ D :=
  fun _ h => (Finset.mem_union.mp (MvPolynomial.vars_mul z w h)).elim (fun h => hz h) (fun h => hw h)

lemma used_zero : used (0 : Tape S L α) = ∅ := by simp [used]
lemma used_single (e : Extra S (Row S L) L α) : used {e} = e.vars := by simp [used]
lemma used_add (t u : Tape S L α) : used (t+u) = used t ∪ used u := by
  ext; simp [used,or_and_right,exists_or]

lemma has_used [Nonempty α] {n p} (h : Has t n z p) : vars z ⊆ used t := by
  obtain ⟨e,he,h⟩ := h
  refine subset_trans (b := e.vars) ?_ (subset_biUnion_of_mem he)
  cases e with
  | tap => exact h.1 ▸ subset_rfl
  | split =>
    rcases h with ⟨rfl,-⟩ | ⟨rfl,-⟩
    · simp [vars_var,Extra.vars]
    · exact vars_sub (subset_insert ..) (by simp [vars_var,Extra.vars])

variable {K : Type} [Field K]

lemma free_used [Nonempty α] {c : Config S K α} {n p} (h : Free c t n z p) :
    vars z ⊆ used t := by
  cases h with
  | weaken h | bridge h | root _ _ h => exact has_used h
  | held => simp [vars_ofFun]
  | sub h g => exact vars_sub (has_used h) (has_used g)
  | mul h g => exact vars_mul (has_used h) (has_used g)

/-- Literal tap. -/
def Lit (z : Sig S L α) (p : Line S.Site) (t : Tape S L α) :=
  ∀ᶠ n in atTop, Has t n z (p n)

variable {p q : Line S.Site}

lemma Lit.mono (h : Lit z p t) (hu : t ≤ u) : Lit z p u :=
  Eventually.mono h fun _ ⟨e,he,h⟩ => ⟨e,Multiset.mem_of_le hu he,h⟩


lemma fits_refl {X : Type} (p : Pair X) : p.Fits p := ⟨rfl,le_rfl⟩

lemma fits_trans {X : Type} {a b c : Pair X} (h : a.Fits b) (g : b.Fits c) : a.Fits c :=
  ⟨h.1.trans g.1, h.2.trans g.2⟩

lemma has_weaken {n a b} (h : Has t n z a) (g : b.Fits a) : Has t n z b := by
  obtain ⟨e,he,h⟩ := h
  refine ⟨e,he,?_⟩
  cases e with
  | tap => exact ⟨h.1,fits_trans g h.2⟩
  | split =>
    rcases h with ⟨r,p,hp,h⟩ | ⟨r,h⟩
    · exact Or.inl ⟨r,p,hp,fits_trans g h⟩
    · exact Or.inr ⟨r,fits_trans g h⟩

lemma Lit.weaken (h : Lit z p t) (g : ∀ᶠ n in atTop, (q n).Fits (p n)) : Lit z q t :=
  Eventually.mp h (g.mono fun _ h g => has_weaken g h)

lemma lit_mem (h : Extra.tap z p ∈ t) : Lit z p t :=
  Eventually.of_forall fun _ => ⟨_,h,rfl,fits_refl _⟩

end OAI.NumberTheory.RankCircuits.Virtual
