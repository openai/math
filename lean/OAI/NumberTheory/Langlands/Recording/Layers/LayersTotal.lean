module

public import OAI.NumberTheory.Langlands.Recording.Layers.LayersBasic
public import OAI.NumberTheory.Langlands.AbelLength
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import Mathlib.Data.Finset.Max
public import OAI.NumberTheory.Langlands.SbFactor

/-!
# Totals for valid gradings

Under `Layers.Valid`, every cut really is the associated subquotient of
the input cut for the increasing span filtration. Thus total values are
preserved for *any* additive invariant.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Layers

open scoped Ac
open Set

variable {C : Ac} [Abel C] {X : C} {L : Type} [Finite L] [LinearOrder L]

variable (P : Layers X L)

lemma span_Iic (l : L) :
    P.span (Iic l) = (P.inc l).range ⊔ P.span (Iio l) := by
  rw [← span_insert, show insert l (Iio l) = Iic l by ext; simp [le_iff_eq_or_lt]]

namespace Valid

variable {P} (h : P.Valid)

include h in
lemma ker_inc_proj (l) :
    (P.inc l ≫ₐ (P.span (Iio l)).proj).ker = (P.read l).ker := by
  rw [Mor.ker_seq, Sb.ker_proj, h.kernel]

/-- Embed the layer in X modulo earlier layers. -/
def residue (l : L) : Mor (P.obj l) (P.span (Iio l)).quot :=
  (h.epic l).desc _ (h.ker_inc_proj l).ge

lemma read_residue (l) :
    P.read l ≫ₐ h.residue l = P.inc l ≫ₐ (P.span (Iio l)).proj :=
  Mor.Epic.seq_desc ..

lemma residue_monic (l : L) : (h.residue l).Monic := by
  rw [Mor.monic_iff_ker, ← (h.epic l).pull_injective.eq_iff,
    ← Mor.ker_seq, h.read_residue, h.ker_inc_proj]
  simp

lemma residue_cut (l : L) (S : Sb X) :
    P.cut l S = (h.residue l).pull ((P.span (Iio l)).proj.push S) := by
  rw [← (h.epic l).push_pull ((h.residue l).pull _),
    ← Mor.seq_pull, h.read_residue, Mor.seq_pull, Mor.pull_push, Sb.ker_proj]
  rfl

lemma residue_span (l : L) :
    (P.span (Iio l)).proj.pull (h.residue l).range = P.span (Iic l) := by
  rw [← (h.epic l).range_seq, h.read_residue, Mor.range_seq, Mor.pull_push, Sb.ker_proj,
    span_Iic]

lemma push_cut (l : L) (S : Sb X) :
    (h.residue l).push (P.cut l S) =
      (P.span (Iio l)).proj.push (S ⊓ P.span (Iic l)) := by
  rw [h.residue_cut, Mor.push_pull, ← h.residue_span, Mor.push_inf_pull]

include h

lemma short_cut (l : L) (S : Sb X) :
    ∃ p : Mor (S ⊓ P.span (Iic l)).obj (P.cut l S).obj,
      ShortExactA
        (Sb.ofLE (inf_le_inf (le_refl S) (P.span_mono (Iio_subset_Iic_self (a := l))))) p := by
  let i := (P.cut l S).incl ≫ₐ h.residue l
  have hi : i.Monic := Sb.incl_monic _ |>.seq (h.residue_monic _)
  let f := (S ⊓ P.span (Iic l)).incl ≫ₐ (P.span (Iio l)).proj
  have hf : f.range = i.range := by simp [f, i, Mor.range_seq, h.push_cut]
  obtain ⟨p, hp⟩ := hi.exists_lift f hf.le
  refine ⟨p, ⟨Sb.ofLE_monic _, ExactA.iff_range.mpr ?_, ?_⟩⟩
  · rw [← hi.ker_seq, hp]
    apply (S ⊓ P.span (Iic l)).incl_monic.push_injective
    rw [← Mor.range_seq, Sb.ofLE_incl, Sb.range_incl]
    simp [f, Mor.ker_seq, Mor.push_pull]
    rw [inf_left_comm (P.span _), inf_eq_left.mpr (P.span_mono Iio_subset_Iic_self)]
  · rw [Mor.epic_iff_range, ← hi.push_injective.eq_iff, ← Mor.range_seq, hp, hf, Mor.push_top]

end Valid

end OAI.NumberTheory.Langlands.Recording.Layers

namespace OAI.NumberTheory.Langlands.Recording.Layers.Valid

open scoped Ac
open Set

variable {G : Type*} [AddCommMonoid G]
variable {L : Type} [Fintype L] [LinearOrder L]

lemma telescope (f : Set L → G) (d : L → G) (h0 : f ∅ = 0)
    (h : ∀ l, f (Iic l) = f (Iio l) + d l) : ∑ l, d l = f univ := by
  suffices ∀ s : Finset L, IsLowerSet (s : Set L) → ∑ l ∈ s, d l = f s by
    simpa using this Finset.univ (by simp; exact fun _ _ _ _ => trivial)
  intro s
  induction s using Finset.induction_on_max with
  | empty => simpa using fun _ => h0.symm
  | insert a s ha ih =>
    intro h'
    rw [Finset.coe_insert] at h' ⊢
    have eq : (s : Set L) = Iio a := by
      ext x
      constructor
      · exact ha x
      · intro he
        exact (mem_insert_iff.mp (h' (le_of_lt he) (mem_insert ..))).resolve_left (ne_of_lt he)
    rw [Finset.sum_insert (fun he => lt_irrefl _ (ha a he)), ih, eq, add_comm,
      show insert a (Iio a) = Iic a by ext; simp [le_iff_eq_or_lt], h]
    rw [eq]
    exact fun _ _ => lt_of_le_of_lt

variable {C : Ac} [Abel C] {X : C} {P : Layers X L}

lemma sum_cut (h : P.Valid) (S : Sb X)
    (d : C → G) (hz : d (⊥ : Sb X).obj = 0)
    (hd : ∀ {U V W} {i : Mor U V} {p : Mor V W}, ShortExactA i p → d V = d U + d W) :
    ∑ l, d (P.cut l S).obj = d S.obj := by
  rw [telescope (fun s => d (S ⊓ P.span s).obj)]
  · simp [h.top]
  · simp [hz]
  · intro l
    obtain ⟨p, hp⟩ := h.short_cut l S
    exact hd hp

lemma sum_sb_cut [PartialOrder G] (h : P.Valid) (S : Sb X) (d : Length C G) :
    ∑ l, d.sb (P.cut l S) = d.sb S :=
  h.sum_cut S d (d.sb_bot X) fun he => d.add he

lemma sum_len_obj [PartialOrder G] (h : P.Valid) (d : Length C G) :
    ∑ l, d (P.obj l) = d X := by
  simpa [h.cut_top] using h.sum_sb_cut ⊤ d

end OAI.NumberTheory.Langlands.Recording.Layers.Valid
