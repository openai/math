module

public import OAI.NumberTheory.Langlands.Recording.Layers.LayersPoset
public import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.AbelSbBasic

/-! # Assembling sparse layers in a direct sum -/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Recording.Layers

open scoped Ac

variable {C : Ac} {S L R : Type}

namespace Assemble

abbrev Fiber (r : S → L → R) (z : R) := {a : S × L // r a.1 a.2 = z}

end Assemble

open Assemble

variable [Finite S] [Finite L] {X : S → C}
variable (P : ∀ s, Layers (X s) L) (r : S → L → R)

/-- Assemble into R-labeled layers according to the map r in each sector.
Adapted provided each label map is monotone injective. -/
@[expose, instance_reducible]
def assemble : Layers (bipro X) R where
  obj z := bipro (fun a : Fiber r z => (P a.1.1).obj a.1.2)
  source z := bipro (fun a : Fiber r z => (P a.1.1).source a.1.2)
  inc z := bipro.desc (fun a : Fiber r z => (P a.1.1).inc a.1.2 ≫ₐ bipro.incl X a.1.1)
  read z := bipro.map (fun a : Fiber r z => (P a.1.1).read a.1.2)

lemma incl_assemble_inc {z : R} (a : Fiber r z) :
    bipro.incl (fun b : Fiber r z => (P b.1.1).source b.1.2) a ≫ₐ (assemble P r).inc z =
      (P a.1.1).inc a.1.2 ≫ₐ bipro.incl X a.1.1 :=
  bipro.incl_desc ..

lemma assemble_inc_proj (hr : ∀ s, Function.Injective (r s)) {z : R} (a : Fiber r z) :
    (assemble P r).inc z ≫ₐ bipro.proj X a.1.1 =
      bipro.proj (fun b : Fiber r z => (P b.1.1).source b.1.2) a ≫ₐ (P a.1.1).inc a.1.2 := by
  refine bipro.ext_out fun b => ?_
  rw [← Mor.seq_assoc, incl_assemble_inc, Mor.seq_assoc,
    ← Mor.seq_assoc _ (bipro.proj _ a)]
  by_cases h : b = a
  · subst b; simp
  · have hne : b.1.1 ≠ a.1.1 := by
      rcases b with ⟨⟨s,l⟩,hb⟩
      rcases a with ⟨⟨t,k⟩,ha⟩
      intro (he : s = t)
      cases he
      cases hr _ (hb.trans ha.symm)
      contradiction
    rw [bipro.incl_proj_ne _ h, bipro.incl_proj_ne _ hne, Mor.seq_zero, Mor.zero_seq]

variable [Abel C]

lemma le_pull_assemble_inc (z : R) (T : ∀ s, Sb (X s)) :
    Sb.prodPi (fun a : Fiber r z => ((P a.1.1).inc a.1.2).pull (T a.1.1)) ≤
      ((assemble P r).inc z).pull (Sb.prodPi T) := by
  refine Sb.prodPi_le_iff.mpr fun a => ?_
  rw [← Mor.seq_pull, incl_assemble_inc, Mor.seq_pull, Sb.pull_incl_prodPi]

lemma pull_assemble_inc (hr : ∀ s, Function.Injective (r s)) (z : R) (T : ∀ s, Sb (X s)) :
    ((assemble P r).inc z).pull (Sb.prodPi T) =
    Sb.prodPi (fun a : Fiber r z => ((P a.1.1).inc a.1.2).pull (T a.1.1)) := by
  refine le_antisymm (Sb.le_prodPi_iff.mpr fun a => ?_) (le_pull_assemble_inc ..)
  rw [Mor.push_le_iff, ← Mor.seq_pull, ← assemble_inc_proj _ _ hr, Mor.seq_pull]
  apply Mor.pull_mono
  rw [← Mor.push_le_iff, Sb.push_proj_prodPi]

variable [Finite R]

lemma span_assemble (U : Set R) :
    (assemble P r).span U = Sb.prodPi (fun s => (P s).span (r s ⁻¹' U)) := by
  apply le_antisymm
  · rw [span_le]
    intro z hz
    rw [← Mor.push_top, Mor.push_le_iff]
    apply le_trans _ (le_pull_assemble_inc ..)
    rw [← Sb.prodPi_top]
    refine Sb.prodPi_le_prodPi.mpr fun a => ?_
    rw [← Mor.push_le_iff, Mor.push_top]
    exact ((P _).span_le ..).mp le_rfl _ (show r _ _ ∈ U from a.2.symm ▸ hz)
  · refine Sb.prodPi_le_iff.mpr fun s => ?_
    rw [span_le]
    intro l hl
    let a : Fiber r (r s l) := ⟨(s,l), rfl⟩
    rw [← Mor.push_le_iff, ← Mor.range_seq]
    change ((P a.1.1).inc a.1.2 ≫ₐ bipro.incl X a.1.1).range ≤ _

    rw [← incl_assemble_inc]
    exact (Mor.range_seq_le ..).trans ((span_le ..).mp le_rfl _ hl)

lemma adapted_assemble [PartialOrder L] [PartialOrder R]
    (h : ∀ s, (P s).Adapted) (hr : ∀ s, Function.Injective (r s))
    (hm : ∀ s, Monotone (r s)) : (assemble P r).Adapted where
  top := by simp [span_assemble, fun s => (h s).top]
  epic z := (bipro.epic_map_iff _).mpr fun a => (h a.1.1).epic _
  early z := by
    rw [span_assemble, pull_assemble_inc _ _ hr]
    dsimp only [assemble]
    rw [bipro.ker_map]
    refine Sb.prodPi_le_prodPi.mpr fun a =>
      ((h a.1.1).early _).trans (Mor.pull_mono _ (span_mono _ ?_))
    intro l hl
    exact Set.mem_preimage.mpr
      (((hm _).strictMono_of_injective (hr _) hl).trans_eq a.2)
  late z := by
    rw [span_assemble, pull_assemble_inc _ _ hr]
    dsimp only [assemble]
    rw [bipro.ker_map]
    refine Sb.prodPi_le_prodPi.mpr fun a =>
      le_trans (Mor.pull_mono _ (span_mono _ ?_)) ((h a.1.1).late _)
    intro l hl hle
    exact hl (a.2.ge.trans (hm _ hle))

end OAI.NumberTheory.Langlands.Recording.Layers
