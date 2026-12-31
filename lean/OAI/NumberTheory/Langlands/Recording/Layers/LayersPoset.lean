module

public import OAI.NumberTheory.Langlands.Recording.Layers.LayersBasic
import OAI.NumberTheory.Langlands.AFBasic

/-! # Gradings with partial-order dependencies -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Layers

open scoped Ac
open Set

variable {C D : Ac} {X : C} {L K : Type}

@[expose] def reindex (P : Layers X L) (e : K → L) : Layers X K where
  source k := P.source (e k)
  obj k := P.obj (e k)
  inc k := P.inc (e k)
  read k := P.read (e k)

variable [Abel C] [Finite L] [Finite K]

lemma span_reindex (P : Layers X L) (e : K → L) (s : Set K) :
    (P.reindex e).span s = P.span (e '' s) := by
  refine eq_of_forall_ge_iff fun _ => ?_
  simp only [span_le, forall_mem_image]
  rfl

structure Adapted [PartialOrder L] (P : Layers X L) : Prop where
  top : P.span Set.univ = ⊤
  epic (l : L) : (P.read l).Epic
  early (l : L) : (P.read l).ker ≤ (P.inc l).pull (P.span (Iio l))
  late (l : L) : (P.inc l).pull (P.span (Ici l)ᶜ) ≤ (P.read l).ker

variable {P : Layers X L}

lemma Valid.adapted [LinearOrder L] (h : P.Valid) : P.Adapted where
  top := h.top
  epic := h.epic
  early l := (h.kernel l).ge
  late l := by rw [compl_Ici, h.kernel]

lemma Adapted.valid [LinearOrder L] (h : P.Adapted) : P.Valid where
  top := h.top
  epic := h.epic
  kernel l := le_antisymm (by rw [← compl_Ici]; exact h.late l) (h.early l)

variable [PartialOrder L]

lemma Adapted.reindex [PartialOrder K] (h : P.Adapted)
    (e : K ≃ L) (he : Monotone e.symm) : (P.reindex e).Adapted where
  top := by rw [span_reindex, image_univ, e.surjective.range_eq, h.top]
  epic k := h.epic _
  early k := by
    rw [span_reindex]
    refine (h.early (e k)).trans ((P.inc _).pull_mono (P.span_mono ?_))
    intro l hl
    exact ⟨e.symm l, by
      rw [mem_Iio, ← e.symm_apply_apply k]
      exact he.strictMono_of_injective e.symm.injective hl, e.apply_symm_apply _⟩
  late k := by
    rw [span_reindex]
    refine le_trans ((P.inc (e k)).pull_mono (P.span_mono ?_)) (h.late (e k))
    rintro _ ⟨i, hi, rfl⟩ hle
    exact hi (show k ≤ i by simpa using he hle)

lemma Adapted.map [Abel D] (h : P.Adapted) {f : AF C D} (hf : f.Exact) :
    (P.map f).Adapted where
  top := by rw [span_map _ hf, h.top]; simp
  epic l := hf.map_epic (h.epic _)
  early l := by
    rw [span_map _ hf]
    have := f.sub_mono (h.early l)
    rw [hf.sub_ker, hf.sub_pull] at this
    exact this
  late l := by
    rw [span_map _ hf]
    have := f.sub_mono (h.late l)
    rw [hf.sub_pull, hf.sub_ker] at this
    exact this

end OAI.NumberTheory.Langlands.Recording.Layers
