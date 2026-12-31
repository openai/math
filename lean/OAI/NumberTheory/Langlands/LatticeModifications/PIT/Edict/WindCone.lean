module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Flex
public import OAI.NumberTheory.Langlands.Cube.Geometry

/-! # Waning through the relief cube -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict

open _root_.CategoryTheory Program

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {e : Edict M D ι}

open Cube
variable {n : ℕ} {d : Fin n → D} (h : e.Basic) (a : ∀ i, e.head.eff (d i))

theorem wind_step {s t : Vtx n} {i} (b : Step s t i) :
    wane d s - wane d t = d i := by
  rw [wane, wane, neg_sub_neg, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · simp [b.src,b.tgt]
  · intro k _ g
    rw [b.same k g,sub_self]
  · simp

include h a

theorem Basic.wind_eff {s t : Vtx n} (b : s ≤ t) :
    e.head.eff (wane d s - wane d t) := by
  rw [wane, wane, neg_sub_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_induction _ _ (fun _ _ => h.heading.add) h.heading.zero ?_
  intro i _
  have j := b i
  cases g : s i
  · cases t i <;> simp [a,h.heading.zero]
  · have v : t i = true := by rw [g] at j; exact top_unique j
    simp [v,h.heading.zero]

omit h a

theorem pure_minus (d d' : D) :
    (Entry.pure d : Entry I D) + .pure (-(d-d')) = .pure d' :=
  Entry.ext (add_zero _) (add_zero _) (show d + (-(d-d')) = d' by abel)

include h

theorem Basic.slide_pure {d₁ d₂ : D} (b : e.head.eff (d₁ - d₂)) :
    e.program.Go false (base M d₁) (base M d₂) (MX.id _ _) := by
  have k := h.leans.slide (p := e.pure d₁) b
  change e.program.Go false (base M d₁) ⟨_,.pure d₁ + .pure (-(d₁-d₂))⟩ (MX.id _ _) at k
  rw [pure_minus] at k
  exact k

include a

theorem Basic.wind_runs : e.program.Runs (reliefBoard M d) where
  ok _ := e.ok_base _
  go b := h.slide_pure (h.wind_eff a b)
  comm := {
    id _ := .refl _
    seq _ _ := same_eq (MX.id_seq _)
  }

theorem Basic.wind_tile (b : e.apart d) : e.program.Tile (reliefBoard M d) :=
  .root (h.wind_runs a) (.inr (.inr ⟨_,b,rfl⟩))

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict
