module

public import OAI.NumberTheory.Langlands.Price.Continuation

/-!
# Charge bounds on connected sets
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open Filter Topology
open scoped Real

variable {C : TriCat.{0}} {S : Type*} [TopologicalSpace S] {s : Set S} {x y : S} {P : S → Price C}

lemma exists_close_uniform (hs : IsPreconnected s) (hp : ContinuousOn P s)
    (hx : x ∈ s) {t} (ht : IsCompact t) (sub : t ⊆ s) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ y ∈ t, (P x).Close (P y) d := by
  rcases t.eq_empty_or_nonempty with rfl | ne
  · exact ⟨0, le_rfl, by simp⟩
  obtain ⟨y,my,b⟩ := ht.exists_isMaxOn ne
    ((continuous_const (y := P x)).edist continuous_id |>.comp_continuousOn (hp.mono sub) :
      ContinuousOn (fun y => edist (P x) (P y)) t)
  obtain ⟨d,k⟩ := exists_close hs hp hx (sub my)
  exact ⟨d,k.nonneg, fun z mz => close_of_edist_le k.nonneg ((b mz).trans k.edist_le)⟩

lemma propagate_arc (hs : IsPreconnected s) (hp : ContinuousOn P s)
    {ε : ℝ} (hε : 0 ≤ ε) (he : ε < 1) (err : ∀ y ∈ s, (P x).Error (P y).Z ε)
    (hx : x ∈ s) (hy : y ∈ s) :
    (P x).Disp (P y) (Real.arcsin ε / π) := by
  let d := Real.arcsin ε / π
  have hd : d < 1/2 := arc_lt he
  refine propagate hs (R := fun t => (P x).Disp (P t) d) ?_ hx ?_ hy
  · intro a ha
    filter_upwards [self_mem_nhdsWithin, tendsto_iff.mp (hp a ha) _ (sub_pos.mpr hd)]
      with b hb h
    have room : d + (1/2 - d) + d < 1 := by linarith
    exact ⟨fun g => (g.trans h.disp).improve_arc (err _ hb) hε he room,
      fun g => (g.trans h.disp.symm).improve_arc (err _ ha) hε he room⟩
  · exact (Disp.refl _).mono (arc_nonneg hε)

end OAI.NumberTheory.Langlands.Price

end

/-!
# Best mass bound
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Price

variable {C : TriCat.{0}} (P : Price C) (f : C → ℝ)

def HasBound : Prop := ∃ b, ∀ X, f X ≤ b * P.mass X

noncomputable def best : ℝ := sInf {b | 0 ≤ b ∧ ∀ X, f X ≤ b * P.mass X}

variable {P f} {d : ℝ}

lemma best_le (d0 : 0 ≤ d) (h : ∀ X, f X ≤ d * P.mass X) :
    P.best f ≤ d :=
  csInf_le ⟨0, fun _ u => u.1⟩ ⟨d0,h⟩

lemma HasBound.spec (h : P.HasBound f) :
    0 ≤ P.best f ∧ ∀ X, f X ≤ P.best f * P.mass X := by
  let s := {b | 0 ≤ b ∧ ∀ X, f X ≤ b * P.mass X}
  have cs : IsClosed s := by
    unfold s
    rw [Set.ofPred_and]
    apply isClosed_le continuous_const continuous_id |>.inter
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun _ => isClosed_le continuous_const (by fun_prop))
  obtain ⟨b,k⟩ := h
  exact cs.csInf_mem ⟨max 0 b, le_max_left .., fun X =>
    (k X).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (P.mass_nonneg X))⟩
    ⟨0, fun _ u => u.1⟩

end OAI.NumberTheory.Langlands.Price
