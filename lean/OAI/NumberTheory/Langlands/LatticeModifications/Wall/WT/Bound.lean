module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Strike

/-!
# Weight bound
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT.Chamber
open Lab
open AG AG.Space Ordnance Plaques

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {d : Dial S σ} {i : R.I}
    [ChowBM R.k] [Biv (Space R.k)] {a : ℕ}
    {p : Prescription A σ i} {j : ℕ} {e : (S.profile i).Aux → ℕ}
    {μ : (A.alcove d).Stamp}
    [R.Valid] (C : Canvas A.D) (H : Chamber A d i j e p)
include H

lemma wide_bound (x : Input S i a) (T : Tariff) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ ⦃μ y m r⦄, (A.alcove d).Trusted μ → μ.Affords T y m →
        0 < r → (∀ u, r ≤ y u) →
          ‖wide p μ C x‖ ≤ K * m / r ^ j := by
  obtain ⟨w, hw, b⟩ := H.supply x
  obtain ⟨t, s, tj, hs⟩ := b 1 (orthant_pos.mpr fun _ => zero_lt_one)
  have v := H.valid _ _ hw
  obtain ⟨L,hL,h⟩ := v.receipt_bound
  have nn := T.bill_nonneg t hs.pos.le
  refine ⟨L * (w.sectors.card * T.bill t s), by positivity, ?_⟩
  intro μ y m r hm f rpos ry
  have le : w.q.dir.cone.Le (r • (w.q.dir.old.vec 1)) (w.q.dir.old.vec y) := by
    unfold Le
    rw [← map_smul, ← map_sub]
    exact w.healthy.valid.safe.nn (orthant_le.mpr (show r • (1 : σ → ℝ) ≤ y from
      fun u => by simpa using ry u))
  obtain ⟨g,k,l⟩ := h hm _ fun _ => v.bound f ((hs.smul rpos).mono le)
  refine (C.norm_wider_le _).trans ?_
  rw [H.amount_eq hm x hw k]
  rw [Tariff.bill_mul,tj] at l
  exact l.trans_eq (by ring)


end WT.Chamber

namespace WT

open AG AG.Space Ordnance Plaques

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {d : Dial S σ} {i : R.I}
    [ChowBM R.k] [Biv (Space R.k)] {a : ℕ}
    {p : Prescription A σ i} {j : ℕ} {e : (S.profile i).Aux → ℕ}
    {μ : (A.alcove d).Stamp}
    [R.Valid] [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]
    [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    (C : Canvas A.D)

omit [R.Valid] in
lemma induction_inject {q : MarkCH C.rep (S.profile i).word → Prop}
    (g : ∀ a (x : Input S i a) y, q (MarkCH.inject C.rep x y))
    (z : q 0)
    (add : ∀ x y, q x → q y → q (x+y))
    (smul : ∀ (c : ℂ) x, q x → q (c • x))
    (x) : q x := by
  let S : Submodule ℂ (MarkCH C.rep (S.profile i).word) :=
    { carrier := {x | q x}
      zero_mem' := z
      add_mem' := add _ _
      smul_mem' := fun c x => smul c x }
  have e : S.mkQ = 0 := MarkCH.inject_ext _ fun a x y =>
    (Submodule.Quotient.mk_eq_zero _).mpr (show _ ∈ S from g a x y)
  exact (Submodule.Quotient.mk_eq_zero S).mp (DFunLike.congr_fun e x)


open Lab in
lemma Chamber.bound (H : Chamber A d i j e p) (z) (T : Tariff) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ ⦃μ y m r⦄, (A.alcove d).Trusted μ → μ.Affords T y m →
      0 < r → (∀ u, r ≤ y u) →
        ‖strike C p μ z‖ ≤ K * m / r ^ j := by
  induction z using induction_inject C with
  | g a x y =>
    obtain ⟨K,hK,h⟩ := H.wide_bound C x T
    refine ⟨K * ‖y‖, by positivity, ?_⟩
    intro μ b m r t f hr hr'
    rw [H.strike_inject C t]
    refine ((wide p μ C x).le_of_opNorm_le (h t f hr hr') y).trans_eq (by ring)
  | z => exact ⟨0, le_rfl, by intros; simp⟩
  | add x y h k =>
    obtain ⟨K,hK,h⟩ := h
    obtain ⟨L,hL,k⟩ := k
    exact ⟨K+L, by positivity, fun _ _ _ _ t f hr hp => by
      rw [map_add, add_mul, add_div]
      exact (norm_add_le ..).trans (add_le_add (h t f hr hp) (k t f hr hp))⟩
  | smul c x h =>
    obtain ⟨K,hK,h⟩ := h
    exact ⟨‖c‖ * K, by positivity, fun _ _ _ _ t f hr hp => by
      rw [map_smul, norm_smul, mul_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (h t f hr hp) (norm_nonneg _)⟩

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
