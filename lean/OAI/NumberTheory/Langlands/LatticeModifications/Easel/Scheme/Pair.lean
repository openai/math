module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Band
public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Session

/-!
# From the gate test to pair certificates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


namespace Scheme

open Vacuum Dust Finset

variable {S : Scheme} {d : Draft} {T : Tray} {A B C : Tokens} {m : Marker}

open Filter

variable {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
    {r : I → RateCard} {c : ∀ i, Cost (N i)}

    {w : ∀ i, Weave (N i) Badge} {V : ℕ → (Col → ℝ) → ℝ}
    {vol : (Col → ℝ) → ℝ} {j : Job} {t : Tune}

lemma pair (p : S.Legible d T) (f : S.Fine d T t (g j))
    (h : Soot.Yield U (T.shelf S.face) t r c w S.arity V)
    (a : A ⊆ T.kit.tokens) (b : B ⊆ T.kit.tokens) :
    ∀ᶠ i in U.f, S.Pair d T (r i) (c i) (w i) j A B := by
  by_cases k : A.Nonempty ∧ B.Nonempty ∧ S.Coat B ∧ Blank B ∧ Disjoint A B ∧
      (T.shelf S.face).Lags (S.base d B) (S.base d A)
  swap
  · exact Eventually.of_forall fun _ => ⟨fun x y z t r l => (k ⟨x,y,z,t,r,l⟩).elim⟩
  obtain ⟨an,bn,q,e,z,l⟩ := k
  have n : ¬ B.Plain := by
    intro m
    refine bn.ne_empty (e.eq_empty (eq_empty_iff_forall_notMem.mpr fun t g => ?_))
    obtain ⟨_,k⟩ := snow_dust g
    exact m t (snow_sub _ g) _ k
  have u : 0 ≤ B.width S.col := by rw [e.nil]; rfl
  have x := stroke S d an
  have v := h.gate _ _ _ (roof_pos S _) (g_pos j) (Rat.cast_pos.mpr (dials d).beta_pos)
    _ _ _ _ _ _ (fun _ _ => rfl) (p.fee b u q n) (x.unary (p.base a))
    ⟨S.base_disjoint d z, fun _ g => clean g, l, x.face⟩
    (base_bound b) (x.up (base_bound a))
    (net_tune ▸ Rat.cast_le.mpr (p.surplus b u q n))
    (fun _ g => (grain_bound g).trans f)
  filter_upwards [v] with i v
  exact ⟨fun _ _ _ _ _ _ => v⟩

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
