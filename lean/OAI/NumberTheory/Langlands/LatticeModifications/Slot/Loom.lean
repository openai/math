module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Spool
public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb

/-!
# Lifting a spool
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot


open scoped Ac

variable {N : Ac} [Tensor N] {S : WireSys N} {X Y W : N}
variable {T : WireSys N} (e : S.Emb T)

open Finset

theorem emb_strip (a b : S.pred W) (u : S.pred (X ⊗ₒ W)) :
    e (strip a b u) = strip (e a) (e b) (e u) := by
  unfold strip grCut
  rw [e.app_sup, e.app_inf, e.app_lcyl, e.app_lcyl]

theorem emb_stitch (a b : S.pred W) (x : S.pred X) :
    e (stitch a b x) = stitch (e a) (e b) (e x) := by
  unfold stitch
  rw [emb_strip, e.app_cyl]

theorem has_spool_lift (x : S.pred X) (r : ℕ → S.pred X) (ε : ℝ)
    {n : ℕ} (n_pos : 0 < n) {m : ℝ} (m_pos : 0 < m)
    (k a : ℕ → T.pred W) (u : T.pred (X ⊗ₒ W))
    (k_mem : ∀ i, ∃ b, e b = k i)
    (a_mem : ∀ i, ∃ b, e b = a i)
    (u_mem : ∃ v, e v = u)
    (k_top : k 0 = ⊤)
    (k_anti : Antitone k)
    (k_bot : k n = ⊥)
    (k_step : ∀ i, i < n → rk (k i) - rk (k (i+1)) = m)
    (a_mass : ∀ i, i < n → rk (⊤ : T.pred W) - rk (a i) = m)
    (a_inf : (range n).inf a = ⊥)
    (tall : n * m * (rk (e x) - ε) ≤ rk u)
    (near : ∀ i, i < n →
      gap (strip (k (i+1)) (k i) u) (stitch (k (i+1)) (k i) (e x)) ≤ m * ε)
    (far : ∀ i, i < n → gap u (stitch (a i) ⊤ (e (r i))) ≤ m * ε) :
    Nonempty (Spool x r ε) := by
  choose k' hk using k_mem
  choose a' ha using a_mem
  obtain ⟨v,rfl⟩ := u_mem
  refine ⟨⟨W,n,n_pos,m,m_pos,k',?_,?_,?_,?_,a',?_,?_,v,?_,?_,?_⟩⟩
  · apply e.injective
    rw [hk, k_top, e.app_top]
  · intro i j hij
    rw [← e.app_le_app, hk, hk]
    exact k_anti hij
  · apply e.injective
    rw [hk, k_bot, e.app_bot]
  · intro i hi
    rw [← e.rk_app, ← e.rk_app (k' (i+1)), hk, hk, k_step i hi]
  · intro i hi
    rw [← e.rk_app, ← e.rk_app (a' i), e.app_top, ha, a_mass i hi]
  · have eq (s : Finset ℕ) : e (s.inf a') = s.inf a := by
      induction s using Finset.induction_on with
      | empty => rw [inf_empty, inf_empty, e.app_top]
      | insert i s _ ih => rw [inf_insert, inf_insert, e.app_inf, ha, ih]
    apply e.injective
    rw [eq, a_inf, e.app_bot]
  · rwa [e.rk_app, e.rk_app] at tall
  · intro i hi
    rw [← e.gap_app, emb_strip, emb_stitch, hk, hk]
    exact near i hi
  · intro i hi
    rw [← e.gap_app, emb_stitch, ha, e.app_top]
    exact far i hi

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
