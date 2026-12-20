module

public import OAI.NumberTheory.ShaFiniteness.Initial.Area.Step
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Pi

/-!
# A book of attainable values versus time
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Area

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {D : Script} {S : Square D} [TapeTheory]

open Stage.Obj

omit [TapeTheory] in
lemma joint_le (h : S.Show) {W} (F : Fleet S.menu W) {X : (S.V W).obj.Cut}
    (Y : ∀ i, (S.slot (F.tag i)).obj.Cut)
    (k : ∀ i, (S.ev (F.tag i) W).map X ≤ Y i) :
    len X ≤ ∑ i, len (Y i) := by
  have hi : Function.Injective (Hom.pi (fun i => S.ev (F.tag i) W)) :=
    (injective_iff_map_eq_zero _).mpr (fun x hx =>
      h.joint F.tag F.apart F.width.symm x (fun i => congrFun hx i))
  rw [← Hom.len_map_of_injective hi X, ← Cut.len_pi Y]
  exact len_mono (Hom.map_le.mpr (fun _ hx i => k i ((S.ev (F.tag i) W).map_mem hx)))

namespace Trial
open WC
variable (T : Trial S)

/-- Reachable state (time t, value x).
At sufficiently large W and with sufficiently low slots totaling
width W, the available total adjusted price is at least `W*x-o(W)`. -/
def Book (t x : ℝ) : Prop :=
  ∀ r : ℝ, r < x → ∀ᶠ W in atTop, ∃ P : S.menu → Prop,
    (∀ᶠ s in T.low W, P s) ∧
    ∀ F : Fleet S.menu W, (∀ i, P (F.tag i)) →
      ∃ X : ∀ i, (S.slot (F.tag i)).obj.Cut,
        (∀ i, (T.charged (F.tag i) W).Good (X i)) ∧
        r * W ≤ ∑ i, T.cash W t (F.tag i) (X i)

lemma close {t x} (h : ∀ ε : ℝ, 0 < ε → T.Book t (x-ε)) : T.Book t x :=
  fun r hr => h _ (half_pos (sub_pos.mpr hr)) r (by linarith)

lemma start (t) : T.Book t 0 := by
  intro r hr
  filter_upwards [eventually_ge_atTop 0] with W hw
  refine ⟨fun _ => True, eventually_true _, fun F _ => ⟨_, fun i => (T.charged _ _).good_bot,?_⟩⟩
  simpa [cash] using mul_nonpos_of_nonpos_of_nonneg hr.le hw

lemma cash_next (W t u s X) :
    T.cash W u s X = T.cash W t s X + (u-t) * len X := by unfold cash; ring

lemma step {t x u y} (ht : 0 ≤ t) (h : T.Book t x) (hu : t ≤ u)
    (hy : y ≤ x+(u-t)*len (T.bank t)) :
    T.Book u y := by
  intro r hr
  let ε := (y-r)/3
  have he : 0 < ε := by unfold ε; linarith
  have hc : r-(x-ε)+ε < (u-t)*len (T.bank t) := by unfold ε; linarith
  filter_upwards [h _ (sub_lt_self x he), eventually_gt_atTop 0, eventually_ge_atTop (t+T.mu),
    ((T.tendsto_bank t).const_mul (u-t)).eventually (le_mem_nhds hc)]
    with W h₀ hw hw' hi
  obtain ⟨P,hP,hp⟩ := h₀
  refine ⟨_, hP.and (T.update ht hw' he), fun F hF => ?_⟩
  obtain ⟨X,hX,hx⟩ := hp F (fun i => (hF i).1)
  choose Y hY hy k using fun i => (hF i).2 (X i) (hX i)
  refine ⟨Y,hY,?_⟩
  have j := mul_le_mul_of_nonneg_left (joint_le T.showData F Y hy) (sub_nonneg.mpr hu)
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ => k i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, F.width] at b
  rw [← mul_div_assoc, le_div_iff₀ hw] at hi
  simp only [T.cash_next W t u, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith only [j,b,hi,hx]

end Trial
end OAI.NumberTheory.ShaFiniteness.Area
