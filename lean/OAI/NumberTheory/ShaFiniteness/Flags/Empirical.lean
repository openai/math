module

public import OAI.NumberTheory.ShaFiniteness.Flags.ChamberLevel

/-!
# Empirical bound

Take many copies of a centered chamber-level indicator in disjoint
addresses. Their successive cone-sum has norm at most O(√n), using the
*opposites* of new copies to bound the cross terms above. Pairing against
any fixed flag invariant under permutations on these addresses shows
nonpositive pairing.
-/

public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR
open Set hiding pair_comm

variable {X : Type*} [Flags X]

lemma empirical (x y : ℕ → X) (h : ∀ n, cadd (x n) (y n) = 0)
    (hy : ∀ i j, i < j → 0 ≤ pair (x i) (y j))
    (z : X) (R c : ℝ) (hR : ∀ n, size (x n) = R) (hc : ∀ n, c ≤ pair (x n) z) :
    c ≤ 0 := by
  have aux (n : ℕ) : ∃ u, n*c ≤ pair u z ∧ size u ^ 2 ≤ n*R^2 ∧
      ∀ j ≥ n, 0 ≤ pair u (y j) := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨u,h₁,h₂,h₃⟩ := ih
      refine ⟨cadd (x n) u, ?_, ?_, fun j hj =>
        (add_nonneg (hy n j hj) (h₃ j (le_of_lt hj))).trans (pair_cadd ..)⟩
      · push_cast
        exact le_trans (by linarith [hc n]) (pair_cadd ..)
      · rw [size_sq_cadd, hR, Nat.cast_succ]
        have p := pair_cadd (x n) (y n) u
        rw [h, pair_zero_left, pair_comm (y n) u] at p
        linarith [h₃ n le_rfl]
  by_contra! ch
  obtain ⟨n,hn⟩ := exists_nat_gt (R^2 * size z ^ 2 / c^2)
  have hp : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  obtain ⟨u,h₁,h₂,-⟩ := aux n
  rw [div_lt_iff₀ (by positivity)] at hn
  exact (lt_irrefl (((n : ℝ)*c)^2)) (calc
    ((n : ℝ)*c)^2 ≤ (size u * size z)^2 :=
      pow_le_pow_left₀ (by positivity) (h₁.trans (pair_le ..)) 2
    _ ≤ n * (R^2 * size z ^ 2) := by rw [mul_pow, ← mul_assoc]; gcongr
    _ < n * (n * c^2) := mul_lt_mul_of_pos_left hn hp
    _ = _ := by ring)

private def centerInd (u : Obj X) : X := shift (ind u) (-len u)

private lemma pair_centerInd (hr : rate X = 1) (u v : Obj X) :
    pair (centerInd u) (centerInd v) = len (u ⊓ v) - len u * len v := by
  simp only [centerInd, pair_shift_left, pair_shift_right, len_shift, hr, len_ind, pair_ind]
  ring

lemma len_add_of_isCompl {L : Type*} [RankLat L] {u v : L} (h : IsCompl u v) :
    len u + len v = total L := by
  rw [← len_val, h.inf_eq_bot, h.sup_eq_top, len_bot, zero_add, len_top]

lemma cadd_ind_of_isCompl {u v : Obj X} (h : IsCompl u v) :
    cadd (ind u) (ind v) = anchor 1 := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [dist_sq_eq, size_sq_cadd, size_sq_ind, size_sq_ind, pair_ind, h.inf_eq_bot, len_bot,
    pair_anchor, len_cadd, len_ind, len_ind, ← ind_top, size_sq_ind, len_top,
    len_add_of_isCompl h]
  ring

lemma pair_add_ind_le {u v : Obj X} (h : IsCompl u v) (z : X) :
    pair (ind u) z + pair (ind v) z ≤ len z := by
  exact (pair_cadd ..).trans (by rw [cadd_ind_of_isCompl h, pair_comm, pair_anchor, one_mul])

private lemma center_opp (hr : rate X = 1) {u v : Obj X} (h : IsCompl u v) :
    cadd (centerInd u) (centerInd v) = 0 := by
  rw [centerInd, centerInd, cadd_shift, ← neg_add, len_add_of_isCompl h, total_obj, hr,
    cadd_ind_of_isCompl h, shift_anchor, add_neg_cancel, anchor_zero]

lemma exists_disjoint_embeddings {I : Set ℕ} (hI : I.Infinite) :
    ∃ f : ℕ → ℕ ↪ ℕ, (∀ n, range (f n) ⊆ I) ∧
      ∀ i j, i ≠ j → Disjoint (range (f i)) (range (f j)) := by
  let F := (Encodable.encode' (ℕ × ℕ)).trans (hI.natEmbedding I)
  let g := F.trans (Function.Embedding.subtype _)
  refine ⟨fun n => ⟨fun k => g (n,k), ?_⟩, ?_, ?_⟩
  · exact fun _ _ e => congrArg Prod.snd (g.injective e)
  · rintro n _ ⟨k,rfl⟩
    exact (F (n,k)).property
  · refine fun i j h => disjoint_left.mpr ?_
    rintro _ ⟨k,rfl⟩ ⟨l,e⟩
    exact h (congrArg Prod.fst (g.injective e.symm))

lemma gateAct_ind (ρ : GateAction (Obj X)) (g : Gate) (u : Obj X) :
    gateAct ρ g (ind u) = ind (ρ g u) :=
  (ρ g).toPush.push_ind _

namespace Meter.Level

variable {m : Meter X} {I : Set ℕ} {u : Obj X}

lemma exists_action (hu : m.Level I u) (e : ℕ ↪ ℕ) (he : range e ⊆ I) :
    ∃ g : Gate, g.On I ∧ m.Level (range e) (m.action g u) := by
  obtain ⟨_,⟨c,hc,rfl⟩,t,rfl⟩ := hu
  obtain ⟨g,o,h⟩ := m.realize_rename_id e c.bits
  refine ⟨g,o.mono (Set.union_subset ((c.on_iff).mp hc)
    ((Set.image_subset_range ..).trans he)),?_⟩
  refine ⟨_,m.ch_eval (c.rename_range e),t,?_⟩
  rw [← h c c.on_bits]
  exact cut_gateAct ..

lemma pair_le_prod (hu : m.Level I u) (hr : rate X = 1) (hI : I.Infinite)
    {z : X} (hz : ∀ g : Gate, g.On I → m.act g z = z) :
    pair (ind u) z ≤ len u * len z := by
  obtain ⟨e,he,d⟩ := exists_disjoint_embeddings hI
  choose g hg hp using fun n => hu.exists_action _ (he n)
  let p (n) := m.action (g n) u
  choose q hq h using fun n => (hp n).exists_compl
  have a (n) : centerInd (p n) = m.act (g n) (centerInd u) := by
    unfold p centerInd Meter.act
    rw [gateAct_shift, gateAct_ind, (m.action _).len_eq]
  suffices pair (centerInd u) z ≤ 0 by rw [centerInd, pair_shift_left] at this; linarith
  refine empirical (fun n => centerInd (p n)) (fun n => centerInd (q n))
    (fun n => center_opp hr (h n)) ?_ z (size (centerInd u)) _ ?_ ?_
  · intro i j lt
    rw [pair_centerInd hr, (hp i).len_inf (hq j) hr (d i j lt.ne), sub_self]
  · intro n; rw [a]; exact size_gateAct ..
  · intro n
    rw [← pair_gateAct m.action (g n) (centerInd u), a]
    rw [show gateAct m.action (g n) z = z from hz _ (hg n)]

lemma len_inf_le (hu : m.Level I u) (hr : rate X = 1) (hI : I.Infinite)
    {a : Obj X} (ha : ∀ g : Gate, g.On I → m.action g a = a) :
    len (u ⊓ a) ≤ len u * len a := by
  simpa only [pair_ind, len_ind] using hu.pair_le_prod hr hI (z := ind a)
    (fun g h => by rw [act, gateAct_ind, ha g h])

end Meter.Level
end OAI.NumberTheory.ShaFiniteness
