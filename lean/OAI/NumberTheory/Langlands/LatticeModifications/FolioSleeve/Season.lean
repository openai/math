module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Calendar.Charges
import OAI.NumberTheory.Langlands.Settlement
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.DeckStock

/-!
# Sleeve absolute expenses

Thus at a Choir, on Bright inventory, the extra fee condition in
the `tailor` policy is exactly the absolute usage width budget,
with companions. Either counting full or effective grain expenses.
Sum of gross squares then tends to zero.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply Touchdown Calendar Filter
open scoped Topology

variable {S : Scheme}

private theorem rated {C : ℝ}
    (big : 2 ≤ C)
    (high : ∀ s ∈ S.shape.slots, (S.shape.card : ℝ) * (1 + 2 * S.fan s) ≤ C)
    {l : Lane} (shape : l.shape = S.shape)
    {d : Draft} (h : scale d ∈ Set.Icc 1 2)
    {t} (a : l.Listed t) (gross : Bool) :
    cost t ≤ S.tab d gross t ∧
    S.tab d gross t ≤ C * cost t + 2 * (thin l.n : ℝ) := by
  have u := Rat.cast_pos (K := ℝ) |>.mpr (mesh_pos l.n)
  have v := Rat.cast_pos (K := ℝ) |>.mpr (Supply.thin_pos l.n)
  unfold cost Scheme.tab Token.fee₀
  rw [a.n]
  cases g : t.kind with
  | step k =>
    exact ⟨le_mul_of_one_le_left u.le h.1, (mul_le_mul_of_nonneg_right
      (h.2.trans big) u.le).trans (le_add_of_nonneg_right (by positivity))⟩
  | mark k low =>
    simpa only [mul_zero, zero_add] using And.intro
      (mul_nonneg (zero_le_one.trans h.1) v.le) (mul_le_mul_of_nonneg_right h.2 v.le)
  | dust F =>
    have one : (1 : ℝ) ≤ F.card := by exact_mod_cast Finset.card_pos.mpr (a.dust_nonempty g)
    have few : F.card ≤ S.shape.card := by
      rw [(a.dust g).1, shape]
      exact Finset.card_le_card (Finset.filter_subset ..)
    have f : (1 : ℝ) ≤ S.fan t.slot := by exact_mod_cast (S.fan t.slot).property
    have fit : t.slot ∈ S.shape.slots := by rw [← shape]; exact a.slot
    refine ⟨one.trans (le_mul_of_one_le_right (by positivity) ?_), ?_⟩
    · exact le_add_of_nonneg_right (by split <;> positivity)
    · rw [mul_one]
      apply le_trans _ (le_add_of_nonneg_right (by positivity))
      apply le_trans _ (high _ fit)
      dsimp only
      split <;> gcongr

variable {I : Type} {U : UFrame I} {D : Deck U} {t : Tempo U} {A : I → Tokens}

private theorem grows (h : S.Choir D t) :
    Tendsto (fun i => (t.design.seq i).n) U.f atTop := by
  obtain ⟨c,x⟩ := h.nonempty
  rw [← h.tempo c x]
  exact (h.valid.tempo _ x).design.tendsto

variable [ReceiptLaw]

theorem season (h : S.Choir D t) (inv : ∀ᶠ i in U.f, A i ⊆ (D.tray i).kit.tokens)
    (bright : ∀ᶠ i in U.f, S.Bright (A i)) (gross : Bool) :
    Under U (fun i => (t.design.seq i).n) (fun i => fee (A i)) ↔
    Under U (fun i => (t.design.seq i).n)
      (fun i => S.cost (t.design.seq i) gross (A i)) := by
  obtain ⟨C,big,high⟩ := ((eventually_ge_atTop (2:ℝ)).and
    ((eventually_all_finset S.shape.slots).mpr fun s _ =>
      eventually_ge_atTop ((S.shape.card : ℝ) * (1 + 2 * S.fan s)))).exists
  apply under_iff (c := C) (d := 2) (grows h)
  filter_upwards [inv, bright, ReceiptLaw.receipts h 1 zero_lt_one,
    h.valid.pool] with i inv bright recv p
  rw [recv.tabulate _ inv bright]
  have amp : scale (t.design.seq i) ∈ Set.Icc 1 2 :=
    ⟨recv.stretch.1.le, recv.stretch.2.trans (by norm_num)⟩
  have key (z) (x : z ∈ A i) :
      z ∈ Lane.history ((t.design.seq i).n+1) (t.design.seq i).n ∧
      cost z ≤ S.tab (t.design.seq i) gross z ∧
      S.tab (t.design.seq i) gross z ≤ C * cost z + 2 * (thin (t.design.seq i).n : ℝ) := by
    obtain ⟨_,hp,a⟩ := Tray.tokens_iff.mp (inv x)
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hp
    rw [show (t.design.seq i).n = (c.lane i).n from by rw [← h.tempo _ hc]; rfl]
    exact ⟨Lane.history_tokens (p _ hc _ le_rfl) a.mem,
      rated big high (l := c.lane i) (h.shape _ hc) amp a _⟩
  exact Calendar.compare (fun z hz => (key z hz).1) zero_le_two fun z hz => (key z hz).2

theorem season_squares (h : S.Choir D t) (inv : ∀ᶠ i in U.f, A i ⊆ (D.tray i).kit.tokens)
    (bright : ∀ᶠ i in U.f, S.Bright (A i))
    (cheap : Under U (fun i => (t.design.seq i).n) (fun i => fee (A i))) :
    Tendsto (fun i => S.squares (t.design.seq i) (A i)) U.f (𝓝 0) := by
  have a := (season h inv bright true).mp cheap
  rw [Metric.tendsto_nhds]
  intro ε pos
  filter_upwards [inv, bright, ReceiptLaw.receipts h (ε/2) (half_pos pos),
    (grows h).eventually (eventually_gt_atTop 0),
    a.eventually (ge_mem_nhds zero_lt_one)] with i inv bright recv n ratio
  have low := (div_le_one (fund_pos n)).mp ratio
  rw [Real.dist_eq, sub_zero, abs_of_nonneg]
  · exact (recv.small inv bright (low.trans (by unfold fund; simp))).trans_lt (half_lt_self pos)
  · unfold Scheme.squares
    exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
