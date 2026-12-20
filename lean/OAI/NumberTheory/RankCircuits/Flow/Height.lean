module

public import OAI.NumberTheory.RankCircuits.Flow.Rebate

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow.Deck

variable {F : Flow}

/-- A quotation after possibly passing to independent powers. `h` is a
height budget; `d` is an allowance for the gap term. -/
inductive Quote (m : ℕ) : {A : Type} → [AddCommGroup A] → Deck F A → ℝ → ℝ → Prop
  | basic {A} [AddCommGroup A] {x y : Deck F A} {h d : ℝ}
      (budget : y.Budget h) (gap_le : gap m x y ≤ d) :
      Quote m x h d
  | divide {A} [AddCommGroup A] {x : Deck F A} {h d : ℝ}
      (I : Type) [Fintype I] [Nonempty I]
      (many : Quote m (x.block I) (Fintype.card I * h) (Fintype.card I * d)) :
      Quote m x h d

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

def b (m : ℕ) (S : ℝ) (x : Deck F A) : ℝ :=
  sInf {v | ∃ h d, Quote m x h d ∧ v = h + S * d}


section

variable [Laws F] {m : ℕ} {x : Deck F A} {h d : ℝ}

private theorem card_pos (I : Type) [Fintype I] [Nonempty I] :
    0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos

theorem Quote.nonneg (hm : 0 < m) (q : Quote m x h d) : 0 ≤ h ∧ 0 ≤ d := by
  induction q with
  | basic p l => exact ⟨p.nonneg, (gap_nonneg _ _ hm).trans l⟩
  | divide I _ ih =>
    exact ⟨nonneg_of_mul_nonneg_right ih.1 (card_pos I),
      nonneg_of_mul_nonneg_right ih.2 (card_pos I)⟩

theorem Quote.map (q : Quote m x h d) (f : A →+ B) (inj : Function.Injective f) :
    Quote m (x.map f) h d := by
  induction q generalizing B with
  | basic p l => exact .basic (p.map f) ((gap_map_inj _ _ _ _ inj).le.trans l)
  | divide I _ ih =>
    apply Quote.divide I
    rw [← map_rows]
    exact ih _ (rows_injective inj I)

theorem Quote.block (q : Quote m x h d) (I : Type) [Fintype I] :
    Quote m (x.block I) (Fintype.card I * h) (Fintype.card I * d) := by
  induction q with
  | basic p l =>
    exact .basic (p.block I) (by rw [gap_block]; gcongr)
  | @divide _ _ z _ _ J _ _ _ ih =>
    obtain ⟨f, inj, e⟩ := block_transpose I z J
    have r := ih.map f inj
    apply Quote.divide J
    rw [← e]
    simpa only [mul_left_comm] using r

private theorem Quote.basic_prod {y : Deck F B} {h' d'} (q : Quote m y h' d')
    {w : Deck F A} (p : w.Budget h) (l : gap m x w ≤ d) :
    Quote m (x.prod y) (h + h') (d + d') := by
  induction q generalizing A h d with
  | basic b g =>
    exact .basic (p.prod b) (by rw [gap_prod]; exact add_le_add l g)
  | @divide _ _ z _ _ I _ _ _ ih =>
    obtain ⟨f, inj, e⟩ := block_prod_map I x z
    apply Quote.divide I
    rw [← e, mul_add, mul_add]
    exact (ih (p.block I) (by rw [gap_block]; gcongr)).map f inj

theorem Quote.prod (p : Quote m x h d) {y : Deck F B} {h' d'} (q : Quote m y h' d') :
    Quote m (x.prod y) (h + h') (d + d') := by
  induction p generalizing B h' d' with
  | basic b g => exact q.basic_prod b g
  | @divide _ _ z _ _ I _ _ _ ih =>
    obtain ⟨f, inj, e⟩ := block_prod_map I z y
    apply Quote.divide I
    rw [← e, mul_add, mul_add]
    exact (ih (q.block I)).map f inj

theorem Quote.change (q : Quote m x h d) (z : Deck F A) :
    Quote m z h (d + gap 1 z x.flip) := by
  induction q with
  | basic b g => exact .basic b ((gap_change ..).trans (add_le_add_left g _))
  | divide I _ ih =>
    apply Quote.divide I
    rw [mul_add, ← gap_block, block_flip]
    exact ih _

omit [Laws F] in
theorem le_b {S c : ℝ} (hc : ∀ h d, Quote m x h d → c ≤ h + S * d) :
    c ≤ b m S x := by
  refine le_csInf ?_ ?_
  · exact ⟨_, 0, _, .basic budget_zero le_rfl, rfl⟩
  · rintro _ ⟨h', d', q, rfl⟩
    exact hc h' d' q

variable {S : ℝ}

theorem Quote.bound (q : Quote m x h d) (hm : 0 < m) (hs : 0 ≤ S) :
    b m S x ≤ h + S * d := by
  refine csInf_le ⟨0, ?_⟩ ⟨h, d, q, rfl⟩
  rintro _ ⟨_, _, p, rfl⟩
  exact add_nonneg (p.nonneg hm).1 (mul_nonneg hs (p.nonneg hm).2)

theorem b_nonneg (hm : 0 < m) (hs : 0 ≤ S) (x : Deck F A) : 0 ≤ b m S x :=
  le_b fun _ _ p ↦ add_nonneg (p.nonneg hm).1 (mul_nonneg hs (p.nonneg hm).2)

theorem b_le_budget (hm : 0 < m) (hs : 0 ≤ S) (x : Deck F A)
    {y : Deck F A} (p : y.Budget h) :
    b m S x ≤ h + S * gap m x y :=
  (Quote.basic p le_rfl).bound hm hs

theorem b_le (hm : 0 < m) (hs : 0 ≤ S) (x : Deck F A) : b m S x ≤ S * x.ent := by
  simpa using b_le_budget hm hs x budget_zero

theorem b_map_le (hm : 0 < m) (hs : 0 ≤ S) (x : Deck F A)
    {f : A →+ B} (inj : Function.Injective f) :
    b m S (x.map f) ≤ b m S x :=
  le_b fun _ _ p ↦ (p.map f inj).bound hm hs

theorem b_mono (hm : 0 < m) (hs : 0 ≤ S) {T} (l : S ≤ T) (x : Deck F A) :
    b m S x ≤ b m T x :=
  le_b fun _ _ p ↦ (p.bound hm hs).trans (by gcongr; exact (p.nonneg hm).2)

theorem b_concave (hm : 0 < m) (hs : 0 ≤ S) {T a a'} (ht : 0 ≤ T)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (e : a + a' = 1) (x : Deck F A) :
    a * b m S x + a' * b m T x ≤ b m (a * S + a' * T) x := by
  refine le_b fun h d q ↦ ?_
  calc
    _ ≤ a * (h + S * d) + a' * (h + T * d) := by
      gcongr
      · exact q.bound hm hs
      · exact q.bound hm ht
    _ = _ := by rw [show a' = 1 - a by linarith]; ring

theorem b_change (hm : 0 < m) (hs : 0 ≤ S) (x z : Deck F A) :
    b m S z ≤ b m S x + S * gap 1 z x.flip := by
  rw [← sub_le_iff_le_add]
  exact le_b fun _ _ p ↦ by linarith only [(p.change z).bound hm hs]

theorem b_prod_le (hm : 0 < m) (hs : 0 ≤ S) (x : Deck F A) (y : Deck F B) :
    b m S (x.prod y) ≤ b m S x + b m S y := by
  rw [← sub_le_iff_le_add]
  refine le_b fun _ _ p ↦ ?_
  rw [sub_le_comm]
  exact le_b fun _ _ q ↦ by linarith only [(p.prod q).bound hm hs]

theorem b_block (hm : 0 < m) (hs : 0 ≤ S) (x : Deck F A)
    (I : Type) [Fintype I] [Nonempty I] :
    b m S (x.block I) = Fintype.card I * b m S x := by
  have pos := card_pos I
  apply le_antisymm
  · rw [← div_le_iff₀' pos]
    refine le_b fun _ _ p ↦ ?_
    rw [div_le_iff₀' pos]
    exact ((p.block I).bound hm hs).trans (by ring_nf; exact le_rfl)
  · refine le_b fun h d q ↦ ?_
    have p : Quote m x (h / Fintype.card I) (d / Fintype.card I) :=
      .divide I (by simpa [mul_div_cancel₀ _ pos.ne'] using q)
    rw [← le_div_iff₀' pos, add_div, mul_div_assoc]
    exact p.bound hm hs

end

/-! Grading -/

section
variable [Good F] {m : ℕ} {S : ℝ}

private theorem image_bound (hm : 0 < m) (hs : 0 ≤ S) (z : Deck F B)
    (p : Packet F A) (f : A →+ B) {r : Request F} {ε}
    (g : Grade p.desk (f ∘ p.signal) r ε) :
    b m S z ≤
      F.ht g.y.desk / Fintype.card g.I + S * gap m z (p.deck.map f) := by
  have gb : gap m (z.block g.I) g.y.deck ≤ Fintype.card g.I * gap m z (p.deck.map f) := by
    rw [← gap_block]
    exact gap_le_of_dom _ _ (g.y_le p f) (g.y_ent p f).ge
  have pos := card_pos g.I
  apply le_of_mul_le_mul_left _ pos
  rw [← b_block hm hs, mul_add, mul_div_cancel₀ _ pos.ne', mul_left_comm _ S]
  exact (b_le_budget hm hs _ g.y.budget).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left gb hs) _)

private theorem packet_bound (hm : 0 < m) (hs : 0 ≤ S)
    (r : Request F) (f : A →+ B) (x : Deck F A)
    (hx : x.Full) {k} (hk : Kernel x f k) (p : Packet F A) :
    b m S k + b m S (x.map f) + charge r x f - 2 * S * x.defect ≤
      F.ht p.desk + (S + r.mass) * gap (m + m) x p.deck := by
  apply le_of_forall_pos_le_add
  intro ε pos
  obtain ⟨g⟩ := Good.grade p.desk (f ∘ p.signal) r ε pos
  have im := image_bound hm hs (x.map f) p f g
  have ker := b_le_budget hm hs k (g.k_budget p f)
  have grade := mul_le_mul_of_nonneg_left
    (gap_grade m hx hk (g.k_kernel p f)) hs
  have cost := charge_change p.deck f hx (add_pos hm hm) r
  rw [show charge r p.deck f = r.rebate (.single p.desk) (f ∘ p.signal) from
    charge_mk ..] at cost
  linarith only [im, ker, grade, cost, g.budget]

/-- The quantitative grade inequality for individual terms of
height regularization. -/
theorem b_grade (hm : 0 < m) (hs : 0 ≤ S)
    (r : Request F) (f : A →+ B) (x : Deck F A) (hx : x.Full)
    {k} (hk : Kernel x f k) :
    b m S k + b m S (x.map f) + charge r x f ≤
      b (m + m) (S + r.mass) x + 2 * S * x.defect := by
  rw [← sub_le_iff_le_add]
  apply le_b
  intro h d q
  induction q generalizing B with
  | basic budget l =>
    obtain ⟨p, lo, eq, -, hp⟩ := budget.pack
    exact (packet_bound hm hs r f _ hx hk p).trans
      (add_le_add hp (mul_le_mul_of_nonneg_left
        ((gap_le_of_dom _ _ lo eq.ge).trans l) (add_nonneg hs r.mass_nonneg)))
  | divide I _ ih =>
    have ind := ih (rows f I) (hx.block I) (hk.block I)
    rw [map_rows, b_block hm hs, b_block hm hs, charge_block, defect_block] at ind
    apply le_of_mul_le_mul_left _ (card_pos I)
    linarith only [ind]

end

end OAI.NumberTheory.RankCircuits.Flow.Deck
