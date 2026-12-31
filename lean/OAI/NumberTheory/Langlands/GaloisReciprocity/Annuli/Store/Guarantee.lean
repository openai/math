module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Store.Run.Trial
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Combine

/-!
# Assembly through pressure
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Store

open ArithmeticGeometry.Langlands

open LExt Transport

variable {p : ℕ} [Fact p.Prime]
open Sweep
open scoped Topology

lemma quote_mono {I : Type} [Fintype I] {P : Plan p (F p) I} {h T a b}
    (v : P.Quote p h T P.z P.off P.V a) (e : a ≤ b) :
    P.Quote p h T P.z P.off P.V b :=
  { v with
    upper := fun t ht f hf ↦
      (v.upper t ht f hf).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl e) (Nat.cast_nonneg _))}

/-- Pre-selection of slice and field precision. -/
lemma select (sw : Claim p (F p)) (s : Shelf) (H : ℕ) (C : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A, C ≤ A ∧ ∀ Tmax : ℝ, ∃ (q : Slice s H) (C' δ : ℝ),
      A ≤ C' ∧ q.price q.n ≤ A ∧
      0 < δ ∧ δ ≤ q.gap ∧ δ < 1 ∧
      ∀ n : ℕ, ∀ᶠ h in 𝓝[>] (0 : ℝ),
        ∀ (I : Type) [Fintype I] [Nonempty I] (P : Plan p (F p) I),
        Fintype.card I = n → P.Sound C' q.gap → P.start ≤ δ →
        P.price 0 = q.price 0 →
        ∀ T ∈ Set.Ioc 0 Tmax,
        P.Quote p h T P.z P.off P.V (P.rebates + ε) := by
  obtain ⟨a, f⟩ := Slice.exists_slice s H
  let A := max C a
  refine ⟨A, le_max_left .., fun Tmax ↦ ?_⟩
  let C' := max A (max Tmax 1)
  have hA : A ≤ C' := le_max_left ..
  have hT : Tmax ≤ C' := (le_max_left ..).trans (le_max_right ..)
  have hv : 1 ≤ C' := (le_max_right ..).trans (le_max_right ..)
  have ht : 0 < terminalCoeff C' := add_pos_of_nonneg_of_pos
    (sq_nonneg _) (zero_lt_one.trans_le hv)
  obtain ⟨q, qn, q0⟩ := f _ (div_pos (half_pos hε) ht)
  obtain ⟨d, hd, m⟩ := sw _ _ _ hv q.gap_pos (half_pos hε)
  let δ := min d (min q.gap (1 / 2))
  have hd' : δ ≤ d := min_le_left ..
  refine ⟨q, C', δ, hA, qn.trans (le_max_right ..),
    lt_min hd (lt_min q.gap_pos (by norm_num)),
    (min_le_right ..).trans (min_le_left ..),
    ((min_le_right ..).trans (min_le_right ..)).trans_lt (by norm_num), fun n ↦ ?_⟩
  filter_upwards [m n] with h r
  intro I _ _ P hn sound ht0 he T t
  refine quote_mono (r I P hn sound (ht0.trans hd') T t.1 (t.2.trans hT)) ?_
  rw [he]
  linarith only [(le_div_iff₀ ht).mp q0]

variable [Theory p]
variable {ι : Type} [Fintype ι] {d : ι → ℕ}
variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
variable {ok : Venue p → Prop} {f : Frame p d L} {k : ℕ} {sharp : Bool}

/-- Once H, M and the field prerequisites for windows are known. -/
lemma offer_from_stock (sw : Claim p (F p))
    {c B M H : ℕ} {S : Finset (QpBar p)} {ε η C D c₀ : ℝ}
    {s : Shelf} {low high : Gauge p}
    (stock : Stocks ok f c₀ low B S η (Probe.rate k sharp / (2 * Real.log p) + ε / 2)
      M s C high D)
    (hε : 0 < ε) (hc : c ≤ H) (hD : D ≤ H)
    (K₀ : LExt p)
    (wins : ∀ K ≥ K₀, K.ht H ≤ 1 → ∀ π : K, IsUnif π →
      ∃ ch, Window ch c₀ c H π low high D) :
    ∃ A : ℝ, ∀ Tmax : ℝ, 0 < Tmax → ∃ δ, 0 < δ ∧
      ValidAt ok f k sharp c B S ε η M K₀ H A Tmax δ := by
  obtain ⟨A, hA, a⟩ := select sw s H C (half_pos hε)
  refine ⟨A, fun Tmax _ ↦ ?_⟩
  obtain ⟨q, C', δ, hA', hqn, hδ, hgap, h1, m⟩ := a Tmax
  refine ⟨δ, hδ, fun K hK sm ↦ ?_⟩
  have tiny := sm.tiny.trans_lt h1
  have rad : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < K.ht 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (K.ht_pos zero_lt_one))
  filter_upwards [m (Nat.card (K.tail c)), rad] with h pr hr
  intro u hu V hV I _ g hg π hπ z hz σ hσ T hT
  have := hg.nonempty
  obtain ⟨ch, w⟩ := wins K hK tiny.le π hπ
  obtain ⟨t, v, adm⟩ := stock ch w.toGood u hu V hV σ hσ
  let r : Run p (Fixture V d L B M) I :=
    ⟨K, π, hπ, s, H, q, c, g, z, hg, hz, low, high, c₀, D, ch, w,
      σ, hσ, _, S, C, η, _, t, v, hc, hD, sm.top, tiny, sm.tax.trans hgap⟩
  have card : Fintype.card I = Nat.card (K.tail c) :=
    (Nat.card_eq_fintype_card).symm.trans hg.card
  have l := pr I r.plan card (r.sound (hA.trans hA') (hqn.trans hA'))
    (r.start.le.trans sm.tiny) rfl T hT
  have le : r.plan.rebates + ε / 2 ≤ Probe.rate k sharp / (2 * Real.log p) + ε :=
    (add_le_add r.rebates le_rfl).trans (by
      change (Probe.rate k sharp / (2 * Real.log p) + ε / 2) + ε / 2 ≤ _
      rw [add_assoc, add_halves])
  refine ⟨r.ticket, ⟨r.valid (quote_mono l le) hA hqn,
    fun x hx ↦ (w.radius x hx).trans_lt (pRad_strictAnti p hr),
    fun i x hx ↦ (w.radius x hx).trans (K.depth_root hπ (hz i)).norm_eq.symm,
    fun _ _ ↦ v.bundle _ _, fun _ _ ↦ adm _⟩⟩

theorem eventual_guarantee (sw : Claim p (F p)) (moves : HasMoves p)
    (v : Works ok f k sharp) :
    ∀ᶠ c in atTop, Guaranteed ok f k sharp c := by
  obtain ⟨c₀, low, l⟩ := v
  obtain ⟨a₀, m⟩ := low.eventually_covered
  let a := max 2 a₀
  have one : 1 < a := (show (1 : ℝ) < 2 by norm_num).trans_le (le_max_left ..)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop a),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c₀)] with c hac hc₀
  intro B hB
  obtain ⟨S, s⟩ := l B hB
  refine ⟨S, fun ε η hε hη ↦ ?_⟩
  filter_upwards [s (ε / 2) η (half_pos hε) hη] with M spec
  obtain ⟨shelf, C, high, D, stock⟩ := spec
  obtain ⟨b, n⟩ := high.eventually_covered
  obtain ⟨K₀, h⟩ := eventually_atTop.mp (m.and (n.and (eventually_defect D)))
  refine ⟨K₀, ?_⟩
  filter_upwards [eventually_ge_atTop c,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop D),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)] with H hc hD hb
  refine offer_from_stock sw stock hε hc hD K₀ ?_
  intro K hK ht π hπ
  obtain ⟨lo, hi, de⟩ := h K hK
  exact window moves one hac (Nat.cast_le.mpr hc) hc₀ ht
    (lo a (le_max_right ..)) (hi H hb) de hπ

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Store
