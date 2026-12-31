module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard
public import OAI.NumberTheory.Langlands.LatticeModifications.Cue.Cue

/-!
# Warmth criterion

For a payer living in a wide slot we ask for a slightly hotter
payer. In fact we can make do with a slightly *further* raised
fee, weak but above a hot one. This buys a uniform margin to absorb
the costs of the context into the sampling aperture.

`Heats` isolates the needed strength of a predicate of ready cues,
on a given epoch with economic laws controlled by the orchard.
Any one live payer provides a cue; all words that can fit in the
aperture play together.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard
open Filter
open scoped Topology

variable {σ : Type} (O : Orchard σ)

def cue (ok : Badges → Prop) (width : Badges → σ → ℝ) (y : σ → ℝ) (f : O.Fee) :
    Cue O.S where
  budget := O.gross y * O.dim.factorial
  plays A c m :=
    ok A ∧ O.Valid c ∧ 0 ≤ c ∧ 0 < m ∧ O.weak (m • y - width A) (m • f - c)
  hits A c m :=
    ok A ∧ O.Valid c ∧ 0 ≤ c ∧ 0 < m ∧ m • y = width A ∧ m • f = c

def Heats (ok : Badges → Prop) (width : Badges → σ → ℝ) (ready : Cue O.S → Prop) : Prop :=
  ∀ y f, O.Live y f → ready (O.cue ok width y f)

variable {O} {x y : σ → ℝ} {f c : O.Fee}


lemma Sound.cue_sound (s : O.Sound) {ok width} (h : O.Live y f) :
    (O.cue ok width y f).Sound ok where
  budget_nonneg := mul_nonneg (s.gross_nonneg h.wide) (by positivity)
  hit := by
    rintro A d m ⟨ha, hd, hn, hm, hw, hf⟩
    refine ⟨ha, hd, hn, hm, ?_⟩
    rw [hw, hf, sub_self, sub_self]
    exact s.weak_zero
  ok_of ha := ha.1
  nonneg ha := ha.2.2.1
  bounded ha := by
    obtain ⟨b, -, hb⟩ := s.bounded ha.2.1.mem
    exact ⟨b, by rintro _ ⟨v, rfl⟩; exact hb v⟩
  pos ha := ha.2.2.2.1

lemma Sound.tune' (s : O.Sound)
    (h : O.Live y f) (hc : c ∈ O.costs) (x : σ → ℝ) (ε : ℝ) (he : 0 < ε) :
    ∃ (g F : O.Fee) (m : ℝ), 1 ≤ m ∧ O.hot y g ∧ f ≤ g ∧ g ≤ F ∧ F ≤ addC f ε ∧
      O.Valid F ∧ (∀ᶠ u : (σ → ℝ) × (σ → ℝ) in 𝓝 (x, y),
        O.weak u.2 F ∧ O.weak (m • u.2 - u.1) (m • F - c)) := by
  obtain ⟨g, hg, hfg, hgf, -⟩ := s.hot_raise h.wide h.weak (half_pos he)
  obtain ⟨t, b₀, hb₀, b₁, b₂⟩ := (s.carry h.wide (O.costs.neg_mem hc) (-x)).exists
  obtain ⟨N, -, hN⟩ := s.bounded (O.costs.neg_mem hb₀.mem)
  let b := addC b₀ N
  have bpos : 0 ≤ b := by
    intro i
    change 0 ≤ b₀ i + N
    exact neg_le_iff_add_nonneg'.mp (hN i)
  have hb : O.Valid b := ⟨s.shift_mem hb₀.mem _, fun _ => bpos⟩
  have b1 : O.hot (t • y) b := s.hot_shift b₁ _
  have b2 : O.hot (-x + t • y) (-c + b) := by
    convert s.hot_shift b₂ N using 1
    exact (add_assoc ..).symm
  obtain ⟨M, -, hM⟩ := s.bounded hb.mem
  have gh : ∀ᶠ m : ℝ in atTop, O.hot (y - m⁻¹ • t • y) g := by
    apply Tendsto.eventually _ (s.hot_nhds hg)
    have h0 : Tendsto (fun m : ℝ => m⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa using (tendsto_const_nhds (x := y)).sub
      (h0.smul (tendsto_const_nhds (x := t • y)))
  have bd : ∀ᶠ m : ℝ in atTop, m⁻¹ * M ≤ ε / 2 :=
    (tendsto_inv_atTop_zero.mul_const M).eventually (ge_mem_nhds (by simpa using half_pos he))
  obtain ⟨m, ⟨gm, bm⟩, hm⟩ := ((gh.and bd).and (eventually_ge_atTop 1)).exists
  have mp : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have mi := (inv_pos.mpr mp).le
  have gg := h.valid.up (s.mem (s.hot_weak hg)) hfg
  refine ⟨g, g + m⁻¹ • b, m, hm, hg, hfg,
    le_add_of_nonneg_right (smul_nonneg mi bpos), ?_,
    gg.add (hb.smul mi), ?_⟩
  · intro v
    change g v + m⁻¹ * b v ≤ f v + ε
    have : g v ≤ f v + ε/2 := hgf v
    linarith [mul_le_mul_of_nonneg_left (hM v) mi]
  · have a := (continuous_snd.sub (continuous_const (y := m⁻¹ • t • y))).tendsto (x, y)
    have z := (continuous_fst.neg.add (continuous_const (y := t • y))).tendsto (x, y)
    filter_upwards [a.eventually (s.hot_nhds gm), z.eventually (s.hot_nhds b2)] with u gu bu
    constructor
    · simpa using s.weak_add (s.hot_weak gu) (s.weak_smul (s.hot_weak b1) mi)
    · have w := s.weak_add (s.weak_smul (s.hot_weak gu) mp.le) (s.hot_weak bu)
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at w
      rw [smul_sub, smul_inv_smul₀ mp.ne'] at w
      rw [smul_add, smul_inv_smul₀ mp.ne']
      convert w using 1 <;> abel

-- Compatibility; non-credit no longer needed.
lemma Sound.tune (s : O.Sound) (_n : ¬O.credit)
    (h : O.Live y f) (hc : c ∈ O.costs) (x : σ → ℝ) (ε : ℝ) (he : 0 < ε) :
    ∃ (g F : O.Fee) (m : ℝ), 1 ≤ m ∧ O.hot y g ∧ f ≤ g ∧ g ≤ F ∧ F ≤ addC f ε ∧
      O.Valid F ∧ (∀ᶠ u : (σ → ℝ) × (σ → ℝ) in 𝓝 (x, y),
        O.weak u.2 F ∧ O.weak (m • u.2 - u.1) (m • F - c)) :=
  s.tune' h hc x ε he

end OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard
