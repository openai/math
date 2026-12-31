module

public import OAI.NumberTheory.Langlands.Search.Input
import OAI.NumberTheory.Langlands.Search.Response

/-!
# BandCredit subdivisions

A band of tests which can be split in two and witnessed at the
exponential pitch meter. By a binary tree one recovers the full
linear-meter response for credit purposes.
-/

namespace OAI.NumberTheory.Langlands.Search
open Real Filter Topology

variable {I : Type} (d : Setup I)
  {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  {S : d.Ω → Type} [∀ w, CompleteLattice (S w)] [∀ w, Ranked (S w)]
  (H : ∀ w : d.Ω, Score (L w.2) → Score (S w))
  (h : ∀ w, S w → EReal)
  (x : ∀ w : d.Ω, Tray d.g (d.n w.2) (L w.2))

public structure BandCredit (ℓ k : ℝ) (V : Ax d.g → ℝ)
    (P : ℝ → (∀ i, Score (L i)) → Prop) : Prop where
  width : 0 < ℓ
  pos : 0 < k
  meters : ∀ j, 0 ≤ V j
  meter : V 0 = k * ℓ
  small : V 0 ≤ 1
  split (b) : b ∈ Set.Ioc 0 ℓ → ∀ f, P b f →
    ∃ g₁ g₂, P (b/2) g₁ ∧ P (b/2) g₂ ∧ ∀ᶠ i in d.U.f, f i = g₁ i + g₂ i
  witness (b) : b ∈ Set.Ioc 0 ℓ → ∀ f, P b f →
    Witness d H h x f (Function.update V 0 (k * (1 - exp (-b))))

variable {d H h x} {ℓ k a b : ℝ} {V : Ax d.g → ℝ}
  {P : ℝ → (∀ i, Score (L i)) → Prop} {f : ∀ i, Score (L i)}

private lemma BandCredit.credit_base (hh : BandCredit d H h x ℓ k V P)
    (ha : 0 ≤ a) (hb : b ∈ Set.Ioc 0 ℓ) (hf : P b f) :
    ∃ r ≥ b / ℓ * exp (-b) * response V a, Credit d H h x a f r := by
  refine ⟨_, ?_, Credit.single (hh.witness _ hb _ hf)⟩
  have hpos : 0 < V 0 := hh.meter ▸ mul_pos hh.pos hh.width
  have hm : k * (1 - exp (-b)) ∈ Set.Ioc 0 1 := by
    constructor
    · exact mul_pos hh.pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hb.1)))
    · apply le_trans _ hh.small
      rw [hh.meter]
      exact mul_le_mul_of_nonneg_left (by linarith [hb.2, add_one_le_exp (-b)]) hh.pos.le
  rw [response_scale_small V _ _ _ ha hh.meters ⟨hpos,hh.small⟩ hm]
  refine mul_le_mul_of_nonneg_right ?_ (response_nonneg ..)
  rw [hh.meter, mul_div_mul_left _ _ hh.pos.ne', div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hh.width.le
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp b) (exp_pos (-b)).le
  rw [← exp_add, add_neg_cancel, exp_zero] at he
  linarith

private lemma BandCredit.credit_n (hh : BandCredit d H h x ℓ k V P)
    (ha : 0 ≤ a) (hb : b ∈ Set.Ioc 0 ℓ) (hf : P b f) (n : ℕ) :
    ∃ r ≥ b / ℓ * exp (-(b / 2^n)) * response V a, Credit d H h x a f r := by
  induction n generalizing b f with
  | zero => simpa using hh.credit_base ha hb hf
  | succ n ih =>
    obtain ⟨g₁,g₂,h₁,h₂,he⟩ := hh.split _ hb _ hf
    have hb' : b / 2 ∈ Set.Ioc 0 ℓ :=
      ⟨half_pos hb.1, (half_le_self hb.1.le).trans hb.2⟩
    obtain ⟨r₁,hr₁,c₁⟩ := ih hb' h₁
    obtain ⟨r₂,hr₂,c₂⟩ := ih hb' h₂
    refine ⟨_, ?_, (c₁.add c₂).ae (he.mono fun _ hi => hi.symm)⟩
    rw [pow_succ', ← div_div]
    exact le_trans (le_of_eq (by ring)) (add_le_add hr₁ hr₂)

public lemma BandCredit.credit (hh : BandCredit d H h x ℓ k V P)
    (hf : P ℓ f) (ha : 0 ≤ a) {r} (hr : r < response V a) :
    ∃ r' > r, Credit d H h x a f r' := by
  have ht₀ : Tendsto (fun n : ℕ => ℓ / 2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have ht : Tendsto (fun n : ℕ => exp (-(ℓ / 2^n)) * response V a)
      atTop (𝓝 (response V a)) := by
    simpa using ht₀.neg.rexp.mul_const (response V a)
  obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds hr)).exists
  obtain ⟨r', hr', hc⟩ := hh.credit_n ha ⟨hh.width,le_rfl⟩ hf n
  rw [div_self hh.width.ne', one_mul] at hr'
  exact ⟨_, lt_of_lt_of_le hn hr', hc⟩

end OAI.NumberTheory.Langlands.Search
