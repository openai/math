module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Session
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Program.ProgramLength
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Pairing

/-!
# Scalar pairing and reading

P4 §91 and §94 (including the outer-mask uniformity).
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open Filter Topology

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
variable {b c : Base S} {s t : Format} {x : Station b s} {y : Station c t}

@[simp] lemma Pad.swap_swap (d : Pad x y) : d.swap.swap = d := by
  cases d; unfold swap; simp

@[simp] lemma Session.swap_swap (g : Session x y) : g.swap.swap = g := by
  cases g; unfold swap; simp

lemma Pad.Ok.swap {d : Pad x y} {bank e} (h : d.Ok bank e) :
    d.swap.Ok bank e :=
  ⟨⟨h.nonneg, h.right, by rw [swap_swap]; exact h.left⟩,
    h.swap_credit, by rw [swap_swap]; exact h.credit⟩

lemma Session.Good.swap {g : Session x y} (h : g.Good) : g.swap.Good :=
  ⟨h.right, h.left, fun n => (h.ok n).swap, h.zero, h.copies', by rw [swap_swap]; exact h.copies⟩

variable [TensorMeasured S]

def measuring (S : Ac.{0}) [Tensor S] [Abel S] [Measured S] [TensorMeasured S] :
    Scale S ℝ :=
  ⟨len S, fun B => len S B = 1, fun _ h => by rw [len_tObj, h, one_mul]⟩


namespace Pad

variable (d : Pad x y) {K L : ℝ}

lemma read_swap (p : Run x) (q : Run y) :
    d.read p q = d.swap.read q p :=
  Program.read_swap ..

lemma read_bound (p : Voice x) (q : Voice y) :
    |d.read p.run q.run| ≤ d.size := by
  rw [abs_of_nonneg (show 0 ≤ d.read p.run q.run from (len S).nonneg _)]
  exact Program.read_le (σ := measuring S) _ _ p.sound.battery q.sound.battery _

lemma bracket_swap (p : Chord x) (q : Chord y) :
    d.bracket K L p q = d.swap.bracket L K q p := by
  unfold bracket
  rw [d.read_swap, d.read_swap, d.read_swap, d.read_swap]
  ring

end Pad

-- Four-cost absolute error budget
private def four (k l a b c d : ℝ) :=
  l * (k * (a-b) - k * (c-d))

private lemma four_bound {k l r a b c d : ℝ}
    (hk : 0 ≤ k) (hl : 0 ≤ l) (ha : |a| ≤ r) (hb : |b| ≤ r)
    (hc : |c| ≤ r) (hd : |d| ≤ r) : |four k l a b c d| ≤ 4 * k * l * r := by
  rw [four, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hk, abs_of_nonneg hl]
  have h : |a-b-(c-d)| ≤ 4*r := by
    rw [abs_le] at ha hb hc hd ⊢
    constructor <;> linarith
  calc
    _ ≤ l * (k * (4*r)) := by gcongr
    _ = _ := by ring

private lemma four_diff {k l r a b c d a' b' c' d' : ℝ}
    (hk : 0 ≤ k) (hl : 0 ≤ l) (ha : |a-a'| ≤ r) (hb : |b-b'| ≤ r)
    (hc : |c-c'| ≤ r) (hd : |d-d'| ≤ r) :
    |four k l a b c d - four k l a' b' c' d'| ≤ 4 * k * l * r := by
  rw [show four k l a b c d - four k l a' b' c' d' =
    four k l (a-a') (b-b') (c-c') (d-d') by unfold four; ring]
  exact four_bound hk hl ha hb hc hd

namespace Session

variable {g : Session x y} {χ : b.cat → ℝ} {ψ : c.cat → ℝ}
  {K L M r : ℝ} {p : Chord x} {q : Chord y}

lemma bracket_bound (hp : p.Valid g χ K) (hq : q.Valid g.swap ψ L) (n : ℕ) :
    |(g.pad n).bracket K L p q| ≤ 4 * K * L * (g.pad n).size :=
  four_bound hp.nonneg hq.nonneg (Pad.read_bound ..) (Pad.read_bound ..)
    (Pad.read_bound ..) (Pad.read_bound ..)

lemma Result.swap (h : g.Result χ ψ r) : g.swap.Result ψ χ r := by
  obtain ⟨K,L,p,q,hp,hq,t⟩ := h
  refine ⟨L,K,q,p,hq, by rw [swap_swap]; exact hp, ?_⟩
  exact t.congr (fun n => Pad.bracket_swap ..)


lemma Good.cauchy_bound (h : g.Good) (w : Works s t M)
    (hp : p.Valid g χ K) (hq : q.Valid g.swap ψ L) {m n : ℕ} (le : m ≤ n) :
    |(g.pad m).bracket K L p q - (g.pad n).bracket K L p q| ≤
      4 * K * L * M * (g.err m + g.err n) := by
  have cost (u : Voice x) (v : Voice y)
      (hu : ∀ i, (g.pad i).Tracks u.run (g.err i))
      (hv : ∀ i, (g.pad i).swap.Tracks v.run (g.err i)) :
      |(g.pad m).read u.run v.run - (g.pad n).read u.run v.run| ≤
        M * (g.err m + g.err n) :=
    (w.2 h.left h.right).copies _ _ _ _ u.sound v.sound
      (h.ok m).toDuplex (hu m) (hv m)
      (h.ok n).toDuplex (hu n) (hv n) (h.copies m n le)
  rw [mul_assoc _ M]
  exact four_diff hp.nonneg hq.nonneg (cost _ _ hp.plus hq.plus) (cost _ _ hp.minus hq.plus)
    (cost _ _ hp.plus hq.minus) (cost _ _ hp.minus hq.minus)

lemma Good.sample_bracket (h : g.Good) (w : Works s t M)
    (hp : p.Valid g χ K) (hq : q.Valid g.swap ψ L)
    {n : ℕ} {u} (hu : (g.pad n).Partial u (g.err n)) :
    |q.sample x L u χ - (g.pad n).bracket K L p q| ≤ 4 * K * L * M * g.err n := by
  have cost (v : Voice x) (z : Voice y)
      (hv : ∀ i, (g.pad i).Tracks v.run (g.err i))
      (hz : ∀ i, (g.pad i).swap.Tracks z.run (g.err i)) :
      |v.charge (z.low x u) - (g.pad n).read v.run z.run| ≤ M * g.err n :=
    (w.2 h.left h.right).playback _ _ _ z.sound v.sound (h.ok n).toDuplex
      (hv n) (hz n) hu
  rw [Chord.sample, hp.price, hp.price, mul_assoc _ M]
  exact four_diff hp.nonneg hq.nonneg (cost _ _ hp.plus hq.plus) (cost _ _ hp.minus hq.plus)
    (cost _ _ hp.plus hq.minus) (cost _ _ hp.minus hq.minus)

section
variable [QuantAPI] (h : g.Good)
include h

lemma Good.bracket_converges (hp : p.Valid g χ K) (hq : q.Valid g.swap ψ L) :
    ∃ r, Tendsto (fun n => (g.pad n).bracket K L p q) atTop (𝓝 r) := by
  obtain ⟨m,w⟩ := QuantAPI.bound s t
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε he
  have e : ∀ᶠ n in atTop, 4 * K * L * m * g.err n < ε / 2 :=
    (h.zero.const_mul _).eventually (gt_mem_nhds (by rw [mul_zero]; positivity))
  obtain ⟨i,hi⟩ := eventually_atTop.mp e
  refine ⟨i, fun n le => ?_⟩
  rw [dist_comm, Real.dist_eq]
  refine (h.cauchy_bound w hp hq le).trans_lt ?_
  rw [mul_add]
  exact (add_lt_add (hi i le_rfl) (hi n le)).trans_eq (add_halves ε)


lemma Good.bracket_iff (hp : p.Valid g χ K) (hq : q.Valid g.swap ψ L)
    (u : ∀ n, (g.pad n).Req) (hu : ∀ n, (g.pad n).Partial (u n) (g.err n)) :
    Tendsto (fun n => (g.pad n).bracket K L p q) atTop (𝓝 r) ↔
    Tendsto (fun n => q.sample x L (u n) χ) atTop (𝓝 r) := by
  obtain ⟨m,w⟩ := QuantAPI.bound s t
  have d : Tendsto (fun n => dist (q.sample x L (u n) χ) ((g.pad n).bracket K L p q))
      atTop (𝓝 0) := by
    have z := h.zero.const_mul (4 * K * L * m)
    rw [mul_zero] at z
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => by rw [Real.dist_eq]; exact h.sample_bracket w hp hq (hu n)) z
  exact ⟨fun t => t.congr_dist (d.congr (fun n => dist_comm ..)), fun t => t.congr_dist d⟩

lemma Good.changeLeft (hp : p.Valid g χ K) (hq : q.Valid g.swap ψ L)
    {p' : Chord x} {K' : ℝ} (hp' : p'.Valid g χ K') :
    Tendsto (fun n => (g.pad n).bracket K L p q) atTop (𝓝 r) ↔
    Tendsto (fun n => (g.pad n).bracket K' L p' q) atTop (𝓝 r) := by
  choose u hu using h.requests
  exact (h.bracket_iff hp hq u hu).trans (h.bracket_iff hp' hq u hu).symm


lemma Good.bracket_result (hp : p.Valid g χ K) (hq : q.Valid g.swap ψ L)
    (e : g.Result χ ψ r) :
    Tendsto (fun n => (g.pad n).bracket K L p q) atTop (𝓝 r) := by
  obtain ⟨k,l,p',q',hp',hq',t⟩ := e
  have hp'' : p.Valid g.swap.swap χ K := by rw [swap_swap]; exact hp
  have t' := (h.changeLeft hp' hq' hp).mp t
  have t'' := (h.swap.changeLeft hq' hp'' hq (r := r)).mp
    (t'.congr (fun n => Pad.bracket_swap ..))
  exact t''.congr (fun n => (Pad.bracket_swap ..).symm)

lemma Good.pair_result (hp : p.Valid g χ K) (hq : q.Valid g.swap ψ L) :
    g.Result χ ψ (g.pair χ ψ) := by
  obtain ⟨r,t⟩ := h.bracket_converges hp hq
  have e : ∃ r, g.Result χ ψ r := ⟨r,K,L,p,q,hp,hq,t⟩
  rw [pair, dite_eq_left e]
  exact e.choose_spec

lemma Good.bracket_pair (hp : p.Valid g χ K) (hq : q.Valid g.swap ψ L) :
    Tendsto (fun n => (g.pad n).bracket K L p q) atTop (𝓝 (g.pair χ ψ)) :=
  h.bracket_result hp hq (h.pair_result hp hq)

lemma Good.unique (e : g.Result χ ψ r) : r = g.pair χ ψ := by
  obtain ⟨_,_,_,_,hp,hq,t⟩ := e
  exact tendsto_nhds_unique t (h.bracket_pair hp hq)


/-- No need for cost hypotheses on a symmetry: the default value
on inputs without valid chords is symmetric too. -/
lemma Good.pair_swap (χ : b.cat → ℝ) (ψ : c.cat → ℝ) :
    g.pair χ ψ = g.swap.pair ψ χ := by
  by_cases e : ∃ r, g.Result χ ψ r
  · obtain ⟨r,e⟩ := e
    exact (h.unique e).symm.trans (h.swap.unique e.swap)
  · have e' : ¬ ∃ r, g.swap.Result ψ χ r := by
      rintro ⟨r,hr⟩
      have d := hr.swap
      rw [swap_swap] at d
      exact e ⟨r, d⟩
    rw [pair, dite_eq_right e, pair, dite_eq_right e']

lemma Good.error (w : Works s t M) (hp : p.Valid g χ K) (hq : q.Valid g.swap ψ L) (n) :
    |(g.pad n).bracket K L p q - g.pair χ ψ| ≤ 4 * K * L * M * g.err n := by
  have z := (h.zero.const_add (g.err n)).const_mul (4 * K * L * M)
  rw [add_zero] at z
  refine le_of_tendsto_of_tendsto
    ((h.bracket_pair hp hq).const_sub ((g.pad n).bracket K L p q)).abs z ?_
  exact (eventually_ge_atTop n).mono (fun _ => h.cauchy_bound w hp hq)


lemma Good.bound (hx : Quotes g.bank x χ K) (hy : Quotes g.bank y ψ L) {C : ℝ}
    (hC : ∀ᶠ n in atTop, (g.pad n).size ≤ C) :
    |g.pair χ ψ| ≤ 4 * K * L * C := by
  obtain ⟨p,hp⟩ := h.chord hx
  obtain ⟨q,hq⟩ := h.swap.chord hy
  have a := hp.nonneg
  have b := hq.nonneg
  refine le_of_tendsto ((h.bracket_pair hp hq).abs) ?_
  exact hC.mono (fun n cn => (bracket_bound hp hq n).trans (by gcongr))

/-- Listening only needs the programs in the *second* variable. -/
theorem Good.sample (hx : Quotes g.bank x χ K) (hq : q.Valid g.swap ψ L)
    (u : ∀ n, (g.pad n).Req) (hu : ∀ n, (g.pad n).Partial (u n) (g.err n)) :
    Tendsto (fun n => q.sample x L (u n) χ) atTop (𝓝 (g.pair χ ψ)) := by
  obtain ⟨p,hp⟩ := h.chord hx
  exact (h.bracket_iff hp hq u hu).mp (h.bracket_pair hp hq)


/-- Uniform error at each level. -/
theorem Good.sample_error (w : Works s t M)
    (hx : Quotes g.bank x χ K) (hq : q.Valid g.swap ψ L)
    {n} {u} (hu : (g.pad n).Partial u (g.err n)) :
    |q.sample x L u χ - g.pair χ ψ| ≤ 8 * K * L * M * g.err n := by
  obtain ⟨p,hp⟩ := h.chord hx
  refine (abs_sub_le _ ((g.pad n).bracket K L p q) _).trans ?_
  exact (add_le_add (h.sample_bracket w hp hq hu) (h.error w hp hq n)).trans_eq (by ring)

/-- Additivity, requiring quotes only for the charges used. -/
lemma Good.add_left {χ' : b.cat → ℝ} {K' K'' : ℝ}
    (hx : Quotes g.bank x χ K) (hx' : Quotes g.bank x χ' K')
    (hx'' : Quotes g.bank x (χ+χ') K'') (hy : Quotes g.bank y ψ L) :
    g.pair (χ+χ') ψ = g.pair χ ψ + g.pair χ' ψ := by
  obtain ⟨q,hq⟩ := h.swap.chord hy
  choose u hu using h.requests
  refine tendsto_nhds_unique (h.sample hx'' hq u hu)
    (((h.sample hx hq u hu).add (h.sample hx' hq u hu)).congr ?_)
  intro n
  simp only [Chord.sample, Pi.add_apply]
  ring

lemma Good.smul_left {K' : ℝ} (r : ℝ)
    (hx : Quotes g.bank x χ K) (hx' : Quotes g.bank x (r • χ) K')
    (hy : Quotes g.bank y ψ L) :
    g.pair (r • χ) ψ = r * g.pair χ ψ := by
  obtain ⟨q,hq⟩ := h.swap.chord hy
  choose u hu using h.requests
  refine tendsto_nhds_unique (h.sample hx' hq u hu)
    (((h.sample hx hq u hu).const_mul r).congr ?_)
  intro n
  simp only [Chord.sample, Pi.smul_apply, smul_eq_mul]
  ring

end
end Session
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
