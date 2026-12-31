module

public import OAI.NumberTheory.Langlands.Search.Tile.Witness
public import OAI.NumberTheory.Langlands.Search.Packing.Mesh
public import OAI.NumberTheory.Langlands.Search.Pool
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Packing certificates

Instantiate the probabilistic packing estimate with two probes, test and
witness. For the spike statistic in both probes, use `signalRead` (scaled sampled
scan). Its variance is exactly T² and its value is forced high on the leaf.
In the witness probe its difference from the scaled exact spike score
has tiny variance, by the pulse lower bound. In the test probe the pulse
upper bound controls the forecast.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open Wald Packing

variable {g n k : ℕ} {L : Type} [CompleteLattice L] [Ranked L]

def costCap (a u : ℝ) := (max |a| |u|)^2

def caps (p : Cfg g n) (z a u ε : ℝ) : Caps where
  t2 := (T g n : ℝ)^2
  z := z
  ε := ε
  v := 1 / (T g n : ℝ)^10
  M := costCap a u
  Λ := p.Λ

def loss (r : Run g n k) (p : Cfg g n) (z a u : ℝ) :=
  (caps p z a u r.ε).loss (Fintype.card r.Leaf) (Fintype.card (Tag g n))

structure Tolerance (g n : ℕ) (a u ε : ℝ) : Prop extends Fine g n where
  mean_pos : 0 < mean g n
  tiny : 2 * (T g n : ℝ)^2 * (1 - sigmaRatio g n) ≤ 1 / (T g n : ℝ)^10
  error (x) : x ∈ Set.Icc a u → forecastRatio g n * x ≤ x + ε

variable [CutOK L]
  {S : Type} [CompleteLattice S] [Ranked S]
  {r : Run g n k} {p : Cfg g n} {z a u : ℝ}
  {H : Score L → Score S}

open _root_.MeasureTheory in
lemma cost_bound {f : Score L} (hf : f.InRange a u) :
    f.pair f ≤ den L * costCap a u := by
  have h : f.L2 := (Score.Bounded.l2 ⟨_, _, hf⟩)
  rw [Score.pair_self_eq_integral, den, ← f.law_real_univ,
    ← smul_eq_mul, ← integral_const]
  apply integral_mono_ae h (integrable_const _)
  filter_upwards [f.ae_mem_iff.mpr hf] with x hx
  exact sq_le_sq' ((neg_le_neg (le_max_left ..)).trans
    ((neg_abs_le a).trans hx.1)) (hx.2.trans ((le_abs_self _).trans (le_max_right ..)))

lemma caps_valid (hc : 0 < p.c) (hr : r.Valid) : (caps p z a u r.ε).Valid where
  ε_pos := hr.quality.ε_pos
  ε_le := hr.quality.ε_lt.le
  Λ_pos := p.Λ_pos hc
  v_pos := div_pos zero_lt_one (pow_pos (T_pos' ..) _)
  v_le := div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast T_pos g n)) (by positivity)

lemma spike_eq (hc : 0 < p.c) (z a u ε : ℝ) :
    (caps p z a u ε).spike = p.Λ * witScale p * high g n z := by
  rw [high_eq p hc, Caps.spike, target, witScale]
  have := p.Λ_pos hc
  have := p.σ_pos hc
  have := T_pos' g n
  dsimp only [caps]
  field_simp

omit [CutOK L] in
lemma wit_var (hc : 0 < p.c) (hd : 0 < den L) (f : Score L)
    (h : f.pair f = den L * p.σ ^ 2) :
    witScale p ^ 2 * (f.pair f / den L) = (T g n : ℝ)^2 := by
  rw [h, witScale]
  have := p.σ_pos hc
  field_simp

namespace Kits
open GSpace.Var

variable {K : Kits g n k} {w : World g n L}
  {c : Query g n L → ℝ → S} {B : Book r}

omit [CutOK L] in
lemma Reading.cov_signal {l : r.Leaf} {b : ℝ} {f : Score L} {D}
    (h : K.Reading w p H c B l b f D) :
    (signalRead D).cov D.extra = K.pulse w B l (K.load p b f) :=
  signalRead_cov _ _ _ h.profile

lemma Tuned.covers [CutOK S] (h : K.Tuned w p)
    {F : Labels g n → Win g n → Score L} (hF : w.G.Fits p F)
    (hc : K.CanRead w p H c)
    (hr : r.Valid) (hz : r.z = z + r.ε) (hau : a ≤ u)
    (ht : Tolerance g n a u r.ε)
    {J : Meter L} {f : Score L} (hf : f.InRange a u) (hJ : J.Above a u f)
    {m} (hm : K.Tickets r m) (B : Book r) :
    Covers (pool g n H F z) (H f) m
      (fun l => fee a u (K.bill w J B l) + 2 * r.ε)
      (loss r p z a u) := by
  let s : Scene (Query g n L) (Tag g n) S := {
    caps := caps p z a u r.ε
    cut := c
    kernel := K.kernel
    shift := fun t q => K.load p (witScale p) (F t.1 t.2) q + K.load p 1 f q
    pool := pool g n H F z
    target := (H f).ge }
  intro t
  refine s.bound (caps_valid h.c_pos hr)
    (h.toOK.separated B (r.valid_sep hr)) B.tag m (fun l => fee a u (K.bill w J B l)) ?_ t
  intro l
  obtain ⟨d,hd⟩ := hc B l 1 f zero_lt_one (Score.Bounded.l2 ⟨_, _, hf⟩)
  obtain ⟨e,he⟩ := hc B l (witScale p) (F (B.labels l) l.shift)
    (witScale_pos _ h.c_pos) (Score.Bounded.l2 ⟨_, _, hF.inRange ..⟩)
  have eq : s.caps.spike + s.caps.ε = (T g n : ℝ)^2 + r.z := by
    change ((T g n : ℝ)^2 + z) + r.ε = _
    rw [add_assoc, hz]
  refine ⟨{
    test := d
    wit := e
    A := signalRead d
    B := signalRead e
    test_ok := ⟨hd.capture, hd.cov, fun _ hx => eq.trans_le (signalRead_spike _ _ hx)⟩
    wit_ok := ⟨he.capture, he.cov, fun _ hx => eq.trans_le (signalRead_spike _ _ hx)⟩
    test_cut := ?_
    wit_cut := ?_
    prob := hd.toBoardLaw.prob h.toOK hm
    common := fun i => (hd.toBoardLaw.query i).trans (he.toBoardLaw.query i).symm
    offset := ?_
    test_var := ?_
    spike_var := hd.toBoardLaw.self h.toOK ht.toFine
    tiny := ?_
    forecast := ?_
  }⟩
  · intro t
    have := hd.high t
    rw [mul_one] at this
    exact this
  · have se : s.caps.spike = p.Λ * witScale p * high g n z :=
      spike_eq h.c_pos z a u r.ε
    rw [se, he.high]
    exact le_iSup₂_of_le (B.labels l) l.shift le_rfl
  · intro i
    rw [cov_comm e.extra, cov_comm d.extra, he.profile, hd.profile]
    rfl
  · rw [hd.variance, one_pow, one_mul, div_le_iff₀ h.world.den_pos, mul_comm]
    exact cost_bound hf
  · rw [cov_sub_left, cov_sub_right, cov_sub_right, he.toBoardLaw.self h.toOK ht.toFine,
      he.variance, wit_var h.c_pos h.world.den_pos _ (hF.moment ..),
      cov_comm e.extra, he.cov_signal]
    refine le_trans ?_ ht.tiny
    linarith only [h.wit_pulse ht.toFine hF B l]
  · rw [hd.cov_signal]
    exact (h.test_pulse B l ht.toFine ht.mean_pos hJ).trans
      (mul_le_mul_of_nonneg_left (ht.error _ (fee_mem hau (K.bill_nonneg ..) (K.bill_le ..)))
        (p.Λ_pos h.c_pos).le)

end Kits
end OAI.NumberTheory.Langlands.Search.Tile
