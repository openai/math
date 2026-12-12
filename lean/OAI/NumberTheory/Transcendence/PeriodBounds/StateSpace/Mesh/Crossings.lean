
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.CarryBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Comb
import OAI.NumberTheory.Transcendence.Schanuel.PhaseTest.GridEntropy
import OAI.NumberTheory.Transcendence.Schanuel.GridAction.Boundary

/-!
# Crossings after a small displacement

For the rotation estimates. Compare two random points in physical
space: the first a fair label (represented by its coordinates);
the second close to it in the root-mean-square **over the wires**,
off a tiny exceptional set.

This gives an expected ℓ¹ bound on the change in block indices,
restricted off the same exceptional set. (Each-coordinate block
boundaries have small probability.) This implies:

* crossing estimate;
* by `PhaseTest.H_int`, an entropy bound.

Handle exceptional contributions to entropy separately with
`H_option`.

See also IteratedPeriods.MaskedTailBounds (exact identity in a more
specific situation; again using PhaseTest) and CarryBound (`drifter`,
`hail_bound`: pointwise bounded drift modulo wrap).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Pool
open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.MixedTate.Interpolation ThermalShift Filter Circuit StateSpace

variable {I Ω M : Type} [Fintype I]

section

variable [Finite M]

/-- Pay for an occasional message by probability and alphabet,
including the entropy of whether we had to send it. -/
lemma H_option (μ : Law Ω) (p : Ω → Prop) [DecidablePred p] (m : Ω → M) :
    μ.H (fun ω => if p ω then some (m ω) else none) ≤
      mist (μ.prob p) (width M) := by
  let f ω := if p ω then some (m ω) else none
  let b ω := decide (p ω)
  have hb : μ.H b = Real.binEntropy (μ.prob p) := by
    simp [Law.H, GridAction.ent_bool, Law.weight_map, b]
  calc
    _ ≤ μ.H (f ⊔ᵣ b) := Law.H_mono .fst
    _ ≤ _ := by
      rw [Law.H_pair, hb]
      refine le_trans ?_ (mist_charge (Law.prob_nonneg ..) (Law.prob_le_one ..) (width_nonneg M))
      apply add_le_add_left
      rw [Law.prob_eq, ← Law.avg_mul_const]
      apply Law.CE_le_avg
      intro ω _
      split
      · rename_i h
        let := Fintype.ofFinite M
        have : Nonempty M := ⟨m ω⟩
        refine ⟨Finset.univ.map ⟨some, fun _ _ e => Option.some.inj e⟩, ?_, ?_⟩
        · rw [Finset.card_map, Finset.card_univ, one_mul, width, Nat.card_eq_fintype_card,
            Real.exp_log (by positivity)]
        · intro z _ e
          simp [f, (decide_eq_decide.mp e).mpr h]
          exact ⟨m z, rfl⟩
      · rename_i h
        exact ⟨{none}, by simp, fun z _ e => by simp [f, (decide_eq_decide.mp e).not.mpr h]⟩

open Real in
private lemma ints (μ : Law Ω)
    (p : Ω → Prop) [DecidablePred p]
    (m : Ω → M)
    (f z : Ω → I → ℤ)
    (good : ∀ ω, ¬ p ω → f ω = z ω)
    (send : ∀ ω τ, m ω = m τ → f ω = f τ)
    {s A : ℝ} (hs : 0 < s)
    (hz : ∑ i, μ.avg (fun ω => |(z ω i : ℝ)|) ≤ A * Nat.card I * s)
    (hp : μ.prob p ≤ s)
    (hc : mist (μ.prob p) (width M) ≤ √s) :
    (∑ i, μ.prob (fun ω => f ω i ≠ 0)) ≤ (A + 1) * Nat.card I * s ∧
      μ.H f ≤ Nat.card I * ((A + 3) * √s) := by
  constructor
  · calc
      _ ≤ ∑ i, (μ.avg (fun ω => |(z ω i : ℝ)|) + μ.prob p) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Law.prob_eq, Law.prob_eq, ← Law.avg_add]
        apply Law.avg_mono
        intro ω _
        split
        · rename_i hf
          split
          · exact le_add_of_nonneg_left (abs_nonneg _)
          · rename_i h
            rw [add_zero, ← good _ h]
            exact_mod_cast Int.one_le_abs hf
        · split <;> positivity
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Nat.card_eq_fintype_card]
        linear_combination hz + (Nat.card I:ℝ) * hp
  · let t := (√s)⁻¹
    have ht : 0 < t := by unfold t; positivity
    have hlog : log (1 + 2 / (exp t - 1)) ≤ 2 * √s := by
      have h : t ≤ exp t - 1 := le_sub_iff_add_le.mpr (add_one_le_exp t)
      have : 0 < exp t - 1 := ht.trans_le h
      refine (log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [add_sub_cancel_left, ← div_inv_eq_mul]
      gcongr
    refine (μ.H_pi_le f).trans ?_
    calc
      _ ≤ ∑ i, (3 * √s + t * μ.avg (fun ω => |(z ω i : ℝ)|)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        let y ω := if p ω then some (m ω) else none
        refine le_trans (le_trans (Law.H_mono ?_) (μ.H_pair_le (fun ω => z ω i) y)) ?_
        · intro ω _ τ _ e
          dsimp only
          simp only [Law.pair_apply, Prod.mk.injEq, y] at e
          split_ifs at e
          · rw [send ω τ (Option.some.inj e.2)]
          · cases e.2
          · cases e.2
          · rename_i h g
            rw [good _ h, good _ g]
            exact e.1
        · refine (add_le_add (PhaseTest.H_int _ _ ht) ((H_option _ p m).trans hc)).trans ?_
          linear_combination hlog
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← Finset.mul_sum]
        have : t * s = √s := by unfold t; field_simp; rw [sq_sqrt hs.le]
        linear_combination t * hz + (A * Nat.card I) * this

end

variable [Digit]

open Comb

section
variable {J : Region} {k : ℤ}

lemma ratio_cut (lo : J.lo ≤ k) (hi : k ≤ J.hi) (x : Word J) :
    x.xy / tick k = ((Word.split (J.cut k) x).1).frac + ((headWord k x).val:ℝ) := by
  rw [← Word.split_xy (J.cut k), add_div, headWord, Word.xy_eq, Word.xy,
      Region.low_hi, Region.high_lo, show max _ _ = k from by omega]
  have := tick_pos k
  field_simp

lemma floor_cut (lo : J.lo ≤ k) (hi : k ≤ J.hi) (x : Word J) :
    ⌊x.xy / tick k⌋ = ((headWord k x).val:ℤ) := by
  rw [ratio_cut lo hi, Int.floor_add_natCast, Int.floor_eq_zero_iff.mpr (DigitRing.frac_mem _), zero_add]

private lemma peril {s : ℝ} (hs : 0 < s)
    (lo : J.lo ≤ k) (hi : k ≤ J.hi)
    (size : tick J.lo ≤ tick k * s) :
    (unif _).prob (fun x : Word J => nip s (x.xy / tick k)) ≤ 4 * s := by
  let b := (J.low k).len
  let Q : ℝ := Digit.val ^ b
  have hQ : 0 < Q := by have := Digit.prime.pos; unfold Q; positivity
  let r := ⌊s * Q⌋₊ + 1
  let f := fun x : Word J => (Word.split (J.cut k) x).1
  have hf : Fair f := (fair _).then fair_fst
  refine le_trans (b := (unif _).prob (fun x => DigitRing.nearEdge b r (f x))) (Law.prob_mono _ ?_) ?_
  swap
  · rw [hf.prob]
    refine (DigitRing.edge_prob le_rfl _).trans ((div_le_iff₀ hQ).mpr ?_)
    have h := tick_window hi
    have : 1 ≤ s * Q := by
      apply le_of_mul_le_mul_left _ (tick_pos k)
      rw [mul_one, ← mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_right size hQ.le)
    have : (r:ℝ) ≤ s * Q + 1 := by
      simp only [r, Nat.cast_add, Nat.cast_one]
      gcongr
      exact Nat.floor_le (by positivity)
    linarith
  · intro x _
    contrapose
    intro h
    have hr : s * Q < (r:ℝ) := by
      simpa only [r, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (s * Q)
    unfold DigitRing.nearEdge at h
    dsimp only at h
    rw [Nat.mod_eq_of_lt (ZMod.val_lt _)] at h
    push Not at h
    have a : s < (f x).frac :=
      (lt_div_iff₀ hQ).mpr (hr.trans_le (by exact_mod_cast h.1))
    have a' : (f x).frac < 1 - s := by
      apply (div_lt_iff₀ hQ).mpr
      rw [sub_mul, one_mul, lt_sub_iff_add_lt]
      refine lt_of_le_of_lt (add_le_add le_rfl hr.le) ?_
      change _ + (r:ℝ) < (Digit.val:ℝ)^b
      exact_mod_cast h.2
    rw [nip, floor_cut lo hi, ratio_cut lo hi, Int.cast_natCast]
    push Not
    constructor <;> linarith

end

omit [Digit] in
private lemma away {x y s : ℝ} (ok : ¬nip s x) (d : |x - y| ≤ s) : ⌊x⌋ = ⌊y⌋ := by
  unfold nip at ok
  push Not at ok
  exact (Int.floor_eq_iff.mpr (by rw [abs_le] at d; constructor <;> linarith)).symm

omit [Digit] in
private lemma bill {s x y : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    [Decidable (nip s x)] :
    |(⌊x⌋:ℝ) - ⌊y⌋| ≤ (if nip s x then (1:ℝ) else 0) + 2 / s * |x - y| := by
  have g : |(⌊x⌋:ℝ) - ⌊y⌋| ≤ 1 + |x - y| := by
    rw [abs_le]
    constructor
    · linarith [Int.floor_le y, Int.lt_floor_add_one x, neg_le_abs (x-y)]
    · linarith [Int.floor_le x, Int.lt_floor_add_one y, le_abs_self (x-y)]
  split
  · refine g.trans ?_
    exact add_le_add le_rfl (le_mul_of_one_le_left (abs_nonneg _) ((le_div_iff₀ hs).mpr (by linarith)))
  · rename_i hb
    by_cases d : |x-y| ≤ s
    · rw [away hb d, sub_self, abs_zero]
      positivity
    · refine g.trans ?_
      rw [zero_add, div_mul_eq_mul_div, le_div_iff₀ hs]
      linear_combination (not_le.mp d).le + |x-y| * hs'

omit [Digit] in
lemma sum_rss (x y : I → ℝ) {u : ℝ} (h : rss x y ≤ √(Nat.card I) * u) :
    ∑ i, |x i - y i| ≤ Nat.card I * u := by
  calc
    _ ≤ √(Nat.card I) * rss x y := by
      simpa [rss, Nat.card_eq_fintype_card] using Real.sum_mul_le_sqrt_mul_sqrt
        Finset.univ (fun _ => 1) (fun i => |x i - y i|)
    _ ≤ √(Nat.card I) * (√(Nat.card I) * u) := by gcongr
    _ = _ := by rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]

omit [Digit] in lemma rss_symm (x y : I → ℝ) : rss x y = rss y x := by
  simp_rw [rss, sub_sq_comm (x _)]

variable {n : ℕ}

omit [Fintype I] in
lemma through_blocks (k : ℤ)
    (lo : -(n:ℤ) ≤ k) (hi : k ≤ n) (x : box I n) (i : I) :
    blocks k x.xy i = (ZMod.val (through k x i) : ℤ) :=
  floor_cut (J := Region.radius n) lo hi _

/-- Scale conditions. Displacement scale is c * s² times
the block scale. -/
structure Rooms (n : ℕ) (k : ℤ) (s : ℝ) : Prop where
  lo : -(n:ℤ) ≤ k
  hi : k ≤ n
  pos : 0 < s
  small : s ≤ 1
  mesh : tick (-(n:ℤ)) ≤ tick k * s

private lemma Rooms.edge {μ : Law Ω} {k : ℤ} {s : ℝ} (r : Rooms n k s)
    (x : Ω → box I n) (hx : μ.map x = unif _) (i : I) :
    μ.prob (fun ω => nip s ((x ω).xy i / tick k)) ≤ 4 * s := by
  let bad := fun a : Word (Region.radius n) => nip s (a.xy / tick k)
  change μ.prob (fun ω => bad (x ω i)) ≤ _
  rw [← μ.prob_map x (fun a => bad (a i)), hx]
  exact ((fair_eval (fun _ => Word (Region.radius n)) i).prob bad).trans_le
    (peril r.pos r.lo r.hi r.mesh)

def risk (c : ℝ) : ℝ := 4 + 2 * c + 1
def news (c s : ℝ) : ℝ := (4 + 2 * c + 3) * √s

/-- Expected crossing count and entropy bound. `m`: possible exceptional
packet, e.g. pair of labels. -/
theorem crossings {μ : Law Ω} [Finite M]
    (x : Ω → box I n) (y : Ω → I → ℝ) (hx : μ.map x = unif _)
    (m : Ω → M) (hm : ∀ ω τ, m ω = m τ → x ω = x τ ∧ y ω = y τ)
    {k : ℤ} {c s : ℝ} (r : Rooms n k s) (hc : 0 ≤ c)
    (p : Ω → Prop) (hp : μ.prob p ≤ s) (hmist : mist (μ.prob p) (width M) ≤ √s)
    (near : ∀ ω, ¬ p ω →
      rss (x ω).xy (y ω) ≤ √(Nat.card I) * (c * s^2 * tick k)) :
    ∑ i, μ.prob (fun ω => blocks k (x ω).xy i ≠ blocks k (y ω) i) ≤
      risk c * Nat.card I * s ∧
    μ.H (fun ω => blocks k (x ω).xy - blocks k (y ω)) ≤ Nat.card I * news c s := by
  classical
  let f ω := blocks k (x ω).xy - blocks k (y ω)
  let z ω := if p ω then 0 else f ω
  suffices hz : ∑ i, μ.avg (fun ω => |(z ω i : ℝ)|) ≤ (4+2*c) * Nat.card I * s by
    simpa [f, sub_ne_zero, news, risk] using ints μ p m f z
      (fun _ h => (ite_eq_right h).symm) (fun ω τ h => by unfold f; rw [(hm ω τ h).1, (hm ω τ h).2]) r.pos hz hp hmist
  have sk := tick_pos k
  have sp := r.pos
  let mark ω i : ℝ := if nip s ((x ω).xy i / tick k) then 1 else 0
  rw [← μ.avg_sum _ (fun ω i => |(z ω i : ℝ)|)]
  calc
    _ ≤ μ.avg (fun ω => (∑ i, mark ω i) + 2*c * Nat.card I * s) := by
      apply μ.avg_mono
      intro ω _
      unfold z
      split
      · simpa using add_nonneg (Finset.sum_nonneg
          (fun i _ => show 0 ≤ mark ω i by unfold mark; split <;> positivity))
          (show 0 ≤ 2*c * Nat.card I * s by positivity)
      · rename_i h
        calc
          _ ≤ ∑ i, (mark ω i + 2/s * (|(x ω).xy i - y ω i| / tick k)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            unfold f
            rw [Pi.sub_apply, Int.cast_sub, ← abs_of_pos sk, ← abs_div, sub_div]
            exact bill sp r.small
          _ ≤ _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
            apply add_le_add le_rfl
            calc
              _ ≤ 2/s * ((Nat.card I * (c * s^2 * tick k)) / tick k) := by
                gcongr
                exact sum_rss _ _ (near ω h)
              _ = _ := by field_simp
    _ ≤ _ := by
      rw [Law.avg_add, Law.avg_const, Law.avg_sum]
      have a (i : I) : μ.avg (fun ω => mark ω i) ≤ 4 * s := r.edge x hx i
      refine (add_le_add (Finset.sum_le_sum (fun i _ => a i)) le_rfl).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card]
      exact le_of_eq (by ring)

/-- Same cutting threshold, isolating both event probabilities.
Here we apply Markov directly with **second** powers, to get
especially the stronger coarse-label spike decay. -/
theorem Rooms.cut {μ : Law Ω} {k : ℤ} {s : ℝ} (r : Rooms n k s)
    (x : Ω → box I n) (y : Ω → I → ℝ) (hx : μ.map x = unif _)
    (p : Ω → Prop) (hp : μ.prob p ≤ s^2)
    (near : ∀ ω, ¬ p ω →
      rss (x ω).xy (y ω) ≤ √(Nat.card I) * (2 * s^2 * tick k)) :
    Cut k s μ (fun ω => (x ω).xy) y := by
  classical
  have sk := tick_pos k
  have sp := r.pos
  refine ⟨?_, r.edge x hx, ?_⟩
  · intro ω j h
    by_contra! hn
    refine h (away hn.1 ?_)
    rw [← sub_div, abs_div, abs_of_pos sk, div_le_iff₀' sk]
    exact hn.2

  let b := (tick k * s)^2
  have bp : 0 < b := by unfold b; positivity
  let f (ω) (j) := if p ω then b else ((x ω).xy j - y ω j)^2
  apply le_of_mul_le_mul_right _ bp
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ j, μ.avg (fun ω => f ω j) := by
      refine Finset.sum_le_sum fun j _ => μ.prob_markov _ (fun w _ => ?_) _ ?_
      · unfold f
        split <;> positivity
      · intro w _ h
        unfold f
        split
        · exact le_rfl
        · exact sq_le_sq.mpr (by rwa [abs_of_pos (by positivity : 0 < tick k * s)])
    _ ≤ Nat.card I * (4 * s^2) * b + μ.prob p * (Nat.card I * b) := by
      rw [← μ.avg_sum _ f, Law.prob_eq, ← μ.avg_mul_const,
        ← μ.avg_const (Nat.card I * (4 * s^2) * b), ← μ.avg_add]
      apply μ.avg_mono
      intro w _
      by_cases h : p w
      · simp only [f, ite_eq_left h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Nat.card_eq_fintype_card, one_mul]
        exact le_add_of_nonneg_left (by positivity)
      · simp only [f, ite_eq_right h, zero_mul, add_zero]
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (near w h) 2
        rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)] at h2
        exact h2.trans_eq (by unfold b; ring)
    _ ≤ _ := by linear_combination (Nat.card I * b) * hp

end OAI.NumberTheory.Transcendence.PeriodBounds.Pool
