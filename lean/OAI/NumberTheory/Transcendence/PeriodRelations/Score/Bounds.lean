module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Score.TensorProduct

/-!
# Scored tensor prices

Toward Schanuel, following MH §B7 “Scored tensors and the cold wire”.

This file concludes the cold score API; see names starting
`rate_` (exp units), `fee_` (natural log; for nonzero tensors).
Use genuine scores (`IsScore`: see Basic for constructors).

* Basic: definitions, powers, masks, entries.
* Sectors: exact formula via per-leg types in powers.
  Joint convexity, homogeneity, translation for conic plain H (`Conic`).
* Sum: products, sums, sharp sum inequalities and direct/block sum equality.
* Here: restrictions, contraction, position change paid in communication,
  score shift/mono, face degeneration. For restriction, criterion is kernel
  respects *total* score on tensor support; output score additivity not needed.

## Idea

We give the theory directly on top of plain cold prices (any
`Flat.Profile`), not assuming thermal prices or cold convergence.
Scores can be thought of as a zero-temperature valuation.

A convenient lower-bound witness is a pure mask (multiplier), taking
a lower bound on the score over its support plus plain log-price of
the masked tensor, and normalized for a power. This is convenient for
combining across tensor products. The supremum defines the price.
An upper-bound witness is a decomposition, with each summand priced
using a score *upper* bound on its support, also paying for summing.
Proving compatibility (Basic's ticket bound): take the mask at its
power, decompose the power, multiply by the mask (not raising plain prices),
use sum bound noting score bounds must line up where terms are nonzero.

Decompose into sectors at large powers. These are locally maskable, have
word-constant scores within each sector, and there are only polynomially
many. Thus exact formula. This also permits upper bounds for products
(multiply decompositions), restrictions (apply map to decomposition).

Now get sharp sum upper bound directly by a similar mask argument
in powers (product prices of words are available). Direct lower bound:
in powers with direct-sum inputs, apply direct formula in each sector
to get a power-sum over (sector,word) pairs. Reorder to see that this
dominates the power-sum of priced words; this gives the result after
discarding subexponential overhead.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical

variable {S X Y : Type}

variable {L : Layout Plane X} {M : Layout Plane Y}
variable {T : X → ℂ} {U : Y → ℂ} {s : X → ℝ} {t : Y → ℝ}

/-- Restriction monotonicity (power-bounded operator version). The map
must be bounded for the *plain* price in powers and must respect total
scores. It suffices to check the score inequality on the actual support.
No score additivity needed on the output side. -/
lemma rate_op [Fintype X] [Nonempty X] [Finite Y] [Nonempty Y]
    (hs : IsScore L s) (K : X × Y → ℂ) (he : ∀ y, U y = ∑ x, T x * K (x,y))
    (hst : ∀ x y, T x ≠ 0 → K (x,y) ≠ 0 → t y ≤ s x)
    {v v' : Profile} {c : ℝ} (hc : 0 ≤ c)
    (hK : ∀ n (A : (Fin n → X) → ℂ),
      v'.ρ (M.pow n) (fun y => ∑ x, A x * ∏ i, K (x i, y i)) ≤ v.ρ (L.pow n) A * c ^ n) :
    rate v' M U t ≤ rate v L T s * c := by
  apply rate_le_of_tickets (mul_nonneg (rate_nonneg ..) hc) (Keys L)
  intro n _
  refine ⟨Sector L n, inferInstance,
    fun q y => ∑ x, piece q T x * ∏ i, K (x i,y i), le_rfl, ?_, ?_⟩
  · funext y
    rw [Finset.sum_apply]
    rw [Finset.sum_comm, tpow_apply]
    simp only [he]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_apply, Finset.prod_mul_distrib]
    exact congrArg (· * _) (congrFun (sum_piece L T n) x)
  · intro q
    refine ⟨total s n (sample q), fun y hy => ?_, ?_⟩
    · obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      obtain ⟨hx,hxy⟩ := mul_ne_zero_iff.mp hx
      rw [← total_piece hs hx]
      exact Finset.sum_le_sum fun i hi => hst _ _ (piece_ne hx i)
        (Finset.prod_ne_zero_iff.mp hxy i hi)
    · apply le_trans (mul_le_mul_of_nonneg_right (hK n _) (Real.exp_pos _).le)
      rw [mul_right_comm, mul_pow]
      exact mul_le_mul_of_nonneg_right (piece_le v hs q T) (pow_nonneg hc _)

/-- Local restrictions. -/
lemma rate_kernel (v : Profile) [Fintype X] [Nonempty X] [Finite Y] [Nonempty Y]
    (hs : IsScore L s) {K : X × Y → ℂ} (hp : (L.prod M).Pure K)
    (he : ∀ y, U y = ∑ x, T x * K (x,y))
    (hst : ∀ x y, T x ≠ 0 → K (x,y) ≠ 0 → t y ≤ s x) :
    rate v M U t ≤ rate v L T s := by
  rw [← mul_one (rate v L T s)]
  refine rate_op hs K he hst zero_le_one fun n A => ?_
  rw [one_pow, mul_one]
  refine v.mono (Layout.res_kernel A
    (f := fun z : (Fin n → X) × (Fin n → Y) => ∏ i, K (z.1 i,z.2 i)) (Layout.pure_prod (fun i _ => ?_)))
  exact hp.pull (f := fun z : (Fin n → X) × (Fin n → Y) => (z.1 i,z.2 i)) (fun _ _ _ h => ⟨h.1 i,h.2 i⟩)

variable (v : Profile) [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

lemma rate_pull_mul (hs : IsScore L s)
    {f : Y → X} (hf : M.Local L f) {m : Y → ℂ} (hm : M.Pure m)
    (he : ∀ y, U y = T (f y) * m y)
    (hst : ∀ y, U y ≠ 0 → t y ≤ s (f y)) :
    rate v M U t ≤ rate v L T s := by
  let := Fintype.ofFinite X
  refine rate_kernel v hs (K := fun z => (if z.1 = f z.2 then 1 else 0) * m z.2)
    ((Layout.pure_eq (L.local_fst M) (hf.comp (L.local_snd M))).mul
      (hm.pull (L.local_snd M))) (fun y => by simp [he]) ?_
  intro x y hx h
  simp only [ite_mul, one_mul, zero_mul, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
  obtain ⟨rfl,h⟩ := h
  exact hst y (by rw [he]; exact mul_ne_zero hx h)

lemma rate_pull (hs : IsScore L s) {f : Y → X} (hf : M.Local L f)
    (he : ∀ y, U y = T (f y)) (hst : ∀ y, U y ≠ 0 → t y ≤ s (f y)) :
    rate v M U t ≤ rate v L T s :=
  rate_pull_mul v hs hf (M.pure_const 1) (by simpa using he) hst

lemma rate_mask (L : Layout Plane X) (T s)
    {m : X → ℂ} (hm : L.Pure m) :
    rate v L (T * m) s ≤ rate v L T s := by
  -- Mask preservation doesn't require admissibility
  refine rate_le fun _ ⟨hr,n,hn,N,c,hN,hc,h⟩ =>
    Bid.le ⟨hr,n,hn, tpow m n * N, c, ?_, fun x hx => hc x (right_ne_zero_of_mul hx), ?_⟩
  · exact (Layout.pure_tpi (fun _ : Fin n => hm)).mul hN
  · rw [h]
    congr 2
    funext x
    simp [Finset.prod_mul_distrib, mul_assoc]

omit [Finite X] in
lemma rate_push [Fintype X] {f : X → Y} (hf : L.Local M f) (hs : IsScore L s)
    [DecidableEq Y] (he : ∀ y, U y = ∑ x, T x * (if f x = y then 1 else 0))
    (hst : ∀ x, T x ≠ 0 → t (f x) ≤ s x) :
    rate v M U t ≤ rate v L T s := by
  refine rate_kernel v hs
    (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M)) he ?_
  intro x y hx h
  have hxy : f x = y := by_contra fun hn => h (ite_eq_right hn)
  exact hxy ▸ hst x hx

lemma rate_contract {Z : Type} [Fintype Z] [Nonempty Z]
    {D : Layout Plane Z} {W : Y × Z → ℂ} {u : Y × Z → ℝ}
    (hu : IsScore (M.prod D) u)
    (he : ∀ y, U y = ∑ z, W (y,z))
    (hst : ∀ y z, W (y,z) ≠ 0 → t y ≤ u (y,z)) :
    rate v M U t ≤ rate v (M.prod D) W u := by
  let := Fintype.ofFinite Y
  refine rate_push v (M.local_fst D) hu (fun y => ?_) (fun x => hst x.1 x.2)
  rw [he, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  simp

lemma rate_pull_contract {Z : Type} [Fintype Z] [Nonempty Z] {D : Layout Plane Z}
    (hs : IsScore L s) {f : Y × Z → X} (hf : (M.prod D).Local L f)
    {m : Y × Z → ℂ} (hm : (M.prod D).Pure m)
    (he : ∀ y, U y = ∑ z, T (f (y,z)) * m (y,z))
    (hst : ∀ y z, T (f (y,z)) ≠ 0 → m (y,z) ≠ 0 → t y ≤ s (f (y,z))) :
    rate v M U t ≤ rate v L T s :=
  (rate_contract v (W := fun p => T (f p) * m p) (hs.pull hf) he (fun y z h =>
    hst y z (left_ne_zero_of_mul h) (right_ne_zero_of_mul h))).trans
    (rate_pull_mul v hs hf hm (fun _ => rfl) (fun _ _ => le_rfl))

lemma rate_mono (hs : IsScore L s) {s'}
    (h : ∀ x, T x ≠ 0 → s' x ≤ s x) :
    rate v L T s' ≤ rate v L T s :=
  rate_pull v hs L.local_id (fun _ => rfl) h

lemma rate_congr (hs : IsScore L s) {s'} (hs' : IsScore L s')
    (h : ∀ x, T x ≠ 0 → s x = s' x) :
    rate v L T s = rate v L T s' :=
  le_antisymm (rate_mono v hs' (fun x hx => (h x hx).le))
    (rate_mono v hs (fun x hx => (h x hx).ge))

omit [Finite X] [Nonempty X] in
lemma Bid.shift {v : Profile} {r} (h : Bid v L T s r) (c : ℝ) :
    Bid v L T (fun x => s x + c) (r * Real.exp c) := by
  obtain ⟨hr,n,hn,m,d,hm,hc,he⟩ := h
  refine ⟨mul_nonneg hr (Real.exp_pos _).le,n,hn,m,d + n*c,hm,fun x hx => ?_, ?_⟩
  · simpa [total,Finset.sum_add_distrib] using hc x hx
  · rw [mul_pow, he, mul_assoc, Real.exp_add, Real.exp_nat_mul]

lemma rate_shift (L : Layout Plane X) (T s) (c : ℝ) :
    rate v L T (fun x => s x + c) = rate v L T s * Real.exp c := by
  refine le_antisymm (rate_le (fun r h => ?_)) ((le_div_iff₀ (Real.exp_pos _)).mp
    (rate_le fun r h => (le_div_iff₀ (Real.exp_pos _)).mpr (h.shift c).le))
  exact (div_le_iff₀ (Real.exp_pos _)).mp (by simpa [Real.exp_neg, div_eq_mul_inv]
    using (h.shift (-c)).le)

lemma fee_shift (L : Layout Plane X) (hT : T ≠ 0) (s) (c : ℝ) :
    fee v L T (fun x => s x + c) = fee v L T s + c := by
  rw [fee, rate_shift, Real.log_mul (rate_pos _ _ _ hT).ne' (Real.exp_pos _).ne',
    Real.log_exp, fee]

omit [Finite X] [Nonempty X] in
lemma fee_of_rate_le {v v' : Profile}
    (hne : U ≠ 0) (h : rate v' M U t ≤ rate v L T s) :
    fee v' M U t ≤ fee v L T s :=
  Real.log_le_log (rate_pos _ _ _ hne) h

lemma fee_mono (hs : IsScore L s) {s'}
    (h : ∀ x, T x ≠ 0 → s' x ≤ s x) :
    fee v L T s' ≤ fee v L T s := by
  by_cases hz : T = 0
  · simp [hz]
  exact fee_of_rate_le hz (rate_mono v hs h)

lemma fee_congr (hs : IsScore L s) {s'} (hs' : IsScore L s')
    (h : ∀ x, T x ≠ 0 → s x = s' x) :
    fee v L T s = fee v L T s' :=
  congrArg Real.log (rate_congr v hs hs' h)

lemma fee_const (L : Layout Plane X) (hT : T ≠ 0) (c : ℝ) :
    fee v L T (fun _ => c) = Real.log (v.ρ L T) + c := by
  rw [← fee_plain]
  simpa using fee_shift v L hT 0 c

lemma fee_equiv (e : Y ≃ X) (he : M.Local L e)
    (hU : ∀ y, U y = T (e y)) (ht : ∀ y, t y = s (e y)) :
    fee v M U t = fee v L T s :=
  congrArg Real.log (rate_equiv v e he hU ht)

/-- Keep a face of the tensor support (defined by another score).
This degeneration does not increase price. -/
lemma rate_face (hs : IsScore L s) {d} (hd : IsScore L d)
    (h : ∀ x, T x ≠ 0 → d x ≤ 0)
    {F : X → ℂ} (hF : ∀ x, F x = if d x = 0 then T x else 0) :
    rate v L F s ≤ rate v L T s := by
  rw [rate_le_iff_sector hs (rate_nonneg ..)]
  intro n _ q
  have step (x : Fin n → X) (hx : piece q F x ≠ 0) (i) : d (x i) = 0 :=
    by_contra fun hn => piece_ne hx i (by rw [hF, ite_eq_right hn])
  by_cases hz : piece q F = 0
  · rw [hz, v.zero, zero_mul]; exact pow_nonneg (rate_nonneg ..) _
  obtain ⟨y,hy⟩ : ∃ y, piece q F y ≠ 0 := not_forall.mp (fun e => hz (funext e))
  have hdq : total d n (sample q) = 0 := by
    rw [← total_piece hd hy]
    exact Finset.sum_eq_zero (fun i _ => step y hy i)
  suffices he : piece q F = piece q T by rw [he]; exact piece_le v hs q T
  ext x
  by_cases hall : ∀ i, d (x i) = 0
  · simp [piece, hF, hall]
  have h0 : piece q F x = 0 := by_contra fun hx => hall (step x hx)
  rw [h0]; symm
  by_contra hx
  exact hall fun i => (Finset.sum_eq_zero_iff_of_nonpos
      (fun i _ => h _ (piece_ne hx i))).mp ((total_piece hd hx).trans hdq) i (Finset.mem_univ i)

/-- Read a coefficient by sending a label computed at `a` to `b`.
Score need only be additive in the source layout.
Compare Tensor.TP.send. -/
lemma rate_send {I : Type} [Finite I] [Nonempty I] {a b : Plane}
    (hs : IsScore L s) {g : Y → I} (hg : M.At a g)
    {f : Y × I → X} (hf : (M.prod (Layout.atom b I)).Local L f)
    (he : ∀ y, U y = T (f (y,g y)))
    (hst : ∀ y, U y ≠ 0 → t y ≤ s (f (y,g y))) :
    rate v M U t ≤ rate v L T s * 2 ^ (v.overhead {a,b} * bits I) := by
  let := Fintype.ofFinite I
  let A := Layout.atom b I
  have h0 := IsScore.zero (Layout.wire a b I)
  rw [← v.wire_eq, ← rate_plain, ← rate_mul v _ _ hs h0]
  have hw : (M.prod A).Local (Layout.wire a b I) (fun p => (g p.1,p.2)) :=
    (hg.local_atom.comp (M.local_fst _)).prod (M.local_snd _)
  refine rate_pull_contract v (hs.prod h0) (hf.prod hw) ((M.prod A).pure_const 1) ?_ ?_
  · simp [wire, he]
  · intro y i h _
    obtain ⟨hT,hg⟩ := mul_ne_zero_iff.mp h
    have hi : g y = i := by_contra fun hn => hg (ite_eq_right hn)
    subst i
    simpa using hst y (by rw [he]; exact hT)

lemma rate_move {b : Plane} {s : X × Y → ℝ}
    (hs : IsScore (L.prod (Layout.atom b Y)) s)
    (T : X × Y → ℂ) (a : Plane) :
    rate v (L.prod (Layout.atom a Y)) T s ≤
      rate v (L.prod (Layout.atom b Y)) T s * 2 ^ (v.overhead {a,b} * bits Y) :=
  rate_send v hs (g := Prod.snd) (fun _ _ h => h.2 rfl)
    (f := fun p => (p.1.1,p.2)) (fun _ _ _ h => ⟨h.1.1,h.2⟩)
    (fun _ => rfl) (fun _ _ => le_rfl)

lemma fee_move {v : Profile} (hv : v.Good)
    {b : Plane} {s : X × Y → ℝ}
    (hs : IsScore (L.prod (Layout.atom b Y)) s)
    (T : X × Y → ℂ) (a : Plane) :
    fee v (L.prod (Layout.atom a Y)) T s ≤
      fee v (L.prod (Layout.atom b Y)) T s + dist a b * Real.log (Nat.card Y) := by
  have hn : 0 ≤ Real.log (Nat.card Y) := Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ Nat.card Y from Nat.card_pos))
  by_cases h : T = 0
  · rw [h, fee_zero, fee_zero, zero_add]; positivity
  have he := Real.log_le_log (rate_pos _ _ _ h) (rate_move v hs T a)
  rw [Real.log_mul (rate_pos _ _ _ h).ne' (by positivity), Real.log_rpow (by norm_num),
    bits, mul_assoc, Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne'] at he
  exact he.trans (by unfold fee; gcongr; exact hv a b)

end OAI.NumberTheory.Transcendence.PeriodRelations.Score
