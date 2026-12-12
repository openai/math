module

public import OAI.NumberTheory.Transcendence.Curves.RCost.Charts
public import OAI.NumberTheory.Transcendence.Arith.Geometry.Clip
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Budget
import OAI.NumberTheory.Transcendence.CurvePeriods.RootI
import OAI.NumberTheory.Transcendence.MatrixApprox.Tensor
import OAI.NumberTheory.Transcendence.Shared.Rank
import OAI.NumberTheory.Transcendence.Curves.Cover.Different

/-!
# Supply: the low-height matrix construction

Products in near-full-rank charts, replacing identity connections by low-height
approximations up to low rank (clipped partial inverses in the charts).

The arithmetic matrices admit scalar parameters; coefficients are Gaussian
rationals, but for evaluating heights we work locally.

* `Cheap`: height wrapper for arithmetic representation as a polynomial
  family. Includes `lift_cost`, turning small Gaussian entries (one
  denominator) into a common budget at all places.
* `Run`: main invariant. The matrix we're approximating is always
  a pinned composite `V*F*U`; when gluing two of these, we want the
  intermediate pinning to cancel: we insert a cheap connector `B` so
  `U*B*V` approximates identity (the `Patch` condition).
* `patch`: find the connector. Apply Gaussian clipping to the
  cheap pair matrix `V*U`; cancel U and V with little rank loss.
* `Network`: all data needed along the tape. The trimmed step after a
  station or after other trims pins on the input side with U, output side
  with V adapted to *the center where trimming happens*. The U-chart
  is center-independent. The resulting pinned step is cheap directly
  (`crude_trim`); a similar argument handles the station. We allow
  empty trim chains and all jet lengths including zero.
* `Regime`: parameters and asymptotics. For a fixed tape, we use a
  bounded number of patches; choose rank losses first, then allow any
  fixed exponential rate in the height bounds.
* `Bundle`: chosen sections realizing the chart estimates. Supplies
  the network, with controlled external pins once changed to sheet
  coordinates. To reverse the final comparison also patch at the ends;
  this direction does not require estimates in sheet coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost
namespace Supply
open MatrixApprox Arith
open Real (exp log exp_add exp_pos exp_le_exp)
open scoped Kronecker

variable {I J K M : Type} {h k : ℝ}

abbrev Parameters := ℕ → ℂ
abbrev Family (I J : Type) := Parameters → Matrix I J ℂ

def Cheap (h : ℝ) (f : Family I J) : Prop :=
  ∃ a, LowHeight a h ∧ ∀ p, a.map (MvPolynomial.eval₂Hom (algebraMap qbar ℂ) p) = f p

section Gaussian
open RootI

private theorem norm_oriented {q : qbar} {z : ℂ}
    (hq : ∀ σ : qbar →+* ℂ, Good σ → σ q = z)
    (σ : qbar →+* ℂ) : ‖σ q‖ = ‖z‖ := by
  by_cases hσ : Good σ
  · rw [hq σ hσ]
  · rw [← hq _ (good_conj hσ)]
    simp

private theorem lift_gaussian {z : ℂ} (hz : z ∈ gaussian) (hn : ‖z‖ ≤ exp h) :
    ∃ q : qbar, (∀ σ : qbar →+* ℂ, Good σ → σ q = z) ∧
      ∀ v : Emb qbar, v.abv q ≤ exp (v.arch h) := by
  obtain ⟨a,b,rfl⟩ := mem_gaussian.mp hz
  let q : qbar := a + b * QI
  have hq : ∀ σ : qbar →+* ℂ, Good σ → σ q = a + b * Complex.I := by
    intro σ hσ
    unfold Good at hσ
    simp [q, hσ]
  refine ⟨q, hq, fun v => ?_⟩
  by_cases h : v.base = none
  · rw [Emb.arch, ite_eq_left h]
    rcases v with ⟨p,σ⟩
    change p = none at h
    subst p
    exact (norm_oriented hq σ).le.trans hn
  · rw [Emb.arch, ite_eq_right h, Real.exp_zero]
    have hI : v.abv QI ≤ 1 := by
      rw [← sq_le_one_iff₀ (v.abv.nonneg _), ← map_pow, QI_sq, v.abv.map_neg, map_one]
    have na := v.isNonarchimedean h
    have hb (z : ℤ) : v.abv z ≤ 1 :=
      na.apply_intCast_le_one (by rw [map_zero, map_one]; norm_num) (map_one _) v.abv.map_neg
    refine (na _ _).trans (max_le (hb a) ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_right (v.abv.nonneg _) hI).trans (hb b)

private theorem lift_cost {d : ℕ} (hd : CostDen h d) :
    ∃ H : Emb qbar → ℝ, Emb.Budget H (2*h) ∧
      ∀ z : ℂ, Cost h d z → ∃ q : qbar, (∀ σ : qbar →+* ℂ, Good σ → σ q = z) ∧
        ∀ v, v.abv q ≤ exp (H v) := by
  rw [two_mul]
  have hn (v : Emb qbar) : v.abv d ≤ exp (v.arch (h+h)) := by
    have hd' := hd.le.trans (exp_le_exp.mpr (le_add_of_nonneg_right hd.nonneg))
    simpa using v.abv_intCast_le (z := d) (a := h+h) (by simpa)
  refine ⟨_, (Emb.Budget.arch (add_nonneg hd.nonneg hd.nonneg)).sub_log hn, fun z hz => ?_⟩
  have hdz : ‖(d:ℂ) * z‖ ≤ exp (h+h) := by
    rw [norm_mul, Complex.norm_natCast, exp_add]
    exact mul_le_mul hd.le hz.norm (norm_nonneg _) (exp_pos _).le
  obtain ⟨q,hq,hq'⟩ := lift_gaussian hz.clear hdz
  refine ⟨q/d, ?_, fun v => v.abv_div_le (hq' v) d⟩

  intro σ hσ
  rw [map_div₀, map_natCast, hq σ hσ, mul_div_cancel_left₀ _ (by exact_mod_cast hd.pos.ne')]

end Gaussian

private theorem adelic_sum_le (v : Emb qbar) [Fintype K] (hk : Fintype.card K ≤ exp k)
    {f : K → completedAt v.base} (hf : ∀ i, ‖f i‖ ≤ exp h) :
    ‖∑ i, f i‖ ≤ exp (h + v.arch k) := by
  rw [Emb.arch]
  split
  · rw [add_comm, exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (exp_pos h).le)
    simpa using norm_sum_le_of_le Finset.univ (fun i _ => hf i)
  · next hne =>
    rw [add_zero]
    have := completedAt.isUltrametricDist hne
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (exp_pos _).le (fun i _ => hf i)

section Cheap

variable {f : Family I J}

theorem Cheap.mono (hf : Cheap h f) (hle : h ≤ k) : Cheap k f := by
  obtain ⟨a, ⟨⟨H,hH,c,h₁,h₂⟩,hs⟩,ha⟩ := hf
  exact ⟨a, ⟨⟨H,hH,c.trans hle,h₁,h₂⟩,hs⟩,ha⟩

private theorem cheap_iff : Cheap h f ↔
    ∃ (a : Matrix I J (MvPolynomial ℕ qbar)) (H : Emb qbar → ℝ), Emb.Budget H h ∧
      (∀ (v : Emb qbar) (p : ℕ → completedAt v.base), (∀ i, ‖p i‖ ≤ 1) →
        MatSmall (H v) (a.map (MvPolynomial.eval₂Hom v.cHom p))) ∧
      ∀ σ : qbar →+* ℂ, RootI.Good σ →
        ∀ p, a.map (MvPolynomial.eval₂Hom σ p) = f p := by
  constructor
  · rintro ⟨a, ⟨⟨H,hH,c,h₁,h₂⟩,hs⟩,ha⟩
    refine ⟨a, H, ⟨hH,h₁,c⟩, h₂, fun σ hσ p => (hs σ ?_ p).trans (ha p)⟩
    intro i hi
    have : i = RootI.QI := Subtype.ext hi
    rw [this]; exact hσ
  · rintro ⟨a,H,hH,h₂,hs⟩
    have ha := hs _ RootI.good_algebraMap
    exact ⟨a, ⟨⟨H,hH.light,hH.mean_le,hH.nonneg,h₂⟩,
      fun σ hσ p => (hs σ (hσ RootI.QI rfl) p).trans (ha p).symm⟩,ha⟩

theorem Cheap.mul [Fintype J] {h' : ℝ} {g : Family J K}
    (hf : Cheap h f) (hg : Cheap h' g)
    (hk : 0 ≤ k) (hj : Fintype.card J ≤ exp k) :
    Cheap (h+h'+k) (fun p => f p * g p) := by
  rw [cheap_iff] at hf hg ⊢
  obtain ⟨a,H,hH,ha,ha'⟩ := hf
  obtain ⟨b,L,hL,hb,hb'⟩ := hg
  refine ⟨a*b, _, (hH.add hL).add (Emb.Budget.arch hk), ?_, ?_⟩
  · intro v p hp i l
    rw [Matrix.map_mul, Matrix.mul_apply]
    exact adelic_sum_le v hj (fun j => norm_mul_le_exp (ha _ _ hp i j) (hb _ _ hp j l))
  · intro σ hσ p
    rw [Matrix.map_mul, ha' _ hσ p, hb' _ hσ p]

open MvPolynomial in
theorem Cheap.poly [Fintype K] (g : K → Matrix I J ℂ)
    {d : ℕ} (hd : CostDen h d) (hg : ∀ r i j, Cost h d (g r i j))
    (hk : 0 ≤ k) (hK : Fintype.card K ≤ exp k) (n : ℕ) (e : K → ℕ) :
    Cheap (2*h+k) (fun p => ∑ r, p n ^ e r • g r) := by
  obtain ⟨H,hH,h⟩ := lift_cost hd
  choose q hq hq' using fun r i j => h _ (hg r i j)
  refine cheap_iff.mpr ⟨Matrix.of fun i j => ∑ r, X n ^ e r * C (q r i j),
    _, hH.add (Emb.Budget.arch hk), ?_, ?_⟩

  · intro v p hp i j
    rw [Matrix.map_apply, Matrix.of_apply, map_sum]
    refine adelic_sum_le v hK (fun r => ?_)
    rw [map_mul, map_pow, eval₂Hom_X', eval₂Hom_C, norm_mul, norm_pow, Emb.norm_cHom]
    exact le_trans (mul_le_of_le_one_left (v.abv.nonneg _)
      (pow_le_one₀ (norm_nonneg _) (hp _))) (hq' r i j v)
  · intro σ hσ p
    ext i j
    simp [Matrix.sum_apply, hq _ _ _ σ hσ]

theorem Crude.cheap {T : Matrix I J ℂ} (hT : Crude h T) :
    Cheap (2*h) (fun _ => T) := by
  obtain ⟨d,hd,hT⟩ := hT
  simpa using Cheap.poly (fun _ : Unit => T) hd (fun _ => hT)
    (le_refl 0) (by simp) 0 (fun _ => 0)

end Cheap

variable {r ℓ ρ : ℝ}

abbrev Sq (I : Type) := Matrix I I ℂ

/-- Approximate connector V→U inside the matrix product.
The cost unit `ℓ` is chosen large enough to absorb a clipping cost. -/
structure Patch (M : Type) [Fintype I] [Fintype M] [DecidableEq I] [DecidableEq M]
    (r ℓ : ℝ) (U V : Sq I) : Prop where
  nonneg : 0 ≤ ℓ
  dim : Fintype.card (I × M) ≤ exp ℓ
  connector : ∃ B : Sq I, Cheap ℓ (fun _ => amp M B) ∧
    LowRank r (1 - amp M U * amp M B * amp M V)

/-- Arithmetic representation up to small rank, relative to supplied input and output
charts (memory amplifications already applied). Budgets proportional to `w`. -/
def Run [Fintype I] [Fintype J]
    (r ℓ w : ℝ) (V : Sq I) (U : Sq J) (F : Family I J) : Prop :=
  ∃ G : Family I J, Cheap (w * (3*ℓ)) G ∧
    ∀ p, LowRank (w*r) (V * F p * U - G p)

private theorem via [Fintype J] {a b : ℝ} {X Y Z : Matrix I J ℂ}
    (h : LowRank a (X-Y)) (h' : LowRank b (Y-Z)) : LowRank (a+b) (X-Z) := by
  simpa only [sub_add_sub_cancel] using h.add h'

namespace Run

variable [Fintype I] [Fintype J] {V : Sq I} {U : Sq J}

theorem leaf {F : Family I J} (hr : 0 ≤ r)
    (hc : Cheap h (fun p => V * F p * U)) (hh : h ≤ 3*ℓ) :
    Run r ℓ 1 V U F := by
  unfold Run
  rw [one_mul, one_mul]
  exact ⟨_, hc.mono hh, fun _ => by rw [sub_self]; exact LowRank.zero.mono hr⟩

theorem mul [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]
    {w w' : ℝ} {A B : Sq K}
    {F : Family I (K × M)} {G : Family (K × M) J}
    (hf : Run r ℓ w V (amp M A) F)
    (hg : Run r ℓ w' (amp M B) U G)
    (hp : Patch M r ℓ A B) :
    Run r ℓ (w+w'+1) V U (fun p => F p * G p) := by
  obtain ⟨f,hf,ef⟩ := hf
  obtain ⟨g,hg,eg⟩ := hg
  obtain ⟨c,hc,ec⟩ := hp.connector
  have h := (hf.mul hc hp.nonneg hp.dim).mul hg hp.nonneg hp.dim
  refine ⟨_, h.mono (le_of_eq (by ring)), fun p => ?_⟩

  rw [show (w+w'+1)*r = r+(w*r+w'*r) by ring]
  have x := (ef p).mul_right (amp M c)
  rw [Matrix.sub_mul] at x
  refine via ?_ (x.mul_sub_mul (eg p))
  have y := (ec.mul_left (V * F p)).mul_right (G p * U)
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul] at y
  simpa only [Matrix.mul_assoc] using y

end Run

theorem reverse {N : Type}
    [Fintype I] [Fintype M] [Fintype J] [Fintype N]
    [DecidableEq I] [DecidableEq M] [DecidableEq J] [DecidableEq N]
    {A V : Sq I} {U B : Sq J}
    (hl : Patch M r ℓ A V) (hr : Patch N r ℓ U B)
    {X Y : Matrix (I × M) (J × N) ℂ} {s : ℝ}
    (h : LowRank s (amp M V * X * amp N U - Y)) :
    ∃ P : Sq I, ∃ Q : Sq J, LowRank (r+r+s) (X - amp M P * Y * amp N Q) := by
  obtain ⟨C,_,hl⟩ := hl.connector
  obtain ⟨D,_,hr⟩ := hr.connector
  refine ⟨A*C, D*B, ?_⟩
  have h' := (h.mul_left (amp M (A*C))).mul_right (amp N (D*B))
  rw [Matrix.mul_sub, Matrix.sub_mul] at h'
  refine via ?_ h'
  have x := hl.mul_right X
  rw [Matrix.sub_mul, Matrix.one_mul] at x
  rw [amp_mul, amp_mul]
  simpa only [Matrix.mul_one, Matrix.mul_assoc] using x.mul_sub_mul hr

/-! ## Connector clipping

All uses of `k` below share the convention from Charts: it covers input height,
jet length and the effect of displacement on the jet. At each connector we
spend a larger allowance, with a factor 1/ρ from clipping. -/

def allowance (k ρ : ℝ) := 3000 * k / ρ

structure SafeCost (k ρ : ℝ) : Prop where
  one : 1 ≤ k
  pos : 0 < ρ
  small : ρ < 1

namespace SafeCost
variable (hc : SafeCost k ρ)
include hc

theorem nonneg : 0 ≤ k := zero_le_one.trans hc.one

theorem buffer : 12*k ≤ allowance k ρ := by
  unfold allowance
  rw [le_div_iff₀ hc.pos]
  exact le_trans (mul_le_of_le_one_right (mul_nonneg (by norm_num) hc.nonneg) hc.small.le)
    (mul_le_mul_of_nonneg_right (by norm_num) hc.nonneg)

private theorem clip_cost (x : ℝ) (hx₀ : 0 ≤ x) (hx : x ≤ exp (3*k)) :
    2 * (100 * (6*k + log (x+1) + 1) / ρ) ≤ allowance k ρ := by
  have h : log (x+1) ≤ 3*k+1 := by
    have hy : 1 ≤ exp (3*k) := Real.one_le_exp (mul_nonneg (by norm_num) hc.nonneg)
    rw [Real.log_le_iff_le_exp (by positivity), exp_add]
    exact (add_le_add hx hy).trans (by
      rw [← mul_one (exp (3*k)), ← mul_add, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (exp_pos _).le)
  rw [allowance, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [h,hc.one]) hc.pos.le

end SafeCost

section Clipping

variable [Fintype I] [DecidableEq I]
variable [Fintype M] [DecidableEq M]

omit [DecidableEq I] in
private theorem sandwich_rank {U V : Sq I}
    (hu : (1-ρ)*Fintype.card I ≤ (U.rank:ℝ))
    (hv : (1-2*ρ)*Fintype.card I ≤ (V.rank:ℝ))
    (E : Sq I) (h : LowRank (ρ*Fintype.card I) (V*E*U)) :
    LowRank (4*ρ*Fintype.card I) E := by
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr (Matrix.rank_add_rank_le_rank_mul_add_card V E)
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr (Matrix.rank_add_rank_le_rank_mul_add_card (V*E) U)
  push_cast at h₁ h₂
  unfold LowRank at *
  linarith only [hu,hv,h,h₁,h₂]

variable [Clip.{0,0}]

theorem patch (hc : SafeCost k ρ)
    (hi : Fintype.card I ≤ exp (3*k)) (hm : Fintype.card M ≤ exp k)
    (hr : 4 * ρ * Fintype.card I * Fintype.card M ≤ r)
    {U V : Sq I}
    (hu : (1-ρ)*Fintype.card I ≤ (U.rank:ℝ))
    (hv : (1-2*ρ)*Fintype.card I ≤ (V.rank:ℝ))
    (h : Crude (6*k) (V*U)) :
    Patch M r (allowance k ρ) U V := by

  refine ⟨by linarith only [hc.buffer, hc.nonneg], ?_, ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    refine (mul_le_mul hi hm (Nat.cast_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    linarith only [hc.buffer, hc.nonneg]

  obtain ⟨d,hd,h⟩ := h
  obtain ⟨B,D,hB,hD,hD',hBD,he,_⟩ := Clip.inverse (V*U) (6*k)
    (fun i j => (h i j).norm) d hd.pos hd.le (fun i j => (h i j).clear)
    ρ hc.pos hc.small.le
  have ht : ((V*U).rank:ℝ) ≤ Fintype.card I :=
    Nat.cast_le.mpr (Matrix.rank_le_card_width _)
  refine ⟨B, ?_, ?_⟩
  · have c : Crude (100 * (6*k + log ((V*U).rank + 1) + 1) / ρ) B :=
      ⟨D, ⟨hD,hD'⟩, fun i j => ⟨hBD i j,hB i j⟩⟩
    exact (c.amp' M).cheap.mono (hc.clip_cost _ (Nat.cast_nonneg _) (ht.trans hi))
  · have low : LowRank (4*ρ*Fintype.card I) (1-U*B*V) := by
      apply sandwich_rank hu hv
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
      unfold LowRank
      simpa only [Matrix.mul_assoc] using he.trans (mul_le_mul_of_nonneg_left ht hc.pos.le)
    rw [← amp_mul, ← amp_mul, ← amp_one (M := M), ← amp_sub]
    exact (low.kronecker (LowRank.width _)).mono hr

end Clipping

/-! ## Arithmetic representation of a tape

Isolate data at individual interface spaces and costs for crossing one step
or trimming one pair of spaces. -/

section Tape
open MumfordTate.L
open scoped PowerSeries

variable {T N : ℕ → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
variable [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]

structure Network (t : Tape ℂ) (m s : ℕ) (a r ℓ : ℝ)
    (U : ∀ i j : ℕ, Sq (Fin (t.len m j) × T i))
    (V : ∀ i j : ℕ, ℂ → Sq (Fin (t.len m j) × T i))
    (f : Parameters → Steps T N ℂ⟦X⟧) : Prop where
  one : 1 ≤ a
  nonneg : 0 ≤ r
  centers {i j} : i < s → j < t.depth → Center a (t.center i j)
  patch {i j z} : i ≤ s → j ≤ t.depth → Center a z →
    Patch (N i) r ℓ (U i j) (V i j z)
  trim {i j j' z} : i ≤ s → j ≤ t.depth → j' ≤ t.depth → Center a z →
    Run r ℓ 1 (amp (N i) (V i j z)) (amp (N i) (U i j'))
      (fun _ => amp _ (amp _ (trim _ _ z)))
  cusp {i} : i < s →
    Run r ℓ 1 (amp (N (i+1)) (V (i+1) t.depth 0)) (amp (N i) (U i 0))
      (fun p => layout (conv _ _ (f p i)))

def budget (t : Tape ℂ) (i : ℕ) := (1 : ℝ) + i * (2*t.depth+4)

namespace Network

variable {t : Tape ℂ} {m s : ℕ} {a : ℝ}
    {U : ∀ i j : ℕ, Sq (Fin (t.len m j) × T i)}
    {V : ∀ i j : ℕ, ℂ → Sq (Fin (t.len m j) × T i)}
    {f : Parameters → Steps T N ℂ⟦X⟧}
    (g : Network t m s a r ℓ U V f) {i j : ℕ} {z : ℂ}

include g

theorem ident (hi : i ≤ s) (hz : Center a z) :
    Run r ℓ 1 (amp (N i) (V i 0 z)) (amp (N i) (U i 0)) (fun _ => 1) := by
  simpa only [trim_self, amp_one] using g.trim hi (Nat.zero_le _) (Nat.zero_le _) hz

theorem shifts (hi : i < s) (hj : j ≤ t.depth) (hz : Center a z) :
    Run r ℓ (2*j+1) (amp (N (i+1)) (V (i+1) 0 z)) (amp (N (i+1)) (U (i+1) j))
      (fun _ => amp _ (amp _ (t.shifts m i j))) := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_add, Tape.shifts, amp_one]
    exact g.ident hi hz
  | succ j ih =>
    have hc := g.centers hi hj
    have hj' : j ≤ t.depth := Nat.le_of_succ_le hj

    simp only [Tape.shifts, amp_mul]
    rw [show 2*(j.succ:ℝ)+1 = (2*j+1)+1+1 by push_cast; ring]
    exact (ih hj').mul (g.trim hi hj' hj hc) (g.patch hi hj' hc)

theorem sandwich (hi : i < s) (hz : Center a z) :
    Run r ℓ (2*t.depth+1+1+1)
      (amp (N (i+1)) (V (i+1) 0 z)) (amp (N i) (U i 0))
      (fun p => layout (t.sandwich m i (f p i))) := by
  simp only [layout_sandwich]
  exact (g.shifts hi le_rfl hz).mul (g.cusp hi) (g.patch hi le_rfl (Center.zero g.one))

theorem gate (hi : i ≤ s) (hz : Center a z) :
    Run r ℓ (budget t i) (amp (N i) (V i 0 z)) (amp (N 0) (U 0 0))
      (fun p => t.gate m i (f p)) := by
  induction i with
  | zero =>
    simp only [Tape.gate_zero, budget, Nat.cast_zero, zero_mul, add_zero]
    exact g.ident hi hz
  | succ i ih =>
    have hi' := Nat.le_of_succ_le hi
    simp only [Tape.gate_succ]
    rw [show budget t (i+1) = (2*t.depth+1+1+1) + budget t i + 1 by
      unfold budget; push_cast; ring]
    exact (g.sandwich hi hz).mul (ih hi') (g.patch hi' (Nat.zero_le _) hz)

end Network
end Tape

section Endpoint
open MumfordTate.L
open scoped PowerSeries

variable {L : Line ℚ} {A : Cover L} {S : Type} [Fintype S] [DecidableEq S]
    {P N : ℕ → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]
    {x : ℂ} {F : A.Frame S} {e : S ≃ A.Fiber (algebraMap ℚ ℂ) x}
    {t : Tape ℂ} {m s D : ℕ} {a R : ℝ}
    {U : ∀ i j : ℕ, Sq (State S P (t.len m j) i)}
    {V : ∀ i j : ℕ, ℂ → Sq (State S P (t.len m j) i)}
    {f : Fin D → Steps (Slots S P) N ℚ⟦X⟧}

theorem Network.finish
    (g : Network t m s a r ℓ U V (stations f))
    (hx : Center a x)
    (hu : MatSmall h (physical F e m * U 0 0))
    (hv : ∃ W, V s 0 x = W * physical F e m ∧ MatSmall h W)
    (hh : budget t s * (3*ℓ) ≤ h)
    (hr : (2 + budget t s) * r ≤ R) :
    ∃ b, GoodCmp F e t m s R h f b ∧ LowHeight b h := by
  obtain ⟨G,hG,hc⟩ := g.gate le_rfl hx
  obtain ⟨b,hb,hb'⟩ := hG.mono hh
  obtain ⟨W,hW,hW'⟩ := hv
  refine ⟨b, fun p => ?_, hb⟩
  rw [hb']

  rw [add_mul, two_mul] at hr
  refine ⟨⟨_, _, W, hu, hW, hW', ?_⟩, ?_⟩
  · rw [← neg_sub]
    exact (hc p).neg.mono ((le_add_of_nonneg_left (add_nonneg g.nonneg g.nonneg)).trans hr)
  · obtain ⟨P',Q,h⟩ := reverse (g.patch le_rfl (Nat.zero_le _) hx)
      (g.patch (Nat.zero_le _) (Nat.zero_le _) hx) (hc p)
    exact ⟨Q,P',h.mono hr⟩

end Endpoint

end Supply
end RCost
end OAI.NumberTheory.Transcendence.Curves

namespace OAI.NumberTheory.Transcendence.Curves.RCost.Supply
open MumfordTate.L MatrixApprox
open Real (exp exp_add exp_pos exp_le_exp)
open scoped PowerSeries

variable {L : Line ℚ} {t : Tape ℂ} {x : ℂ} {s m : ℕ}

/-! ## Choice of parameters

* `a`: fixed center budget
* `k`: common log-scale bound (various inputs)
* `r`: common rank budget per connector

Here assume `k` covers a times every tape jet length. `r` is determined by
`ρ` and a dimension bound.
-/

def stretch (t : Tape ℂ) : ℝ :=
  ((Finset.range (t.depth+1)).sup (t.len 1) : ℕ)

theorem len_le {j : ℕ} (hj : j ≤ t.depth) : t.len m j ≤ stretch t * m := by
  have e : t.len m j = t.len 1 j * m := by cases j <;> simp
  rw [e, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Finset.le_sup (f := t.len 1) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))
    (Nat.cast_nonneg _)

theorem stretch_one (t : Tape ℂ) : 1 ≤ stretch t := by
  simpa using len_le (m := 1) (Nat.zero_le t.depth)

theorem budget_one (t : Tape ℂ) (s : ℕ) : 1 ≤ budget t s :=
  le_add_of_nonneg_right (by positivity)

structure Regime (L : Line ℚ) (x : ℂ) (t : Tape ℂ) (s m : ℕ)
    (a δ ρ h k c : ℝ) : Prop extends SafeCost k ρ where
  center : Center a x
  safe : Safe L a x
  centers {i j} : i < s → j < t.depth → Center a (t.center i j)
  rank : (2+budget t s) * (4*ρ*stretch t) ≤ δ
  cover : h ≤ k
  length {j} : j ≤ t.depth → t.len m j * a ≤ k
  cost : budget t s * (3*allowance k ρ) ≤ c
  weight : L.d.natDegree ≤ ρ * m

open Filter in
theorem choose_regime
    (hx : GQ x) (hx' : L.d.eval₂ (algebraMap ℚ ℂ) x ≠ 0)
    (ht : ∀ i, i < s → ∀ j < t.depth, GQ (t.center i j))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
    ∀ H : ℝ, 1 ≤ H → ∃ C : ℝ, 1 ≤ C ∧
    ∀ᶠ m : ℕ in atTop,
      ∃ a k, Regime L x t s m a δ ρ (H*m) k (C*m) := by
  have ec : ∀ᶠ a in atTop, ∀ i : Fin s, ∀ j : Fin t.depth, Center a (t.center i j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_center (ht _ i.isLt _ j.isLt)
  obtain ⟨a,hx,hs,ht⟩ := ((eventually_center hx).and ((eventually_safe hx').and ec)).exists
  have hB := lt_of_lt_of_le zero_lt_one (budget_one t s)
  have hS := lt_of_lt_of_le zero_lt_one (stretch_one t)
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between
    (show 0 < min 1 (δ / ((2+budget t s)*4*stretch t)) by positivity)
  obtain ⟨hρ₁,hρ₂⟩ := lt_min_iff.mp hρ'
  refine ⟨ρ,hρ,hρ₁.le,fun H hH => ?_⟩

  let K := max H (stretch t * a)
  refine ⟨max 1 (budget t s * (3*allowance K ρ)), le_max_left .., ?_⟩
  have hm : Tendsto (fun m : ℕ => ρ*m) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hρ
  filter_upwards [eventually_ge_atTop 1, hm.eventually (eventually_ge_atTop (L.d.natDegree:ℝ))]
    with m hm hw
  have hcost : SafeCost (K*m) ρ :=
    ⟨one_le_mul_of_one_le_of_one_le (hH.trans (le_max_left ..)) (by exact_mod_cast hm),hρ,hρ₁⟩
  have common (u v : ℝ) (hle : u ≤ v) : u*m ≤ v*m :=
    mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
  refine ⟨a, K*m, hcost, hx,hs,(fun hi hj => ht ⟨_,hi⟩ ⟨_,hj⟩), ?_,
    common _ _ (le_max_left ..), ?_, ?_, hw⟩
  · exact le_trans (le_of_eq (by ac_rfl)) ((le_div_iff₀ (by positivity)).mp hρ₂.le)
  · intro j hj
    apply le_trans _ (common _ _ (le_max_right ..))
    rw [mul_right_comm (stretch t)]
    exact mul_le_mul_of_nonneg_right (len_le hj) (zero_le_one.trans hx.one)
  · refine le_trans ?_ (common _ _ (le_max_right ..))
    unfold allowance
    exact le_of_eq (by ring)

/-! ## Construction using chosen arrays of short sections -/

variable {A : Cover L} {S : Type} [Fintype S]
    {P N : ℕ → Type} [∀ i, Fintype (P i)] [∀ i, Fintype (N i)]
    {a δ ρ h k c B : ℝ} {D d : ℕ}
    {pr du : ∀ i, (P i → A) → Prop}
    {F : A.Frame S}
    {f : Fin D → Steps (Slots S P) N ℚ⟦X⟧}

theorem card_s (F : A.Frame S) : Fintype.card S = A.deg :=
  (Module.finrank_eq_card_basis F.toBasis).symm

local notation "Z" => fun i j => State S P (t.len m j) i

theorem card_Z (F : A.Frame S) (i j : ℕ) :
    Fintype.card ((Z) i j) = t.len m j * A.deg * Fintype.card (P i) := by
  simp [State, card_s F, mul_assoc]

structure Bundle (regime : Regime L x t s m a δ ρ h k c)
    (input : Bounds F t m s ρ h B f d pr du) where
  u : ∀ i j, (Z) i j → P i → A
  v : ∀ i j, (Z) i j → P i → A
  prim {i j} : i ≤ s → j ≤ t.depth →
    Spans ρ h (t.len m j) (u i j) ∧ ∀ w, pr i (u i j w)
  dual {i j} : i ≤ s → j ≤ t.depth →
    Spans ρ h (t.len m j) (v i j) ∧ ∀ w, du i (v i j w)

theorem bundle_exists (g : Regime L x t s m a δ ρ h k c)
    (b : Bounds F t m s ρ h B f d pr du) : Nonempty (Bundle g b) := by
  choose! u hu using fun i j hi hj =>
    (b.primal i j hi hj).spans g.pos.le g.small (card_Z F i j)
  choose! v hv using fun i j hi hj =>
    (b.dual i j hi hj).spans g.pos.le g.small (card_Z F i j)
  exact ⟨⟨u,v,fun hi hj => hu _ _ hi hj,fun hi hj => hv _ _ hi hj⟩⟩

def loss (ρ : ℝ) (t : Tape ℂ) (B : ℝ) := 4*ρ*stretch t * B

namespace Bundle

section
variable (b : Bounds F t m s ρ h B f d pr du)
include b

theorem den : CostDen h d := ⟨b.den_pos,b.den_le⟩

theorem nonneg : 0 ≤ B :=
  le_trans (by positivity) (b.sizeB 0 (Nat.zero_le s))

variable (g : Regime L x t s m a δ ρ h k c)
include g

theorem loss_nonneg : 0 ≤ loss ρ t B :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) g.pos.le)
    (zero_le_one.trans (stretch_one _))) (nonneg b)

theorem card_cost {i j : ℕ} (hi : i ≤ s) (hj : j ≤ t.depth) :
    Fintype.card ((Z) i j) ≤ exp (3*k) := by
  have hj' : t.len m j ≤ exp k := le_trans
    (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) g.center.one) (g.length hj))
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp k))
  rw [card_Z F, Nat.cast_mul, Nat.cast_mul, show 3*k = k+k+k by ring, exp_add, exp_add]
  have hle := exp_le_exp.mpr g.cover
  exact mul_le_mul (mul_le_mul hj' (b.sizeA.trans hle) (by positivity) (exp_pos _).le)
    ((b.sizeP _ hi).trans hle) (by positivity) (by positivity)

theorem card_loss {i j : ℕ} (hi : i ≤ s) (hj : j ≤ t.depth) :
    4*ρ*Fintype.card ((Z) i j)*Fintype.card (N i) ≤ loss ρ t B := by
  have hpos := g.pos
  have ht := stretch_one t
  apply le_trans _ (mul_le_mul_of_nonneg_left (b.sizeB _ hi)
    (show 0 ≤ 4*ρ*stretch t by positivity))
  rw [card_Z F, Nat.cast_mul, Nat.cast_mul]
  simp only [← mul_assoc]
  rw [mul_assoc (4*ρ) (stretch t) (m:ℝ)]
  gcongr
  exact len_le hj

end

variable {g : Regime L x t s m a δ ρ h k c}
    {b : Bounds F t m s ρ h B f d pr du} (p : Bundle g b)
    {i j j' : ℕ} {z : ℂ}

def U (i j : ℕ) : Sq ((Z) i j) := source F _ (p.u i j)

variable [DecidableEq S] [∀ i, DecidableEq (P i)]

def V (i j : ℕ) (z : ℂ) : Sq ((Z) i j) := target F _ z (p.v i j)

include p

theorem high (hi : i ≤ s) (hj : j ≤ t.depth) (z : ℂ) :
    (1-2*ρ)*Fintype.card ((Z) i j) ≤ ((p.V i j z).rank:ℝ) := by
  by_cases hn : t.len m j = 0
  · conv_lhs => rw [card_Z F, hn, zero_mul, zero_mul, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _

  have hm : m ≤ t.len m j := by
    cases j with
    | zero => exact le_rfl
    | succ j =>
      apply Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      rw [Tape.len_succ]
      exact dvd_mul_left _ _
  rw [show 1-2*ρ = 1-ρ-ρ by ring, sub_mul (1-ρ), sub_le_iff_le_add]
  apply le_trans (rank_target F (p.dual hi hj).1 F.wt_le z)
  apply add_le_add le_rfl
  rw [card_Z F, Nat.cast_mul, Nat.cast_mul, mul_assoc (t.len m j : ℝ),
    ← mul_assoc, Fintype.card_prod, card_s F, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right
    (g.weight.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) g.pos.le))
    (by positivity)

variable [Cover.SpectralKit]

theorem crossing (hi : i ≤ s) (hj : j ≤ t.depth) (hj' : j' ≤ t.depth) (hz : Center a z) :
    Crude (6*k) (p.V i j z * amp (S × P i) (trim (t.len m j) (t.len m j') z) * p.U i j') :=
  crude_trim F (p.dual hi hj).1 (p.prim hi hj').1 hz
    ((den b).mono g.cover) g.cover (g.length hj) (g.length hj')
    ((b.sizeP _ hi).trans (exp_le_exp.mpr g.cover)) (b.sizeA.trans (exp_le_exp.mpr g.cover))
    (fun l w => b.trace hi ((p.dual hi hj).2 l) ((p.prim hi hj').2 w))
    (fun l => Fin.pos l.1)

variable [∀ i, DecidableEq (N i)]

theorem trimming (hi : i ≤ s) (hj : j ≤ t.depth) (hj' : j' ≤ t.depth) (hz : Center a z) :
    Run (loss ρ t B) (allowance k ρ) 1
      (amp (N i) (p.V i j z)) (amp (N i) (p.U i j'))
      (fun _ => amp _ (amp _ (trim _ _ z))) := by
  refine Run.leaf (h := 2*(6*k)) (loss_nonneg b g) ?_ ?_
  · simp only [← amp_mul]
    exact ((p.crossing hi hj hj' hz).amp' _).cheap
  · linarith only [g.buffer, g.one]

omit [Cover.SpectralKit] in
theorem cusp (hi : i < s) :
    Run (loss ρ t B) (allowance k ρ) 1
      (amp (N (i+1)) (p.V (i+1) t.depth 0)) (amp (N i) (p.U i 0))
      (fun q => layout (conv _ _ (stations f q i))) := by
  refine Run.leaf (h := 2*h+k) (loss_nonneg b g) ?_
    (by linarith only [g.cover,g.buffer,g.one])
  simp only [stations, through_conv_sum]
  refine Cheap.poly _ (den b) ?_ g.nonneg
    (by simpa using b.sizeD.trans (exp_le_exp.mpr g.cover)) _ _
  intro r
  exact cost_cusp F (p.prim hi.le (Nat.zero_le _)).1 (f r i) (fun l => Fin.pos l.1)
    (fun l w => b.cusp hi ((p.dual hi le_rfl).2 l) ((p.prim hi.le (Nat.zero_le _)).2 w) r)

variable [Arith.Clip.{0,0}]

theorem network :
    Network t m s a (loss ρ t B) (allowance k ρ) p.U p.V (stations f) where
  one := g.center.one
  nonneg := loss_nonneg b g
  centers := g.centers
  trim := p.trimming
  cusp := p.cusp
  patch hi hj hz := by
    refine patch g.toSafeCost (card_cost b g hi hj)
      ((b.sizeM _ hi).trans (exp_le_exp.mpr g.cover)) (card_loss b g hi hj)
      (rank_source F (p.prim hi hj).1) (p.high hi hj _) ?_
    simpa only [trim_self, amp_one, Matrix.mul_one] using p.crossing hi hj hj hz

theorem result (e : S ≃ A.Fiber (algebraMap ℚ ℂ) x) :
    ∃ q, GoodCmp F e t m s (δ*B) c f q ∧ LowHeight q c := by
  have h : 3*k ≤ c :=
    (le_trans (by linarith only [g.buffer,g.one])
      (le_mul_of_one_le_left (show 0 ≤ 3*allowance k ρ by linarith only [g.buffer,g.one])
        (budget_one t s))).trans g.cost
  have hs := Nat.zero_le s
  have hj := Nat.zero_le t.depth
  obtain ⟨W,he,hW⟩ := small_target F e (p.dual le_rfl hj).1
    g.center g.safe g.cover (g.length hj)
  refine p.network.finish g.center
    ((small_source F e (p.prim hs hj).1 g.center g.safe g.cover (g.length hj)).mono h)
    ⟨W, he, hW.mono h⟩ g.cost ?_
  rw [loss, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right g.rank (nonneg b)

end Bundle

theorem assemblyStep [Cover.SpectralKit] [Arith.Clip.{0,0}] : Supply where
  spec L x hx hx' t s ht δ hδ := by
    obtain ⟨ρ,hρ,hρ',h⟩ := choose_regime hx hx' ht hδ
    refine ⟨ρ,hρ,hρ',fun H hH => ?_⟩
    obtain ⟨C,hC,he⟩ := h H hH
    refine ⟨C,hC,?_⟩
    filter_upwards [he] with m hm
    obtain ⟨a,k,g⟩ := hm
    intro A S _ _ P M _ _ _ _ F e D f B d pr du b
    obtain ⟨p⟩ := bundle_exists g b
    exact p.result e

end OAI.NumberTheory.Transcendence.Curves.RCost.Supply
