module

public import OAI.NumberTheory.Langlands.Tower.GaussResults.Gauss
import OAI.NumberTheory.Langlands.Mean.Series
import OAI.NumberTheory.Langlands.MeanLimit
import OAI.NumberTheory.Langlands.Mean.Tight
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Cantor potentials and Gauss comparisons in collars

We prove `GaussResults`. In the collar comparison the mean needs
to be tight, ruling out certain "random generic residue" constructions.
Instead:

* On an exact-depth shell we sample points along a binary Cantor set,
  losing arbitrarily little compared with a generic direction for
  logarithmic potential. This loss can only occur if the target
  point is itself on the shell.
* Split a Gauss node into equal displacements inward and outward.
  Other than the shell loss, this is already valid by concavity.
  The slack obtained here can pay the loss for a **smaller**
  displacement pair.
* Add up a sequence of such pairs, geometrically weighted, each
  loss paid for by the next.

The countable mixture preserves tightness; working with means lets
us test arbitrary bounded functions with no measurability issues.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tower

open ArithmeticGeometry.Langlands

namespace Gauss

open Filter Topology

variable {p : ℕ} [Fact p.Prime]

lemma rational (p : ℕ) [Fact p.Prime] (t : ℚ) : ∃ x : Cp p, Depth p x t := by
  have hp : Depth p (p : Cp p) 1 := by
    unfold Depth pRad
    rw [← map_natCast (algebraMap ℚ_[p] (Cp p)), norm_algebraMap',
      Padic.norm_p, Real.rpow_neg_one]
  have h := hp.zpow t.num
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq ((p : Cp p) ^ t.num) t.den_pos
  rw [← hx] at h
  obtain ⟨d, hd⟩ := exists_depth p (x := x) (by
    intro hx
    exact h.ne_zero (by rw [hx, zero_pow t.den_pos.ne']))
  refine ⟨x, hd.depth_iff.mpr ?_⟩
  have eq := (hd.pow t.den).unique h
  have cast : (t.num : ℝ) / t.den = t := by exact_mod_cast t.num_div_den
  rw [← cast, eq_div_iff (by exact_mod_cast t.den_pos.ne'), mul_comm, eq, mul_one]

/-! ## The binary experiment -/

abbrev Bits := ℕ → Bool

def cons (b : Bool) (x : Bits) : Bits
| 0 => b
| n+1 => x n

def digit : Bool → Cp p
| false => 0
| true => 1

section

variable {π : Cp p} {δ : ℝ} (hπ : Depth p π δ) (hδ : 0 < δ)

def code (π : Cp p) (x : Bits) : Cp p := ∑' n, digit (x n) * π ^ n

lemma bound (π : Cp p) (n : ℕ) (x : Bits) :
    ‖digit (x n) * π ^ n‖ ≤ ‖π‖ ^ n := by
  cases x n
  · simp [digit]
  · simp [digit]

include hπ hδ

lemma norm_lt : ‖π‖ < 1 := by
  rw [hπ.norm_eq, ← pRad_zero p]
  exact pRad_lt_pRad.mpr hδ

lemma geom : Summable (fun n : ℕ => ‖π‖ ^ n) :=
  summable_geometric_of_lt_one (norm_nonneg _) (norm_lt hπ hδ)

lemma sum_code (x : Bits) : HasSum (fun n => digit (x n) * π ^ n) (code π x) :=
  ((geom hπ hδ).of_norm_bounded (fun n => bound π n x)).hasSum

lemma continuous_code : Continuous (code π) :=
  continuous_tsum
    (fun i => ((continuous_of_discreteTopology : Continuous (@digit p _)).comp
      (continuous_apply i)).mul continuous_const)
    (geom hπ hδ) (bound π)

lemma deep_code (x : Bits) : Deep p (code π x) 0 := by
  apply le_of_tendsto' (sum_code hπ hδ x).norm
  intro s
  apply deep_sum
  intro n _
  rw [deep_zero_iff]
  exact (bound π n x).trans (pow_le_one₀ (norm_nonneg _) (norm_lt hπ hδ).le)

lemma cons_code (b : Bool) (x : Bits) :
    code π (cons b x) = digit b + code π x * π := by
  unfold code
  rw [(sum_code hπ hδ (cons b x)).summable.tsum_eq_zero_add]
  simp only [cons, pow_zero, mul_one, pow_succ, ← mul_assoc, tsum_mul_right]

end

lemma half : (1/2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num

def toss : ℕ → Mean Bits
| 0 => .dirac (fun _ => false)
| n+1 => ((toss n).map (cons false)).mix ((toss n).map (cons true)) half

/-- Recenter a test by an affine change. -/
def Contact {X : Type} (f : X → Cp p) (d : X → ℝ) : Prop :=
  ∃ a : Cp p, ∀ x, Deep p (f x - a) (d x)

lemma pull {X : Type} {f : X → Cp p} {u : Cp p} {r : ℝ} (hu : Depth p u r)
    (b a : Cp p) {d : X → ℝ} (h : ∀ x, Deep p (b + f x * u - a) (d x)) :
    Contact f (fun x => d x - r) := by
  refine ⟨(a - b)/u, fun x => Deep.cancel_right ?_ hu.shallow⟩
  rw [sub_mul, div_mul_cancel₀ _ hu.ne_zero, sub_sub_eq_add_sub, add_comm _ b]
  exact h x

section

variable {π : Cp p} {δ : ℝ} (hπ : Depth p π δ) (hδ : 0 < δ)
include hπ hδ

lemma toss_bound (n : ℕ) {d : Bits → ℝ} (hd : HasBound d)
    {M : ℝ} (hm : ∀ x, d x ≤ M) (h : Contact (code π) d) :
    toss n d ≤ δ + (1/2)^n * M := by
  induction n generalizing d with
  | zero =>
    rw [toss, Mean.dirac_apply, pow_zero, one_mul]
    exact (hm _).trans (le_add_of_nonneg_left hδ.le)
  | succ n ih =>
    obtain ⟨a,h⟩ := h
    have sharp (b : Bool) (hb : Shallow p (digit b - a) 0) :
        toss n (fun x => d (cons b x)) ≤ 0 := by
      apply Mean.le_const _ (hd.comp _)
      intro x
      apply (h _).le
      rw [cons_code hπ hδ, add_sub_right_comm]
      exact hb.add ((deep_code hπ hδ x).mul_of_zero_left hπ.deep) hδ
    have coarse (b : Bool) :
        toss n (fun x => d (cons b x)) ≤ 2 * δ + (1/2)^n * M := by
      have e := ih ((hd.comp (cons b)).sub (.const δ))
        (fun x => sub_le_self _ hδ.le |>.trans (hm _))
        (pull hπ (digit b) a (fun x => by rw [← cons_code hπ hδ]; exact h _))
      rw [Mean.sub, Mean.const] at e
      linarith
    have one : Shallow p (digit false - a) 0 ∨ Shallow p (digit true - a) 0 := by
      have h := IsUltrametricDist.norm_add_le_max (1-a) (-(0-a))
      rw [norm_neg, ← sub_eq_add_neg, sub_sub_sub_cancel_right, sub_zero, norm_one, le_max_iff] at h
      simpa only [shallow_zero_iff, digit] using h.symm
    rw [toss, Mean.mix_apply, Mean.map_apply, Mean.map_apply, pow_succ]
    rcases one with e|e
    · linarith [sharp _ e, coarse true]
    · linarith [sharp _ e, coarse false]

def seed : Mean Bits := Mean.lim (Ultrafilter.of atTop) toss

lemma seed_bound {d : Bits → ℝ} (hd : HasBound d) (h : Contact (code π) d) :
    seed d ≤ δ := by
  obtain ⟨M,hm⟩ := hd.upper
  have lim : Tendsto (fun n : ℕ => δ + (1/2)^n * M) atTop (𝓝 δ) := by
    simpa using tendsto_const_nhds (x := δ) |>.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one half.1 (by norm_num)).mul_const M)
  exact le_of_tendsto_of_tendsto' (Mean.tendsto_lim _ _ hd)
    (lim.mono_left (Ultrafilter.of_le _)) (fun n => toss_bound hπ hδ n hd hm h)

end

/-- A compact experiment at a prescribed exact shell. -/
lemma shell (c : Cp p) (t : ℚ) {ε : ℝ} (he : 0 < ε) :
    ∃ K : Set (Cp p), IsCompact K ∧ (∀ z ∈ K, Depth p (z - c) t) ∧
      ∃ ν : Mean K, ∀ a : Cp p, ∀ {d : K → ℝ}, HasBound d →
        (∀ z : K, Deep p ((z : Cp p) - a) (d z)) → ν d ≤ t + ε := by
  obtain ⟨r,hr,hε⟩ := exists_rat_btwn (half_pos he)
  obtain ⟨v,hv⟩ := rational p t
  obtain ⟨π,hπ⟩ := rational p r
  let f (x : Bits) := c + v + code π x * (v*π)
  refine ⟨Set.range f, isCompact_range
    (continuous_const.add ((continuous_code hπ hr).mul continuous_const)),
    ?_, seed.map (Set.rangeFactorization f), ?_⟩
  · rintro _ ⟨x,rfl⟩
    dsimp [f]
    rw [add_sub_right_comm, add_sub_cancel_left]
    exact hv.add ((deep_code hπ hr x).mul_of_zero_left (hv.mul hπ).deep) (by linarith)
  · intro a d hd h
    have h := seed_bound hπ hr ((hd.comp (Set.rangeFactorization f)).sub (.const _))
      (pull (hv.mul hπ) (c+v) a (fun x => h (Set.rangeFactorization f x)))
    rw [Mean.map_apply]
    rw [Mean.sub, Mean.const] at h
    linarith

/-! ## Geometric mean -/

def wt (n : ℕ) : ℝ := (1/2)^n / 2

lemma wt_nn (n) : 0 ≤ wt n := by unfold wt; positivity

lemma wt_sum : HasSum wt 1 := by unfold wt; simpa using hasSum_geometric_two.div_const 2

def geo := Mean.series wt wt_nn wt_sum

lemma geo_rec {f : ℕ → ℝ} (hf : HasBound f) :
    geo f = geo (fun n => f (n+1)) / 2 + f 0 / 2 := by
  apply (Mean.hasSum_series wt wt_nn wt_sum hf).unique
  have step : HasSum (fun n => wt (n+1) * f (n+1)) (geo (fun n => f (n+1)) / 2) := by
    rw [show (fun n => wt (n+1) * f (n+1)) = (fun n => wt n * f (n+1) / 2) from
      funext fun n => by unfold wt; rw [pow_succ]; ring]
    exact (Mean.hasSum_series wt wt_nn wt_sum (hf.comp (·+1))).div_const 2
  simpa [wt, div_eq_inv_mul] using
    (hasSum_nat_add_iff (f := fun n => wt n * f n) 1).mp step

/-- If any loss is paid by a gain at the next shell, the total is fine. -/
lemma geo_pay {f : ℕ → ℝ} (hf : HasBound f) {b : ℝ}
    (h : ∀ n, b < f n → 2 * f n + f (n+1) ≤ 3*b) :
    geo f ≤ b := by
  let g n := max (b - f n) 0
  have hg : HasBound g := ((HasBound.const b).sub hf).sup (.const 0)
  have key : geo (fun n => (f n + g n) - (1/2) * g (n+1)) ≤ b := by
    refine geo.le_const ((hf.add hg).sub ((HasBound.const _).mul (hg.comp (·+1)))) ?_
    intro n
    have hg₀ : 0 ≤ g (n+1) := le_max_right _ _
    have hg₁ : b - f (n+1) ≤ g (n+1) := le_max_left _ _
    rcases lt_or_ge b (f n) with hl|hl
    · rw [show g n = 0 from max_eq_right (by linarith)]
      linarith [h n hl]
    · rw [show g n = b - f n from max_eq_left (by linarith)]
      linarith
  rw [Mean.sub, Mean.add, Mean.const_mul, geo_rec hg] at key
  linarith [show 0 ≤ g 0 from le_max_right _ _]

/-! ## Shell arithmetic -/

structure Loss (w ε t x : ℝ) : Prop where
  match_bound : x ≤ t + ε
  off : w ≠ t → x ≤ min t w

lemma Loss.bound {w ε t x} (h : Loss w ε t x) (he : 0 ≤ ε) : x ≤ w + ε := by
  rcases eq_or_ne w t with rfl|hn
  · exact h.match_bound
  exact (le_min_iff.mp (h.off hn)).2.trans (le_add_of_nonneg_right he)

/-- Two consecutive pairs, inward and outward, displaced by `d`, then by `e`.
Use coarse bounds on the first pair. If a loss occurs, `w` is between the
more extreme shells of the second pair, so we have slack there. -/
lemma pays {r d e w ε ε' x y X Y : ℝ} (hd : 0 ≤ d) (hde : d < e)
    (he : 0 ≤ ε) (hgap : ε ≤ (e - d)/4)
    (hx : Loss w ε (r-d) x) (hy : Loss w ε (r+d) y)
    (hX : Loss w ε' (r-e) X) (hY : Loss w ε' (r+e) Y)
    (bad : min r w < (x+y)/2) :
    2 * ((x+y)/2) + (X+Y)/2 ≤ 3 * min r w := by
  have first : (x+y)/2 - ε ≤ min r w := le_min
    (by linarith [hx.match_bound, hy.match_bound])
    (by linarith [hx.bound he, hy.bound he])
  have edge : w = r-d ∨ w = r+d := by
    by_contra! hn
    obtain ⟨_, _⟩ := le_min_iff.mp (hx.off hn.1)
    obtain ⟨_, _⟩ := le_min_iff.mp (hy.off hn.2)
    exact bad.not_ge (le_min (by linarith) (by linarith))
  have lo : r-d ≤ w := by rcases edge with h|h <;> linarith
  have hi : w ≤ r+d := by rcases edge with h|h <;> linarith
  have second : (X+Y)/2 + (e-d)/2 ≤ min r w := by
    have elt : r-e < w := (sub_lt_sub_left hde r).trans_le lo
    have hx' := (le_min_iff.mp (hX.off elt.ne')).1
    have hy' := (le_min_iff.mp (hY.off (by linarith))).2
    exact le_min (by linarith) (by linarith)
  linarith

/-! ## The collar -/

abbrev collar (c : Cp p) (l u : ℝ) : Set (Cp p) :=
  {z | Deep p (z - c) l ∧ Shallow p (z - c) u}

section

variable {c : Cp p} {l u : ℝ}

/-- How the shell sees logarithmic potentials, for a target of
depth `w` from the center (we can truncate at the inner boundary). -/
structure Model (t ε : ℝ) (ν : Mean (collar c l u)) : Prop where
  tight : ν.Tight
  loss {a : Cp p} {d : collar c l u → ℝ} (hd : HasBound d)
      (h : ∀ z : collar c l u, Deep p ((z : Cp p) - a) (d z))
      {w} (hw : Deep p (c - a) w) (hs : w < u → Shallow p (c - a) w) :
    Loss w ε t (ν d)
  inv {d : collar c l u → ℝ} (hd : HasBound d)
      (h : ∀ z : collar c l u, Deep p ((z : Cp p) - c)⁻¹ (d z)) :
    ν d ≤ -t

lemma model (c : Cp p) (t : ℚ) {ε} (he : 0 < ε) (ht : ↑t ∈ Set.Icc l u) :
    ∃ ν : Mean (collar c l u), Model t ε ν := by
  obtain ⟨K,hK,hk,ν,hν⟩ := shell c t he
  let f : K → collar c l u := Set.inclusion fun z hz =>
    ⟨(hk z hz).deep.mono ht.1, (hk z hz).shallow.mono ht.2⟩
  refine ⟨ν.map f, ?_, ?_, ?_⟩
  · have := isCompact_iff_compactSpace.mp hK
    exact (ν.tight_of_compactSpace).map (continuous_inclusion _)
  · intro a d hd h w hw hs
    refine ⟨hν a (hd.comp f) (fun z => h (f z)), ?_⟩
    intro hne
    apply ν.le_const (hd.comp f)
    intro z
    apply (h _).le
    change Shallow p ((z : Cp p) - a) _
    rw [← sub_add_sub_cancel (z : Cp p) c a]
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · rw [min_eq_right hlt.le, add_comm]
      exact (hs (hlt.trans_le ht.2)).add (hk z z.prop).deep hlt
    · rw [min_eq_left hlt.le]
      exact (hk z z.prop).shallow.add hw hlt
  · intro d hd h
    exact ν.le_const (hd.comp f) fun z => (h (f z)).le (hk z z.prop).inv.shallow

end

lemma sequence {b : ℝ} (hb : 0 < b) :
    ∃ s : ℕ → ℚ, (∀ n, (s n : ℝ) ∈ Set.Ico 0 b) ∧ ∀ n, (s n : ℝ) < s (n+1) := by
  let A := {x : ℚ // (x : ℝ) ∈ Set.Ico 0 b}
  have step (x : A) : ∃ y : A, (x.val : ℝ) < y.val := by
    obtain ⟨y,h,h'⟩ := exists_rat_btwn x.prop.2
    exact ⟨⟨y,x.prop.1.trans h.le,h'⟩,h⟩
  choose f hf using step
  let z : A := ⟨0, by simpa⟩
  exact ⟨fun n => (f^[n] z).val, fun n => (f^[n] z).prop,
    fun n => by dsimp only; rw [Function.iterate_succ_apply']; exact hf _⟩

end Gauss

open Gauss in
public theorem gaussResults : GaussResults where
  cantor c D := by simpa using shell c D zero_lt_one
  collar {p} _ c r {l u} hl hu := by
    obtain ⟨s,hs,hstep⟩ := sequence (lt_min (sub_pos.mpr hl) (sub_pos.mpr hu))
    have lo (n) := (hs n).1
    let ε (n) := ((s (n+1) : ℝ) - s n)/4
    have he (n) : 0 < ε n := div_pos (sub_pos.mpr (hstep n)) (by norm_num)
    have minus (n) : ∃ ν : Mean (collar c l u), Model ((r : ℝ)-s n) (ε n) ν := by
      rw [← Rat.cast_sub]
      apply model c _ (he n)
      rw [Rat.cast_sub]
      constructor <;> linarith [lo n, (lt_min_iff.mp (hs n).2).1]
    have plus (n) : ∃ ν : Mean (collar c l u), Model ((r : ℝ)+s n) (ε n) ν := by
      rw [← Rat.cast_add]
      apply model c _ (he n)
      rw [Rat.cast_add]
      constructor <;> linarith [lo n, (lt_min_iff.mp (hs n).2).2]
    choose x hx using minus
    choose y hy using plus
    let m (n) := (x n).mix (y n) half
    have eq (n d) : m n d = (x n d + y n d)/2 := by dsimp only [m]; rw [Mean.mix_apply]; ring
    refine ⟨geo.bind m, Mean.tight_bind_of_atomic (Mean.atomic_series _ _ _)
      (fun n => (hx n).tight.mix (hy n).tight half), ?_, ?_⟩
    · intro a d hd h
      have : ∃ w, Deep p (c-a) w ∧ (w < u → Shallow p (c-a) w) := by
        by_cases ha : c-a = 0
        · exact ⟨u, ha.symm ▸ deep_zero, fun h => (lt_irrefl u h).elim⟩
        obtain ⟨w,hw⟩ := exists_depth p ha
        exact ⟨w,hw.deep,fun _ => hw.shallow⟩
      obtain ⟨w,hw,hsh⟩ := this
      suffices h' : geo (fun n => m n d) ≤ min (r : ℝ) w by
        exact ⟨le_min_iff.mp h' |>.1, hw.mono (le_min_iff.mp h').2⟩
      apply geo_pay (hd.mean m)
      intro n
      rw [eq, eq]
      exact pays (lo n) (hstep n) (he n).le le_rfl
        ((hx _).loss hd h hw hsh) ((hy _).loss hd h hw hsh)
        ((hx _).loss hd h hw hsh) ((hy _).loss hd h hw hsh)
    · intro d hd h
      apply geo.le_const (hd.mean m)
      intro n
      rw [eq]
      linarith [(hx n).inv hd h, (hy n).inv hd h]

end OAI.NumberTheory.Langlands.Tower
