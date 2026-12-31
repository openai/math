module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Drift
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Thick
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-!
# Energetic sample choice

Choosing stationary samples across scenes, we obtain normalized
weights and an inference principle for thickness. Any object sequence
satisfying a coarse balance estimate and sliding call inequalities
has thick high parts of the predicted mass. The proof uses the two
long secants across a slab, measured from a midpoint.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

open Filter Topology Asymptotics Walk ArithmeticIntersections Arith

variable {R : Arith} [Compatible R] {t : R.SlopeTilt} {T : ℕ → R.C}

/-- Samples across scenes. -/
structure Film (t : R.SlopeTilt) (T : ℕ → R.C) where
  m : ℕ
  g : ∀ p, Scene t (T p)
  good : ∀ᶠ p in atTop, (g p).Good m p
  U : Ultrafilter (ℕ × Node)
  stat : Stationary m (fun p => (g p).v) U
  C : ℝ
  pos : 0 < C
  lower : ∀ᶠ i in (U : Filter (ℕ × Node)),
    1 ≤ (↑(i.2.depth/2 : ℕ) : ℝ) * (C * (g i.1).v i.2)

namespace Film

open Scene

theorem get (select : Select) (m) (g : ∀ p, Scene t (T p))
    (good : ∀ᶠ p in atTop, (g p).Good m p) :
    ∃ f : Film t T, f.g = g := by
  obtain ⟨U,h⟩ := select m (fun p => (g p).v) 1 5
    (good.mono fun _ a => a.energy)
    (good.mono fun p a w hw => ⟨(g p).v_nonneg _, by rw [one_mul]; exact a.upper w hw.le⟩)
  obtain ⟨β,pos,hb⟩ := h.lower
  refine ⟨⟨m,g,good,U,h,3 / β,by positivity,?_⟩,rfl⟩
  filter_upwards [hb,h.depth.eventually (eventually_ge_atTop 4)] with i b d
  rw [div_mul_eq_mul_div,mul_div_assoc', le_div_iff₀ pos,one_mul, ← mul_assoc]
  refine b.trans (mul_le_mul_of_nonneg_right ?_ ((g _).v_nonneg _))
  exact_mod_cast (show i.2.depth ≤ i.2.depth/2 * 3 by omega)

abbrev Index := ℕ × Site

def coarse : Filter Index := comap Prod.fst atTop

theorem first : Tendsto Prod.fst coarse atTop := tendsto_comap

def center : ℕ × Node → Index := fun i => (i.1,.mid i.2)

def poly (i : Index) := budget i.1

theorem poly_ge i : 1 ≤ poly i := one_le_pow₀ (by simp)

theorem decays : Tendsto (fun i => poly i / 2^i.1) coarse (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 5 (show (1:ℝ) < 2 by norm_num)).comp
    ((tendsto_add_atTop_nat 1).comp first)
  simpa [Function.comp_def,poly,budget,pow_succ, ← div_div] using h.mul_const 2

variable (f : Film t T)

def chosen : UFrame Index := ⟨f.U.map center⟩

theorem follows : f.chosen.f ≤ coarse := by
  refine tendsto_iff_comap.mp ?_
  exact f.stat.fst

def r (i : Index) := (f.g i.1).r i.2.w

def span (i : Index) := (↑(i.2.w.depth/2 : ℕ) : ℝ) * (f.g i.1).s.k

def coin : Coin Index where
  p i := f.C * (f.g i.1).q
  s i := (f.C * (f.g i.1).q * f.r i)⁻¹
  nonneg i := mul_nonneg f.pos.le (f.g i.1).pos.le
  slope_nonneg i := inv_nonneg.mpr (mul_nonneg (mul_nonneg f.pos.le (f.g i.1).pos.le)
    ((f.g i.1).r_nonneg _))

theorem span_nonneg i : 0 ≤ f.span i :=
  mul_nonneg (Nat.cast_nonneg _) (f.g i.1).k_pos.le

theorem large : ∀ᶠ i in f.chosen.f, 1 ≤ f.span i * (f.coin.p i * f.r i) := by
  refine eventually_map.mpr (f.lower.mono fun i h => h.trans_eq ?_)
  dsimp only [span,r,coin,center,Site.mid,v]
  ring

theorem positive : ∀ᶠ i in f.chosen.f, 0 < f.coin.p i * f.r i :=
  f.large.mono fun _ h => pos_of_mul_pos_right (zero_lt_one.trans_le h) (f.span_nonneg _)

theorem fits : ∀ᶠ i in f.chosen.f, f.coin.s i ≤ f.span i := by
  filter_upwards [f.positive,f.large] with i a b
  exact (inv_eq_one_div _).trans_le ((div_le_iff₀ a).mpr b)

theorem unit : ∀ᶠ i in f.chosen.f, f.coin.r i * f.r i = 1 := by
  filter_upwards [f.positive] with i hi
  rw [Coin.r,mul_comm _ (f.coin.s i),mul_assoc]
  exact inv_mul_cancel₀ hi.ne'

theorem dust :
    Tendsto (fun i => f.coin.p i * f.r i) coarse (𝓝 0) := by
  have h := decays.const_mul f.C
  rw [mul_zero] at h
  refine squeeze_zero' (.of_forall fun i => mul_nonneg (f.coin.nonneg i)
    ((f.g _).r_nonneg _)) ?_ h
  filter_upwards [first.eventually f.good] with i hi
  change _ * _ * _ ≤ _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ f.pos.le
  refine (le_div_iff₀ (by positivity)).mpr (le_trans ?_ (hi.v_le i.2.w))
  rw [v,mul_assoc,mul_comm _ ((f.g i.1).r _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi.large ((f.g _).r_nonneg _))
    (f.g _).pos.le

theorem high : f.coin.High f.chosen.f :=
  (tendsto_nhdsWithin_iff.mpr ⟨f.dust.mono_left f.follows,f.positive⟩).inv_tendsto_nhdsGT_zero

def pin (n) (i : Index) := (f.g i.1).pin n i.2

theorem light (n) : f.coin.Light coarse (fun i => t.window (f.pin n i)) :=
  f.dust.congr' (.of_forall fun _ => congrArg _ ((f.g _).rank _ _).symm)

private theorem pick {A : Index → Type} {F : Filter Index} {P : ∀ i, A i → Prop}
    (d : ∀ i, A i) (h : ∀ᶠ i in F, ∃ x, P i x) :
    ∃ x : ∀ i, A i, ∀ᶠ i in F, P i (x i) := by
  classical
  exact ⟨fun i => if h : ∃ x, P i x then h.choose else d i,h.mono fun i hi => by
    dsimp only
    rw [dite_eq_left hi]
    exact hi.choose_spec⟩

theorem pinch (n : ℕ) :
    ∃ u : ∀ i : Index, Sb (t.cut (T i.1)),
      f.coin.Thin f.chosen.f (fun i => t.window (u i)) ∧
      ∀ᶠ i in f.chosen.f, f.pin (n+1) i ≤ u i ∧ u i ≤ f.pin n i := by
  have h : ∀ᶠ i in f.chosen.f,
      ∃ u, (f.pin (n+1) i ≤ u ∧ u ≤ f.pin n i) ∧
        f.coin.p i * f.span i * R.rk (t.window u) ≤ f.C * (poly i / 2^i.1) := by
    apply eventually_map.mpr
    filter_upwards [f.stat.fst.eventually f.good,f.stat.fst.eventually (eventually_gt_atTop n),
      f.stat.depth.eventually (eventually_ge_atTop 4), f.stat.depth_lt] with i a b d e
    obtain ⟨u,l,r,h⟩ := a.pinch n b i.2 d e.le
    dsimp only [center,span,coin,Site.mid]
    refine ⟨u,⟨l,r⟩,?_⟩
    rw [mul_assoc f.C,mul_assoc f.C]
    apply mul_le_mul_of_nonneg_left _ f.pos.le
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_trans _ h
    have w : (↑(i.2.depth/2 : ℕ) : ℝ) ≤ i.2.depth + 1 := by
      exact_mod_cast (show i.2.depth / 2 ≤ i.2.depth + 1 by omega)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right w (pow_nonneg (by norm_num) _))
      (mul_nonneg (f.g _).pos.le (mul_nonneg (f.g _).k_pos.le (R.rk_nonneg _))))
    exact le_of_eq (by ring)
  obtain ⟨u,k⟩ := pick (f.pin n) h
  refine ⟨u,?_,k.mono fun _ hi => hi.1⟩
  have z := (decays.mono_left f.follows).const_mul f.C
  rw [mul_zero] at z
  refine squeeze_zero' (.of_forall fun i => mul_nonneg (f.coin.r_nonneg i)
    (R.rk_nonneg _)) ?_ z
  filter_upwards [f.fits,k] with i l b
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left l (f.coin.nonneg i)) (R.rk_nonneg _)) b.2

def extend (g : Site → ℝ) (w : Node) (i : ℕ) :=
  if h : i ≤ w.depth then g ⟨w,i,h⟩ else 0

theorem test {g : Site → ℝ} {C}
    (h : ∀ z, 2 * g z ≤ g z.minus + g z.plus)
    (k : ∀ z, |g z| ≤ C) (N) : Test N (extend g) C where
  bound w _ i hi := by rw [extend, dite_eq_left hi]; exact k _
  convex w _ i hi := by
    have a : w.left.a ≤ w.left.depth := by simp
    have b : w.right.a ≤ w.right.depth := by simp
    rw [extend, dite_eq_left hi]
    apply le_trans (h _) (le_of_eq (congrArg₂ _ _ _))
    · split
      · rw [Site.minus, ite_eq_left ‹i = 0›,extend,dite_eq_left a]; rfl
      · rw [Site.minus, ite_eq_right ‹¬i = 0›,extend,dite_eq_left ((Nat.sub_le ..).trans hi)]
    · split
      · have n : ¬i < w.depth := by omega
        rw [Site.plus, dite_eq_right n,extend,dite_eq_left b]; rfl
      · have n : i < w.depth := by omega
        rw [Site.plus, dite_eq_left n,extend,dite_eq_left (show i+1 ≤ w.depth from n)]

theorem flat {g : Index → ℝ}
    (h : ∀ p z, 2 * g (p,z) ≤ g (p,z.minus) + g (p,z.plus))
    (k : g =O[coarse] poly)
    (x : Node → ℕ) (hx : ∀ w, x w ≤ w.depth) :
    Tendsto (fun i => g (i.1,⟨i.2.w,x i.2.w,hx _⟩) - g i) f.chosen.f (𝓝 0) := by
  obtain ⟨K,hK⟩ := isBigO_iff.mp k
  have l := f.stat.flat (fun p => extend (fun z => g (p,z))) K 5
    ((eventually_comap.mp hK).mono fun p hp => test (h p) (fun z => by
      have d := hp (p,z) rfl
      rw [Real.norm_of_nonneg (zero_le_one.trans (poly_ge _)),Real.norm_eq_abs] at d
      exact d) _)
  refine Metric.tendsto_nhds.mpr fun ε e => eventually_map.mpr
    ((l (ε/2) (half_pos e)).mono fun i hi => ?_)
  rw [Real.dist_eq, sub_zero]
  have a := hi _ (hx _) (i.2.depth/2) (Nat.div_le_self ..)
  rw [extend, dite_eq_left (hx _), extend, dite_eq_left (Nat.div_le_self ..)] at a
  exact a.trans_lt (half_lt_self e)

theorem bigO {g : Index → ℝ} (c : ℝ)
    (h : ∀ᶠ i in coarse, |g i| ≤ c * poly i) : g =O[coarse] poly := by
  refine isBigO_iff.mpr ⟨c,h.mono fun i hi => ?_⟩
  rw [Real.norm_of_nonneg (zero_le_one.trans (poly_ge _)),Real.norm_eq_abs]
  exact hi

theorem bounded {g : Index → ℝ} {a}
    (h : Tendsto g coarse (𝓝 a)) : g =O[coarse] poly :=
  (h.isBigO_one ℝ).trans (bigO 1 (.of_forall fun _ => by rw [one_mul,abs_one]; exact poly_ge _))

/-- Coarse balance against a mass μ. -/
def Balanced (μ : ℝ) (M : Index → R.C) : Prop :=
  (fun i => f.coin.p i * R.call 0 (M i) -
    (f.coin.p i * t.length.sb (f.pin 0 i)) * μ) =O[coarse] poly

theorem activity :
    (fun i : Index => (f.g i.1).v i.2.w) =O[coarse] poly := by
  refine bigO 1 ?_
  filter_upwards [first.eventually f.good] with i hi
  rw [abs_of_nonneg (v_nonneg ..), one_mul]
  exact hi.v_le _

variable {f} {M : Index → R.C} {μ c : ℝ}

theorem Balanced.heat (k : f.Balanced μ M) (c : ℝ) :
    (fun i : Index => (f.g i.1).heat c μ (fun z => M (i.1,z)) i.2 0) =O[coarse] poly := by
  refine ((IsBigO.const_mul_left k f.C⁻¹).sub
    (f.activity.const_mul_left (c+μ))).congr_left fun i => ?_
  rw [Scene.heat,net,zero_mul,sub_zero, ← t.window_degree]
  dsimp only [pin,coin,base]
  field_simp [f.pos.ne']

namespace Balanced
variable (k : f.Balanced μ M) (m : 0 ≤ μ)
    (h : ∀ p, (f.g p).Slides c (fun z => M (p,z)))
include k m h

theorem secant (x : Node → ℕ) (hx : ∀ w, x w ≤ w.depth)
    (s : Index → ℝ) (hs : ∀ i, s i = f.span i - x i.2.w * (f.g i.1).s.k) :
    Tendsto (fun i => f.coin.p i * (R.call (s i) (M i) - R.call 0 (M i) +
      s i * (μ * f.r i))) f.chosen.f (𝓝 0) := by
  have l := (f.flat (k := k.heat c) (fun p => (h p).convex m) x hx).const_mul f.C
  rw [mul_zero] at l
  refine l.congr' (eventually_map.mpr (.of_forall fun i => ?_))
  have e : (f.g i.1).heat c μ (fun z => M (i.1,z)) ⟨i.2,x i.2,hx _⟩ 0 =
      (f.g i.1).heat c μ (fun z => M (i.1,z)) (.mid i.2) (s (center i)) := by
    rw [Site.mid,(h i.1).transport m]
    refine Eq.trans ?_ ((h i.1).transport m _ _ _ _).symm
    congr 1
    rw [hs]
    dsimp only [center,Site.mid,span]
    ring
  dsimp only [center,Site.mid,coin]
  rw [e,Site.mid,heat_diff,mul_assoc]
  rfl

theorem thick :
    f.coin.Thick f.chosen.f (fun i => (R.trunc 0 (M i)).obj) μ := by
  refine Coin.Thick.of_secants (σ := fun i => μ * f.r i) f.fits ?_ ?_ ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [f.unit] with i e
    rw [mul_left_comm,e,mul_one]
  · exact secant k m h (fun _ => 0) (by simp) _ (by simp)
  · simpa only [neg_mul, ← sub_eq_add_neg] using secant k m h
      (fun w => 2 * (w.depth/2)) (fun _ => by omega) (fun i => -(f.span i))
      (fun i => by rw [span, Nat.cast_mul,Nat.cast_ofNat]; ring)

end Balanced
end Film
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
