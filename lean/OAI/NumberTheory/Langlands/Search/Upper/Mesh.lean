module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.BigOperators
public import OAI.NumberTheory.Langlands.Search.ResponseDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.NumberTheory.Langlands.Search.Response

/-!
# Finite residual-propagation operators

Shift, sum, and iterate `d` times. The extra shift of one mesh unit
leaves clearance for budget checks.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Upper

open Filter Topology Real Finset

/-- Exponential profile. -/
def E (z : ℝ) := exp (-z)

theorem E_pos (z : ℝ) : 0 < E z := exp_pos _

theorem E_cont : Continuous E := continuous_exp.comp continuous_neg

structure Mesh where
  δ : ℝ
  pos : 0 < δ
  k : ℕ

namespace Mesh
variable (m : Mesh)

def off (j : ℕ) := ((j:ℝ)+2)*m.δ

def one (f : ℝ → ℝ) (z : ℝ) := m.δ * ∑ j ∈ range m.k, f (z + m.off j)

def op (d : ℕ) := m.one^[d]

theorem op_zero (f : ℝ → ℝ) : m.op 0 f = f := rfl

theorem op_succ (d) (f) : m.op (d+1) f = m.one (m.op d f) :=
  Function.iterate_succ_apply' ..

theorem op_succ' (d) (f) : m.op (d+1) f = m.op d (m.one f) := rfl

theorem expand (d : ℕ) (z : ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → ℝ),
      ∀ f, m.op d f z = m.δ^d * ∑ i, f (x i) := by
  induction d with
  | zero =>
    exact ⟨Unit, inferInstance, fun _ => z, by simp [op_zero]⟩
  | succ d ih =>
    obtain ⟨ι,fi,x,hx⟩ := ih
    refine ⟨ι × Fin m.k, inferInstance,fun p => x p.1 + m.off p.2,fun f => ?_⟩
    rw [op_succ',hx,Fintype.sum_prod_type,pow_succ,mul_assoc]
    simp only [one, ← Fin.sum_univ_eq_sum_range, ← mul_sum]

variable (d : ℕ)

theorem mono {f g} (h : ∀ x, f x ≤ g x) (z : ℝ) : m.op d f z ≤ m.op d g z := by
  obtain ⟨ι,fi,x,hx⟩ := m.expand d z
  rw [hx,hx]
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => h _)) (pow_nonneg m.pos.le d)

theorem nonneg {f} (h : ∀ x, 0 ≤ f x) (z : ℝ) : 0 ≤ m.op d f z := by
  obtain ⟨ι,fi,x,hx⟩ := m.expand d z
  rw [hx]
  exact mul_nonneg (pow_nonneg m.pos.le d) (sum_nonneg (fun i _ => h _))

theorem add (f g : ℝ → ℝ) (z) :
    m.op d (fun x => f x + g x) z = m.op d f z + m.op d g z := by
  obtain ⟨ι,fi,x,hx⟩ := m.expand d z
  rw [hx,hx,hx, sum_add_distrib,mul_add]

theorem sub (f g : ℝ → ℝ) (z) :
    m.op d (fun x => f x - g x) z = m.op d f z - m.op d g z := by
  obtain ⟨ι,fi,x,hx⟩ := m.expand d z
  rw [hx,hx,hx, sum_sub_distrib,mul_sub]

theorem mul (b : ℝ) (f : ℝ → ℝ) (z) :
    m.op d (fun x => b * f x) z = b * m.op d f z := by
  obtain ⟨ι,fi,x,hx⟩ := m.expand d z
  rw [hx,hx, ←mul_sum,mul_left_comm]

theorem tendsto {ι : Type*} {u : Filter ι} {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (h : ∀ x, Tendsto (fun i => f i x) u (𝓝 (g x))) (z) :
    Tendsto (fun i => m.op d (f i) z) u (𝓝 (m.op d g z)) := by
  obtain ⟨κ,fi,x,hx⟩ := m.expand d z
  simp_rw [hx]
  exact tendsto_const_nhds.mul (tendsto_finsetSum _ (fun i _ => h _))

def single : Mesh := ⟨1, zero_lt_one, 1⟩

theorem single_op (f z) : single.op d f z = f (z + 2*d) := by
  induction d generalizing z with
  | zero => simp [op_zero]
  | succ d ih =>
    rw [op_succ,one, show single.k = 1 from rfl, sum_range_one,ih]
    simp only [off,single,Nat.cast_zero,zero_add,mul_one,one_mul,Nat.cast_add,Nat.cast_one]
    ring_nf

/-! ### Eigenvalue and interval contribution -/

theorem one_E (z) : m.one E z = m.one E 0 * E z := by
  simp only [one,E,zero_add]
  rw [mul_assoc,sum_mul]
  congr 1
  exact sum_congr rfl fun j _ => by rw [neg_add_rev,exp_add]

theorem op_E (z) : m.op d E z = (m.one E 0)^d * E z := by
  induction d with
  | zero => simp [op_zero]
  | succ d ih =>
    have e := m.mul d (m.one E 0) E z
    rw [← show m.one E = fun z => m.one E 0 * E z from funext m.one_E] at e
    rw [op_succ',e,ih,pow_succ',mul_assoc]

private theorem decay (x : ℝ) :
    m.δ * E (x+m.δ) ≤ E x - E (x+m.δ) ∧ E x - E (x+m.δ) ≤ m.δ * E x := by
  have a : exp m.δ * E (x+m.δ) = E x := by unfold E; rw [←exp_add]; congr 1; ring
  have b : exp (-m.δ) * E x = E (x+m.δ) := by unfold E; rw [←exp_add]; congr 1; ring
  constructor
  · linarith [mul_le_mul_of_nonneg_right (add_one_le_exp m.δ) (E_pos (x+m.δ)).le]
  · linarith [mul_le_mul_of_nonneg_right (add_one_le_exp (-m.δ)) (E_pos x).le]

theorem eigen_bound : E (2*m.δ) - E (m.off m.k) ≤ m.one E 0 ∧ m.one E 0 ≤ 1 := by
  let F (j : ℕ) := E (((j:ℝ)+1)*m.δ)
  have h (j : ℕ) : m.off j = ((j:ℝ)+1)*m.δ + m.δ := by unfold off; ring
  have hf (j) : F (j+1) = E (m.off j) := by dsimp [F, off]; push_cast; ring_nf
  simp only [one, zero_add, mul_sum]
  constructor
  · rw [← show m.off 0 = 2*m.δ by simp [off],
      ← sum_range_sub' (fun j => E (m.off j))]
    refine sum_le_sum (fun j _ => ?_)
    rw [show m.off (j+1) = m.off j + m.δ by unfold off; push_cast; ring]
    exact (m.decay _).2
  · have hu : F 0 - F m.k ≤ 1 := by
      refine (sub_le_self _ (E_pos _).le).trans ?_
      exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) m.pos.le))
    apply le_trans _ hu
    rw [← sum_range_sub' F]
    refine sum_le_sum (fun j _ => ?_)
    rw [hf,h]
    exact (m.decay _).1

theorem interval_lower {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x)
    {h : ℝ} {n : ℕ} (he : m.δ * n = h) (hn : 1 ≤ n) (hk : n ≤ m.k)
    {z b : ℝ} (hpos : ∀ x ∈ Set.Icc z (z + d*(2*h)), b ≤ f x) :
    h^d * b ≤ m.op d f z := by
  induction d generalizing z with
  | zero =>
    simpa [op_zero] using hpos z (by simp)
  | succ d ih =>
    have each (j : ℕ) (hj : j ∈ range n) : h^d * b ≤ m.op d f (z + m.off j) := by
      apply ih
      have low : 0 ≤ m.off j := mul_nonneg (by positivity) m.pos.le
      have up : m.off j ≤ 2*h := by
        rw [← he, mul_comm m.δ, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ m.pos.le
        exact_mod_cast (show j + 2 ≤ 2*n by rw [mem_range] at hj; omega)
      rintro x ⟨l,u⟩
      exact hpos x ⟨by linarith,by push_cast; linarith⟩
    rw [pow_succ',mul_assoc,op_succ,one]
    conv_lhs => lhs; rw [← he]
    rw [mul_assoc, ← nsmul_eq_mul, ← card_range n, ← sum_const]
    apply mul_le_mul_of_nonneg_left _ m.pos.le
    exact (sum_le_sum each).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun i _ _ => m.nonneg d hf _))

end Mesh
end OAI.NumberTheory.Langlands.Search.Upper
end
end

/-!
## Saturation by mesh operators

We speak of a pointwise lower bound by `c * E` "passing" if true
after applying the iterated mesh operators, in the limiting sense.
Enough different sequences of meshes are used to force saturation:
a deficit throughout any interval of positive length contributes
a definite amount on one of these sequences.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Upper

open Filter Topology Real

variable (d : ℕ)

def refineMesh {h : ℝ} (hp : 0 < h) (n : ℕ) : Mesh :=
  ⟨h / ((n:ℝ)+1), by positivity, (n+1)^2⟩

theorem refine_limit {h : ℝ} (hp : 0 < h) (z : ℝ) :
    Tendsto (fun n => (refineMesh hp n).op d E z) atTop (𝓝 (E z)) := by
  let m := refineMesh hp
  have nt : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have t : Tendsto (fun n => 2*(m n).δ) atTop (𝓝 0) := by
    simpa only [m, refineMesh, mul_zero] using (tendsto_const_nhds.div_atTop (a := h) nt).const_mul 2
  have u : Tendsto (fun n => (m n).off (m n).k) atTop atTop := by
    apply tendsto_atTop_mono _ (nt.atTop_mul_const hp)
    intro n
    dsimp [m,Mesh.off,refineMesh]
    push_cast
    field_simp
    nlinarith
  have v := (E_cont.tendsto 0 |>.comp t).sub (tendsto_exp_neg_atTop_nhds_zero.comp u)
  rw [show E 0 = 1 by simp [E], sub_zero] at v
  have ev : Tendsto (fun n => (m n).one E 0) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le v tendsto_const_nhds
      (fun n => (m n).eigen_bound.1) (fun n => (m n).eigen_bound.2)
  simp_rw [Mesh.op_E]
  simpa only [one_pow,one_mul] using (ev.pow d).mul_const (E z)

/-- Lower bound in the regimes we need. -/
def Pass (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ ⦃h : ℝ⦄ (hp : 0 < h) (z : ℝ), ∀ b < c * E z,
    ∀ᶠ n in atTop, b ≤ (refineMesh hp n).op d f z

namespace Pass

theorem exp : Pass d E 1 := by
  intro h hp z b hb
  rw [one_mul] at hb
  exact (refine_limit d hp z).eventually (le_mem_nhds hb)

variable {d} {f g : ℝ → ℝ} {c w : ℝ}

/-- Consequence of an upper bound on the iterates. -/
theorem negate (hf : ∀ (m : Mesh) (z), m.op d f z ≤ c * E z) :
    Pass d (fun z => (-1)*f z) (-c) := by
  intro h hp z b hb
  apply Eventually.of_forall
  intro n
  rw [Mesh.mul]
  linarith [hf (refineMesh hp n) z]

theorem mono (hf : Pass d f c) (le : ∀ z, f z ≤ g z) : Pass d g c := by
  intro h hp z b hb
  exact (hf hp z b hb).mono (fun n hn => hn.trans (Mesh.mono _ d le z))

theorem add (hf : Pass d f c) (hg : Pass d g w) :
    Pass d (fun z => f z + g z) (c+w) := by
  intro h hp z b hb
  obtain ⟨y,yl,yu⟩ := exists_between (show b-w*E z < c*E z by linarith)
  filter_upwards [hf hp z y yu,hg hp z (b-y) (by linarith)] with n h1 h2
  rw [Mesh.add]
  linarith

theorem scale (hf : Pass d f c) {s : ℝ} (hs : 0 < s) :
    Pass d (fun z => s * f z) (s*c) := by
  intro h hp z b hb
  rw [mul_assoc,mul_comm s] at hb
  filter_upwards [hf hp z (b/s) ((div_lt_iff₀ hs).mpr hb)] with n hn
  rw [Mesh.mul,mul_comm s]
  exact (div_le_iff₀ hs).mp hn

theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a : ι → ℝ)
    (h : ∀ i, Pass d (f i) (a i)) :
    Pass d (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    intro u hp z b hb
    rw [zero_mul] at hb
    exact Eventually.of_forall fun _ => hb.le.trans (Mesh.nonneg _ d (fun _ => le_rfl) _)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem approx (h : ∀ x < c, ∃ y > x, Pass d f y) : Pass d f c := by
  intro s sp z b hb
  obtain ⟨y, hy, h'⟩ := h (b/E z) ((div_lt_iff₀ (E_pos z)).mpr hb)
  exact h' sp z b ((div_lt_iff₀ (E_pos z)).mp hy)

theorem no_interval (hf : Pass d f c) (le : ∀ z, f z ≤ c * E z)
    {a b ε : ℝ} (ab : a < b) (ep : 0 < ε)
    (hw : ∀ z ∈ Set.Icc a b, f z + ε ≤ c * E z) : False := by
  let h := (b-a)/(2*d+1)
  have hp : 0 < h := div_pos (by linarith) (by positivity)
  have he : a + d*(2*h) ≤ b := by
    have : h * (2*d+1) = b-a := div_mul_cancel₀ _ (by positivity)
    linarith
  have gap : 0 < h^d * ε := by positivity
  have low := hf hp a (c * E a - h^d * ε / 2) (by linarith)
  have high := ((refine_limit d hp a).const_mul c).eventually
    (gt_mem_nhds (show c * E a < c * E a + h^d * ε / 2 by linarith))
  obtain ⟨n, lo, hi⟩ := (low.and high).exists
  let m := refineMesh hp n
  have pos : h^d * ε ≤ m.op d (fun z => c * E z - f z) a := by
    apply m.interval_lower d (n := n+1) (fun z => sub_nonneg.mpr (le z)) _ (by omega)
    · change n+1 ≤ (n+1)^2
      nlinarith
    · rintro z ⟨l,u⟩
      linarith [hw z ⟨l,u.trans he⟩]
    · push_cast
      exact div_mul_cancel₀ _ (by positivity)
  rw [Mesh.sub, Mesh.mul] at pos
  change c * m.op d E a < _ at hi
  change _ ≤ m.op d f a at lo
  linarith

theorem saturate (hf : Pass d f c) (le : ∀ z, f z ≤ c * E z)
    (hm : Monotone f ∨ Antitone f) (z) : f z = c * E z := by
  by_contra ne
  obtain ⟨b,l,r⟩ := exists_between ((le z).lt_of_ne ne)
  have h : ∀ᶠ x in 𝓝 z, b ≤ c * E x :=
    ((E_cont.tendsto z).const_mul c).eventually (le_mem_nhds r)
  obtain ⟨a,t,_,hat,good⟩ := exists_Icc_mem_subset_of_mem_nhds h
  rw [← mem_interior_iff_mem_nhds,interior_Icc] at hat
  obtain ⟨left,right⟩ := hat
  have ep : 0 < b-f z := sub_pos.mpr l
  rcases hm with mono|anti
  · apply hf.no_interval le left ep
    rintro x ⟨x1,x2⟩
    have : b ≤ c * E x := good ⟨x1,x2.trans right.le⟩
    linarith [mono x2]
  · apply hf.no_interval le right ep
    rintro x ⟨x1,x2⟩
    have : b ≤ c * E x := good ⟨left.le.trans x1,x2⟩
    linarith [anti x1]

end Pass

/-- Application to mass, by sign reversal. -/
theorem saturate_mass {f} (upper : ∀ (m : Mesh) (z), m.op d f z ≤ E z)
    (le : ∀ z, E z ≤ f z) (anti : Antitone f) (z) : f z = E z := by
  have p := Pass.negate (c := 1) (f := f) (d := d) (by simpa only [one_mul])
  simpa using p.saturate (fun t => by linarith [le t])
    (.inl (fun x y h => by linarith [anti h])) z

end OAI.NumberTheory.Langlands.Search.Upper
end
end

/-!
## Shortfall function

The one-minus-difference-quotient form is useful to propagate pointwise
residuals while keeping the response calculation for calls.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Upper

open Filter Topology MeasureTheory Finset

variable {ι : Type*} [Fintype ι] (V : ι → ℝ) {h : ℝ}

def phi (V : ι → ℝ) (h x : ℝ) :=
  1 - (response V x - response V (x+h)) / h

theorem phi_le (hp : 0 < h) (x) : phi V h x ≤ 1 :=
  sub_le_self 1 (div_nonneg
    (sub_nonneg.mpr (response_antitone V (le_add_of_nonneg_right hp.le))) hp.le)

theorem phi_nonneg (hp : 0 < h) (x) : 0 ≤ phi V h x := by
  have := le_of_abs_le (abs_response_sub_le V x V (x+h))
  exact sub_nonneg.mpr ((div_le_one hp).mpr (by simpa [abs_of_pos hp] using this))

theorem phi_cont : Continuous (phi V h) := by
  have c := response_continuous V
  unfold phi
  fun_prop

theorem response_high (v : ∀ i, 0 ≤ V i) {x : ℝ} (hx : 1 ≤ x) :
    response V x = 0 := by
  rw [response]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro u hu
  apply max_eq_right
  exact sub_nonpos.mpr ((sub_nonpos.mpr hx).trans
    (sum_nonneg (fun i _ => div_nonneg (hu.1 i) (v i))))

theorem phi_high (v : ∀ i, 0 ≤ V i) (hp : 0 < h) {x : ℝ} (hx : 1 ≤ x) :
    phi V h x = 1 := by
  rw [phi, response_high _ v hx, response_high _ v (show 1 ≤ x+h by linarith)]
  simp

theorem phi_slice [DecidableEq ι] (i : ι) (x : ℝ) :
    phi V h x = ∫ y in (0:ℝ)..1, phi (Function.update V i 0) h (x+y/V i) := by
  let W := Function.update V i 0
  have c := response_continuous W
  have hi (t) : IntervalIntegrable (fun y => response W (t + y / V i)) volume 0 1 :=
    (c.comp' (by fun_prop)).intervalIntegrable ..
  unfold phi
  rw [response_slice V x i,response_slice V (x+h) i]
  simp_rw [add_right_comm x _ h]
  change _ = ∫ y in (0:ℝ)..1, 1 - (response W (x+y/V i) - response W (x+h+y/V i)) / h
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (((hi _).sub (hi _)).div_const h), intervalIntegral.integral_div,
    intervalIntegral.integral_sub (hi _) (hi _)]
  simp [W]

/-- From pointwise residual bounds for every mesh,
to a call bound that passes. Here `t x` is the limiting mass of the
level at `x` as function of the offset z; `C` is call at strike a as
function of z. The dominance hypothesis is a right-sum estimate. -/
theorem call_pass (d : ℕ) (t : ℝ → ℝ → ℝ)
    (v : ∀ i, 0 ≤ V i)
    (residual : ∀ (m : Mesh) (x z : ℝ) {h : ℝ}, 0 < h →
      m.op d (fun y => E y - t x y) z ≤ phi V h x * E z)
    {a : ℝ} (ha : 0 ≤ a) (C : ℝ → ℝ)
    (dom : ∀ (z) (n : ℕ), 0 < n →
      (1/n) * ∑ j ∈ range n, t (a+(j+1)/n) z ≤ C z) :
    Pass d C (response V a) := by
  have point (x) (h : ℝ) (hp : 0 < h) : Pass d (t x) (1 - phi V h x) := by
    apply ((Pass.exp d).add (Pass.negate (fun m z => residual m x z hp))).mono
    intro z; linarith
  apply Pass.approx
  intro b hb
  have cv := (response_continuous V).tendsto a
  have hlim : Tendsto (fun n : ℕ => a + 1/n) atTop (𝓝 a) := by
    simpa only [add_zero] using (tendsto_const_nhds.div_atTop
      (a := (1:ℝ)) tendsto_natCast_atTop_atTop).const_add a
  obtain ⟨n, hn, bn⟩ := ((eventually_gt_atTop 0).and
    ((cv.comp hlim).eventually (lt_mem_nhds hb))).exists
  refine ⟨response V (a+1/n),bn,?_⟩
  have np : (0:ℝ) < n := by exact_mod_cast hn
  let h := (1:ℝ)/n
  have hp : 0 < h := by unfold h; positivity
  let x (j : ℕ) := a + ((j:ℝ)+1)/n
  have eq : h * ∑ j ∈ range n, (1 - phi V h (x j)) = response V (a+1/n) := by
    have term (j) : h * (1 - phi V h (x j)) = response V (x j) - response V (x (j+1)) := by
      rw [phi, sub_sub_cancel, show x (j+1) = x j + h by dsimp [x,h]; push_cast; ring]
      field_simp
    have high : 1 ≤ x n := by
      dsimp only [x]
      rw [add_div,div_self np.ne']
      linarith [show 0 < (1:ℝ)/n by positivity]
    rw [mul_sum]
    simp_rw [term]
    rw [sum_range_sub' (fun j => response V (x j)),response_high V v high]
    simp [x]
  rw [← eq]
  exact ((Pass.sum (range n) (fun j => t (x j)) _ (fun j => point (x j) h hp)).scale hp).mono
    (fun z => dom z n hn)

end OAI.NumberTheory.Langlands.Search.Upper
