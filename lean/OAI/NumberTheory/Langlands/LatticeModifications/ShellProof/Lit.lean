module

public import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.PlayProof
public import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.Test
import OAI.NumberTheory.Langlands.LatticeModifications.RipeAPI

/-!
# Lit experiments and calibration bounds
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.ShellProof
open Period Traj EN Digit Compression ArithmeticIntersections.Meters

/-- Bundle of closure dependencies. -/
class Deps : Prop where
  digit : Digit.API
  band : BandClass
  base : ShellBaseAPI
  padding : EmPaddingTheorem
  patch : PatchAPI
  framed : ∀ n : ℕ, ∀ [Fact n.Prime], Fr.API n
attribute [scoped instance] Deps.digit Deps.band Deps.base Deps.padding Deps.patch Deps.framed

open Real
variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Geo finiteKit} {P : PhysicalModel p H} {w : ℝ}
    {M : Lab finiteKit} {z : Msg ι Unit M}
    {m : Micro} {K : ℝ}
    {E F : Env p ι} {T : Traj p ι} {a : Bool → ℝ → Fr p ι}
    {x y : State H E.lab.lab} {s t : ℝ}
    [Deps]

structure Setup (m : Micro) (K : ℝ) (P : PhysicalModel p H) (w : ℝ) (z : Msg ι Unit M) : Prop where
  large : Large m
  k : Player P w
  hz : RipeAt m K z

structure Spot (m : Micro) (K : ℝ) (P : PhysicalModel p H) (w : ℝ) (z : Msg ι Unit M)
    (E : Env p ι) (a : Bool → ℝ → Fr p ι) : Prop extends Setup m K P w z where
  bracket : E.Bracket K (a false) (a true)

structure Lit (P : PhysicalModel p H) (E : Env p ι) (a : Bool → ℝ → Fr p ι)
    (t : ℝ) (x : State H E.lab.lab) : Prop where
  nonneg : 0 ≤ t
  holds : ∀ i, Holds E (a i) t
  em : ∃ u : Em H E.lab, u.state = x ∧ Between (fun i => pt P E (a i) t) u

lemma Lit.origin (k : Player P w) (hx : Lit P E a t x) : Lit P E a 0 0 := by
  have h i : Holds E (a i) 0 := (hx.holds i).mono hx.nonneg
  have q i := range k le_rfl (h i)
  simp only [Em.c_zero] at q
  exact ⟨le_rfl,h,0,rfl,(q _).2,(q _).1⟩

lemma Lit.mix (k : Player P w) (hx : Lit P E a s x) (hy : Lit P E a t y) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) : Lit P E a ((1-r)*s+r*t) (interp x y r) := by
  obtain ⟨u,rfl,ux⟩ := hx.em
  obtain ⟨v,rfl,vy⟩ := hy.em
  have j i := interp_pt k hx.nonneg hy.nonneg (hx.holds i) (hy.holds i) hr hr'
  refine ⟨add_nonneg (mul_nonneg (by linarith) hx.nonneg) (mul_nonneg hr hy.nonneg), ?_,
    interp u v r, Em.state_interp .., (j _).ge.trans (Em.interp_mono ux.1 vy.1 r),
    (Em.interp_mono ux.2 vy.2 r).trans (j _).le⟩
  intro i
  rcases le_total t s with e|e
  · exact (hx.holds i).mono (by nlinarith)
  · exact (hy.holds i).mono (by nlinarith)

lemma Setup.ok (h : Setup m K P w z) (hx : Lit P E a t x) :
    OK w z E.dest t x := by
  obtain ⟨u,rfl,ux⟩ := hx.em
  have j i := range h.k hx.nonneg (hx.holds i)
  exact ⟨h.k.good,h.hz.valid,mark E,(Em.caps_iff ..).mpr
    ⟨hx.nonneg,(j _).1.trans ux.1,ux.2.trans (j _).2⟩⟩

omit [Deps] in
lemma short (t : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r*t ≤ d := by
  rcases le_or_gt t d with h|h
  · exact ⟨1,by simp [h]⟩
  · exact ⟨d/t,div_pos hd (hd.trans h),
      (div_le_one (hd.trans h)).mpr h.le,(div_mul_cancel₀ _ (hd.trans h).ne').le⟩

namespace Spot
variable (c : Spot m K P w z E a)
include c

theorem low (hx : Lit P E a t x) :
    cost z E.dest t x ≤ m.soot ^ 32 * t * w := by
  obtain ⟨F,f,th,d,hd,H₁,H₂⟩ := c.bracket
  obtain ⟨r,hr,r1,rt⟩ := short t hd
  have z0 := hx.origin c.k
  have hx' := z0.mix c.k hx hr.le r1
  have j := ((c.toSetup.ok z0).pairs (c.toSetup.ok hx)).concave hr.le r1
  rw [((c.toSetup.ok z0).calib.zero rfl).2.2] at j
  simp only [mul_zero, zero_add] at hx' j
  have holds : ∀ i, Holds F (a i) (r*t) := by
    rintro (_|_)
    exacts [H₁.mono rt,H₂.mono rt]
  obtain ⟨u,eq,b⟩ := hx'.em
  obtain ⟨v,l,ref⟩ := transfer c.k f hx'.nonneg holds u b
  have hv : Lit P F a (r*t) v.state := ⟨hx'.nonneg,holds,v,rfl,l⟩
  have ok := c.toSetup.ok hv
  have lb := (PatchAPI.laws.single c.large.accuracy c.large.size
    (patch c.large.big c.hz H₁.le th) c.k.good ok.caps).1
  rw [inv_inv] at lb
  rw [← eq,(ok.structural.precision (mark E) ref).2.2] at j
  exact le_of_mul_le_mul_left (j.trans (lb.trans (le_of_eq (by ring)))) hr

theorem cheap (hx : Lit P E a t x) :
    cost z E.dest t x ≤ m.soot * t * w :=
  (c.low hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right c.large.low hx.nonneg) c.k.good.pos.le)

lemma dist_sq (hx : Lit P E a t x) :
    dist x 0 ^ 2 ≤ t * lon x := by
  obtain ⟨u,rfl,_⟩ := hx.em
  obtain ⟨ht,lo,hi⟩ := (Em.caps_iff ..).mp (c.toSetup.ok hx).caps
  rw [Em.c_zero] at lo
  let := c.k.good.split
  let := c.k.good.control
  have h := EmCore.ordered_sq ht lo (by rwa [Em.translate_origin])
  rw [dist_comm]
  rw [← Em.dist_state] at h
  simpa only [Em.state_zero, lon_zero, sub_zero] using h

lemma gap : z.disp H w - z.net H w ≤ m.lg ^ 3 := by
  have th := c.k.good.thermal
  have corr : correction H w z ≤ 0 := Finset.sum_nonpos (fun _ _ => th.nonpos _)
  have dim := c.hz.dim_le
  rw [Nat.card_eq_fintype_card] at dim
  have u : 1 ≤ m.lg := le_trans (one_le_pow₀ (by norm_num)) c.large.big
  have h : Fintype.card ι * (-cLen H w) ≤ m.lg ^ 2 := by
    rw [sq]
    exact mul_le_mul dim (by linarith [th.len_lower,c.large.thermal])
      (neg_nonneg.mpr th.len_nonpos) (by linarith)
  unfold Msg.disp Msg.net
  exact le_trans (by linarith) (pow_le_pow_right₀ u (show 2 ≤ 3 by decide))

lemma reduced (hx : Lit P E a t x) :
    red z E.dest t x ≤ m.lg ^ 120 * t * √w := by
  apply c.large.red hx.nonneg c.k.good.pos c.gap c.hz.size (c.cheap hx)
  rw [(c.toSetup.ok hx).calib.reduced, c.k.good.rate, calSq, calLen,
    E.cal_eq c.hz.valid, E.backLen_eq c.hz.valid]
  linear_combination c.dist_sq hx

lemma ceiling :
    z.disp H w - E.base + Fr.rate E.g (a true) + m.soot ≤ m.lg ^ 14 := by
  refine c.large.norm (c.hz.disp c.k.good c.large.thermal).2 ?_
  let T : Traj p ι := ⟨E.Λ,a true⟩
  rw [E.rate_eq (T := T) rfl, add_sub_cancel_right]
  refine (le_abs_self _).trans (mean c.hz ?_)
  obtain ⟨F,f,th,d,hd,_,b⟩ := c.bracket
  exact ⟨d,hd,Env.Bounds.test (E := F) ⟨f.eq.symm,b⟩ th⟩

lemma ceiling_test (hx : Lit P E a t x) :
    calPair w z E.dest t x 0 0 ≤
      (z.disp H w - E.base + Fr.rate E.g (a true)) * t ^ 2 * w := by
  obtain ⟨u,rfl,b⟩ := hx.em
  have l := lon_le b.2
  rw [state c.k hx.nonneg (hx.holds _), length c.k hx.nonneg (hx.holds _)] at l
  rw [calPair, E.cal_eq c.hz.valid]
  have ht := hx.nonneg
  linear_combination c.dist_sq hx + t*l

lemma pair_aux (hx : Lit P E a t x) (hy : Lit P E a s y) {u : ℝ} (ht : t ≤ u) (hs : s ≤ u)
    (b : calPair w z E.dest t x s y ≤ m.lg ^ 14 * u ^ 2 * w ∨
      dist (compress z E.dest t x) (compress z E.dest s y) ^ 2 ≤
        4 * (m.lg ^ 14 * u ^ 2 * w)) :
    |dist (compress z E.dest t x) (compress z E.dest s y) ^ 2 -
      calPair w z E.dest t x s y| ≤ m.soot * u ^ 2 * w := by
  refine c.large.pair_sq (hx.nonneg.trans ht) c.k.good.pos c.hz.size
    (((c.toSetup.ok hx).pairs (c.toSetup.ok hy)).pair ht hs (by positivity) ?_) b
  rw [show (t+s)/2 = (1-1/2)*t+1/2*s by ring]
  have hw := c.k.good.pos
  refine (c.low (hx.mix c.k hy (by norm_num) (by norm_num))).trans ?_
  gcongr
  linarith

lemma norm_test (hx : Lit P E a t x) :
    |dist (compress z E.dest t x) 0 ^ 2 - calPair w z E.dest t x 0 0| ≤ m.soot * t ^ 2 * w := by
  have o := hx.origin c.k
  have h := c.pair_aux hx o le_rfl hx.nonneg (.inl ((c.ceiling_test hx).trans (by
    have hw := c.k.good.pos
    gcongr
    linarith [c.ceiling,m.soot_pos])))
  rwa [((c.toSetup.ok o).calib.zero rfl).2.1] at h

lemma bound (hx : Lit P E a t x) :
    dist (compress z E.dest t x) 0 ^ 2 ≤
    (z.disp H w - E.base + Fr.rate E.g (a true) + m.soot) * t ^ 2 * w := by
  linear_combination c.ceiling_test hx + (abs_le.mp (c.norm_test hx)).2

lemma norm_le (hx : Lit P E a t x) {u : ℝ} (hu : t ≤ u) :
    dist (compress z E.dest t x) 0 ^ 2 ≤ m.lg ^ 14 * u ^ 2 * w := by
  have hw := c.k.good.pos
  have ht := hx.nonneg
  refine (c.bound hx).trans ?_
  gcongr
  exact c.ceiling

lemma pair (hx : Lit P E a t x) (hy : Lit P E a s y) :
    |dist (compress z E.dest t x) (compress z E.dest s y) ^ 2 -
      calPair w z E.dest t x s y| ≤ m.soot * (max t s) ^ 2 * w := by
  refine c.pair_aux hx hy (le_max_left ..) (le_max_right ..) (.inr ?_)
  refine (pow_le_pow_left₀ dist_nonneg (dist_triangle_right _ _ 0) 2).trans ?_
  nlinarith [c.norm_le hx (le_max_left t s),c.norm_le hy (le_max_right t s)]

lemma radial (hx : Lit P E a t x) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    dist (compress z E.dest (r*t) (interp 0 x r))
      (interp 0 (compress z E.dest t x) r) ≤ m.soot ^ 2 * (r*t) * √w := by
  have o := hx.origin c.k
  have mo := c.toSetup.ok o
  have l := o.mix c.k hx hr.1 hr.2
  have j := ((mo.pairs (c.toSetup.ok hx)).chord hr.1 hr.2).trans
    (c.large.chord l.nonneg c.k.good.pos (c.low l))
  rwa [(mo.calib.zero rfl).2.1,mul_zero,zero_add] at j

end Spot

end OAI.NumberTheory.Langlands.LatticeModifications.ShellProof
