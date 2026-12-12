module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.PathBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lenses: analytic disk hops for polynomial-cost continuation

Here in particular the radial hops argument. Split radial segment at
puncture scales; each potentially very large gap between scales
takes O(1) analytic disk hops using exponential.

Cost per disk hop will be polynomial in the inverse relative margin inside
its parameter disk. We pay margins here polynomial in the logarithmic
geometry budget.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.Jet.Lens

open Curves Kernel Set Metric
open Real (exp)

variable {A : Finset ℂ}

/-- Single disk hop straight from x to y (up to homotopy). -/
def Hop (Ω : Set ℂ) (K : ℝ) (x y : U A) : Prop :=
  ∃ (c : ℂ) (r : ℝ) (g : ℂ → ℂ) (u v : ℂ) (V : Set ℂ),
    0 < r ∧ DifferentiableOn ℂ g (ball c r) ∧ MapsTo g (ball c r) Ω ∧
    g u = x ∧ g v = y ∧
    r ≤ K * (r - dist u c) ∧ r ≤ K * (r - dist v c) ∧
    Convex ℝ V ∧ V ⊆ U A ∧ MapsTo g (segment ℝ u v) V

def Chain (Ω : Set ℂ) (K : ℝ) (n : ℕ) {x y : U A} (p : πpath x y) : Prop :=
  ∃ m ≤ n, Link (fun _ => True) (Hop Ω K) m p

namespace Chain

variable {Ω : Set ℂ} {K : ℝ} {n k : ℕ} {x y z : U A}
  {p : πpath x y} {q : πpath y z}

theorem refl : Chain Ω K n (.refl x) := ⟨0,n.zero_le,.refl⟩

theorem one (h : Hop Ω K x y) : Chain Ω K 1 (direct x y) :=
  ⟨1,le_rfl,.one h⟩

theorem mono (h : Chain Ω K n p) (hle : n ≤ k) : Chain Ω K k p := by
  obtain ⟨m,hm,h⟩ := h
  exact ⟨m,hm.trans hle,h⟩

theorem trans (hp : Chain Ω K n p) (hq : Chain Ω K k q) :
    Chain Ω K (n+k) (p.trans q) := by
  obtain ⟨m,hm,h⟩ := hp
  obtain ⟨l,hl,g⟩ := hq
  exact ⟨_,add_le_add hm hl,h.trans g trivial⟩

theorem symm (hp : Chain Ω K n p) : Chain Ω K n p.symm := by
  obtain ⟨m,hm,h⟩ := hp
  refine ⟨m,hm,h.symm ?_⟩
  rintro x y ⟨c,r,g,u,v,V,rpos,d,f,hx,hy,hu,hv,hV,sub,w⟩
  exact ⟨c,r,g,v,u,V,rpos,d,f,hy,hx,hv,hu,hV,sub,by rwa [segment_symm]⟩

theorem symm_dir (h : Chain Ω K n (direct x y)) :
    Chain Ω K n (direct y x) := direct_symm x y ▸ h.symm

end Chain

/-- Pay once per cell to propagate a condition. -/
theorem flood {I X : Type*} [Fintype I] [TopologicalSpace X] [PreconnectedSpace X]
    (S : I → Set X) (cls : ∀ i, IsClosed (S i))
    (cov : ∀ x : X, ∃ i, x ∈ S i)
    (P : ℕ → X → Prop) (init : ∃ x, P 0 x)
    (step : ∀ n x y i, x ∈ S i → y ∈ S i → P n x → P (n+1) y)
    (y : X) : P (Fintype.card I) y := by
  classical
  by_contra bad
  obtain ⟨x,hx⟩ := init
  obtain ⟨i,hi⟩ := cov x
  obtain ⟨j,hj⟩ := cov y
  let R (n) := Finset.univ.filter fun i => ∃ z ∈ S i, P n z
  have mem {n i} : i ∈ R n ↔ ∃ z ∈ S i, P n z := by simp [R]
  have mono (z) {n m} (hn : P n z) (hle : n ≤ m) : P m z := by
    induction m, hle using Nat.le_induction with
    | base => exact hn
    | succ _ _ ih =>
      obtain ⟨_, hz⟩ := cov z
      exact step _ _ _ _ hz hz ih
  have large (n : ℕ) (hn : n ≤ Fintype.card I) : n < (R n).card := by
    induction n with
    | zero => exact Finset.card_pos.mpr ⟨i, mem.mpr ⟨x,hi,hx⟩⟩
    | succ n ih =>
      refine lt_of_le_of_lt (ih (by omega)) (Finset.card_lt_card ⟨?_,?_⟩)
      · intro k hk
        obtain ⟨z,hz,hp⟩ := mem.mp hk
        exact mem.mpr ⟨z,hz,step n z z k hz hz hp⟩
      intro stuck
      have ir : i ∈ R n := mem.mpr ⟨x,hi,mono x hx n.zero_le⟩
      have jr : j ∈ (R n)ᶜ := Finset.mem_compl.mpr fun h => by
        obtain ⟨z,hz,hp⟩ := mem.mp h
        exact bad (mono y (step _ z y j hz hj hp) hn)
      obtain ⟨z,-,hl,hr⟩ := isPreconnected_closed_iff.mp isPreconnected_univ
        (⋃ k ∈ R n, S k) (⋃ k ∈ (R n)ᶜ, S k)
        (isClosed_biUnion_finset fun _ _ => cls _) (isClosed_biUnion_finset fun _ _ => cls _)
        (by
          intro w _
          obtain ⟨k,hk⟩ := cov w
          by_cases h : k ∈ R n
          · exact .inl (mem_biUnion h hk)
          · exact .inr (mem_biUnion (Finset.mem_compl.mpr h) hk))
        ⟨x,trivial,mem_biUnion ir hi⟩ ⟨y,trivial,mem_biUnion jr hj⟩
      simp only [mem_iUnion, exists_prop] at hl hr
      obtain ⟨k,hk,hz⟩ := hl
      obtain ⟨l,hl,hz'⟩ := hr
      obtain ⟨w,hw,hp⟩ := mem.mp hk
      exact Finset.mem_compl.mp hl (stuck (mem.mpr ⟨z,hz',step _ w z k hw hz hp⟩))
  exact (large _ le_rfl).not_ge (Finset.card_le_univ _)

def fat (A : Finset ℂ) (R : ℝ) : Set ℂ :=
  {z | ‖z‖ < 100 * R ∧ ∀ a ∈ A, (1/R) / 10000 < dist z a}

lemma open_fat (A : Finset ℂ) (R : ℝ) : IsOpen (fat A R) := by
  simp only [fat, ofPred_and, ofPred_forall]
  exact (isOpen_lt continuous_norm continuous_const).inter (isOpen_biInter_finset fun a _ =>
    isOpen_lt continuous_const (continuous_id.dist continuous_const))

lemma sub_fat {R : ℝ} (h : 0 < R) : fat A R ⊆ U A :=
  fun z hz bad => (hz.2 z bad).not_ge (by rw [dist_self]; positivity)

/-- K budget for disk hops (inverse relative margin). -/
structure Setup (A : Finset ℂ) (R K : ℝ) : Prop where
  geo : Geometry A R
  largeK : 10 ≤ K
  budget : 100000 * (Real.log R + 1) ≤ K

namespace Setup

variable {R K : ℝ} (G : Setup A R K)

include G

lemma hop_small {x y : U A} (s : ℝ)
    (lo : 1/R / 4 ≤ s) (up : s ≤ 10 * R)
    (hx : ‖(x:ℂ)‖ ≤ 10 * R)
    (hd : ∀ a ∈ A, s ≤ dist (x:ℂ) a)
    (near : dist (x:ℂ) y ≤ s/4) :
    Hop (fat A R) K x y := by
  have r := G.geo.pos
  have sp : 0 < s := lt_of_lt_of_le (by positivity) lo
  have sub : ball (x:ℂ) (s/2) ⊆ fat A R := by
    intro z hz
    rw [mem_ball] at hz
    constructor
    · rw [dist_eq_norm] at hz
      linarith [norm_le_norm_sub_add z (x:ℂ)]
    · intro a ha
      linarith [dist_triangle (x:ℂ) z a, dist_comm z (x:ℂ), hd a ha]
  rw [dist_comm] at near
  have mid {z : ℂ} (hz : dist z x ≤ s/4) :
      s/2 ≤ K * (s/2 - dist z x) := by
    calc
      _ = 2 * (s/4) := by ring
      _ ≤ _ := mul_le_mul (by linarith [G.largeK]) (by linarith) (by positivity)
        (by linarith [G.largeK])
  exact ⟨x,s/2,id,x,y,ball x (s/2),by positivity,differentiableOn_id,fun _ h => sub h,
    rfl,rfl,mid (by rw [dist_self]; positivity),mid near,convex_ball ..,
    sub.trans (sub_fat r),fun _ h => (convex_ball (x:ℂ) (s/2)).segment_subset
      (mem_ball_self (by positivity)) (mem_ball.mpr (by linarith)) h⟩

end Setup

/-! ## Radial hops -/

variable {R K l h : ℝ} {a u : ℂ} {V : Set ℂ}

structure Trail (A : Finset ℂ) (R K l h : ℝ) (a u : ℂ) (V : Set ℂ) : Prop
    extends Setup A R K where
  center : a ∈ A
  unit : ‖u‖ = 1
  conv : Convex ℝ V
  sub : V ⊆ U A
  low (s : Icc l h) : 1/R ≤ exp s
  high (s : Icc l h) : exp s ≤ 2 * R
  node (s : Icc l h) : a + exp s • u ∈ V
  sep (s : Icc l h) : ∀ b ∈ A, exp s ≤ dist (a + exp s • u) b

namespace Trail

variable (T : Trail A R K l h a u V)
include T

def point (s : Icc l h) : U A := ⟨_,T.sub (T.node s)⟩

lemma width (s t : Icc l h) :
    (t:ℝ) - s ≤ K / 1000 := by
  have r := T.geo.pos
  have lo : -Real.log R ≤ (s:ℝ) :=
    Real.exp_le_exp.mp (by simpa [Real.exp_neg,Real.exp_log r,one_div] using T.low s)
  have hi : (t:ℝ) ≤ Real.log R + 1 := Real.exp_le_exp.mp (by
    rw [Real.exp_add,Real.exp_log r,mul_comm]
    exact (T.high t).trans (mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp 1]) r.le))
  linarith [T.budget,T.largeK]

lemma near (s t : Icc l h) (hle : (s:ℝ) ≤ t) (hd : (t:ℝ) - s ≤ 1/10) :
    Chain (fat A R) K 1 (direct (T.point s) (T.point t)) := by
  have r := T.geo.pos
  refine .one (T.hop_small (exp s) (by linarith [T.low s,Real.exp_pos s])
    (by linarith [T.high s]) ?_ (T.sep s) ?_)
  · refine (norm_add_le a (exp s • u)).trans ?_
    rw [norm_smul,T.unit,mul_one,Real.norm_of_nonneg (Real.exp_nonneg _)]
    linarith [T.geo.norm_le T.center,T.high s]
  · change dist (a + _) (a + _) ≤ _
    rw [dist_comm, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
      T.unit, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle))]
    have : exp t * (9/10) ≤ exp s := by
      rw [← le_div_iff₀' (Real.exp_pos _), ← Real.exp_sub]
      linarith [Real.add_one_le_exp ((s:ℝ) - t)]
    linarith [Real.exp_pos t]

lemma annulus (s t : Icc l h)
    (gap : ∀ b ∈ A, dist a b ≤ exp s ∨ exp t ≤ dist a b)
    (z : ℂ) (lo : (s:ℝ) + 1/100 ≤ z.re) (hi : z.re + 1/100 ≤ t) :
    a + Complex.exp z * u ∈ fat A R := by
  let w := a + Complex.exp z * u
  have d : dist w a = exp z.re := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul,T.unit,mul_one,Complex.norm_exp]
  have far {x y : ℝ} (h : x + 1/100 ≤ y) : exp x + exp x / 100 ≤ exp y :=
    le_trans (by
      rw [Real.exp_add]; linarith [mul_le_mul_of_nonneg_left
          (Real.add_one_le_exp (1/100)) (Real.exp_nonneg x)]) (Real.exp_le_exp.mpr h)
  constructor
  · rw [dist_eq_norm] at d
    change ‖w‖ < _
    linarith [norm_le_norm_sub_add w a,T.geo.norm_le T.center,T.high t,far hi,Real.exp_pos z.re]
  · intro b hb
    change _ < dist w b
    rcases gap b hb with le | le
    · linarith [dist_triangle w b a,dist_comm a b,T.low s,far lo,Real.exp_pos s]
    · linarith [dist_triangle a w b,dist_comm w a,T.low s,far lo,far hi,Real.exp_pos s]

lemma across (s t : Icc l h)
    (gap : ∀ b ∈ A, dist a b ≤ exp s ∨ exp t ≤ dist a b)
    (i j : Icc l h) (lo : (s:ℝ)+(3/100) ≤ i) (mid : (i:ℝ) ≤ j)
    (hi : (j:ℝ)+(3/100) ≤ t) :
    Chain (fat A R) K 1 (direct (T.point i) (T.point j)) := by
  let c := ((s:ℝ)+(t:ℝ))/2
  let r := ((t:ℝ)-(s:ℝ))/2 - 1/100
  have margin (x : ℝ) (hx : (i:ℝ) ≤ x) (hx' : x ≤ (j:ℝ)) :
      r ≤ K * (r - dist (x:ℂ) (c:ℂ)) := by
    have d : dist (x:ℂ) (c:ℂ) ≤ r - 1/100 := by
      rw [dist_eq_norm, ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
      unfold c r
      constructor <;> linarith
    have bound : r ≤ K * (1/100) := by unfold r; linarith [T.width s t,T.largeK]
    exact bound.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith [T.largeK]))
  let g (z : ℂ) := a + Complex.exp z * u
  have eq (k : Icc l h) : g (k:ℝ) = T.point k := by
    rw [show g _ = a + _ from rfl, ← Complex.ofReal_exp]
    rfl
  refine .one ⟨c,r,g,(i:ℝ),(j:ℝ),V,by unfold r; linarith,by unfold g; fun_prop,
    ?_,eq i,eq j,margin _ le_rfl mid,margin _ mid le_rfl,T.conv,T.sub,?_⟩
  · intro z hz
    rw [mem_ball,dist_eq_norm] at hz
    have w := abs_lt.mp ((Complex.abs_re_le_norm (z - c)).trans_lt hz)
    rw [Complex.sub_re,Complex.ofReal_re] at w
    unfold c r at w
    exact T.annulus s t gap z (by linarith) (by linarith)
  · rintro z ⟨d,e,dpos,epos,de,rfl⟩
    let k : Icc l h := ⟨d * i + e * j, convex_Icc l h i.prop j.prop dpos epos de⟩
    have ez : d • ((i:ℝ):ℂ) + e • ((j:ℝ):ℂ) = (k:ℝ) := by
      simp [k,Complex.real_smul]
    rw [ez,eq]
    exact T.node k

lemma concat {s t v : Icc l h} {n m : ℕ}
    (f : Chain (fat A R) K n (direct (T.point s) (T.point t)))
    (g : Chain (fat A R) K m (direct (T.point t) (T.point v))) :
    Chain (fat A R) K (n+m) (direct (T.point s) (T.point v)) := by
  rw [← direct_trans (y := T.point t) T.conv T.sub (T.node s) (T.node t) (T.node v)]
  exact f.trans g

lemma through (s t : Icc l h) (hle : (s:ℝ) ≤ t)
    (gap : ∀ b ∈ A, dist a b ≤ exp s ∨ exp t ≤ dist a b) :
    Chain (fat A R) K 3 (direct (T.point s) (T.point t)) := by
  rcases le_or_gt ((t:ℝ) - s) (1/10) with d | d
  · exact (T.near s t hle d).mono (by decide)
  have lo := s.prop.1
  have hi := t.prop.2
  let i : Icc l h := ⟨s + (3/100:ℝ), by constructor <;> linarith⟩
  let j : Icc l h := ⟨t - (3/100:ℝ), by constructor <;> linarith⟩
  have ie : (i:ℝ) = s + 3/100 := rfl
  have je : (j:ℝ) = t - 3/100 := rfl
  exact T.concat (T.near s i (by linarith) (by linarith))
    (T.concat (T.across s t gap i j (by linarith) (by linarith) (by linarith))
      (T.near j t (by linarith) (by linarith)))

theorem chain (s t : Icc l h) :
    Chain (fat A R) K (2^A.card * 3) (direct (T.point s) (T.point t)) := by
  let S (i : Set A) := {x : Icc l h |
    (∀ b ∈ i, dist a b ≤ exp x) ∧ (∀ b ∈ iᶜ, exp x ≤ dist a b)}
  have gap {i} {x y} (hx : x ∈ S i) (hy : y ∈ S i) (b) (hb : b ∈ A) :
      dist a b ≤ exp x ∨ exp y ≤ dist a b :=
    (em ((⟨b,hb⟩ : A) ∈ i)).imp (hx.1 _) (hy.2 _)
  rw [← Fintype.card_coe, ← Fintype.card_set]
  have : PreconnectedSpace (Icc l h) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  refine flood S ?_ ?_ (fun n x => Chain (fat A R) K (n * 3)
    (direct (T.point s) (T.point x))) ⟨s,by rw [direct_refl]; exact .refl⟩ ?_ t
  · intro i
    simp only [S,ofPred_and,ofPred_forall]
    exact (isClosed_biInter fun _ _ => isClosed_le continuous_const
      continuous_subtype_val.rexp).inter (isClosed_biInter fun _ _ =>
      isClosed_le continuous_subtype_val.rexp continuous_const)
  · intro x
    exact ⟨{b | dist a b ≤ exp x},fun _ => id,fun _ hb => le_of_not_ge hb⟩
  · intro n x y i hx hy p
    rw [Nat.succ_mul]
    refine T.concat p ?_
    rcases le_total (x:ℝ) y with le | le
    · exact T.through x y le (gap hx hy)
    exact (T.through y x le (gap hy hx)).symm_dir

end Trail

theorem Setup.radial (G : Setup A R K) {d e : ℝ} (lo : 1/R ≤ d)
    (le : d ≤ e) (hi : e ≤ 2 * R) (ha : a ∈ A) (un : ‖u‖ = 1)
    {x y : U A} (hx : (x:ℂ) = a + d • u) (hy : (y:ℂ) = a + e • u)
    (conv : Convex ℝ V) (sub : V ⊆ U A) (vx : (x:ℂ) ∈ V) (vy : (y:ℂ) ∈ V)
    (sep : ∀ z ∈ V, ∀ b ∈ A, dist z a ≤ dist z b) :
    Chain (fat A R) K (2^A.card * 3) (direct x y) := by
  let I := Icc (Real.log d) (Real.log e)
  have r := G.geo.pos
  have dp := lt_of_lt_of_le (by positivity) lo
  have ep := dp.trans_le le
  have ls := Real.log_le_log dp le
  have ds (s : I) : d ≤ exp s := (Real.log_le_iff_le_exp dp).mp s.prop.1
  have se (s : I) : exp s ≤ e := (Real.le_log_iff_exp_le ep).mp s.prop.2
  rw [hx] at vx
  rw [hy] at vy
  have node (s : I) : a + exp s • u ∈ V := by
    obtain ⟨p,q,hp,hq,pq,eq⟩ : exp s ∈ segment ℝ d e := by
      rw [segment_eq_Icc le]
      exact ⟨ds s,se s⟩
    have := conv vx vy hp hq pq
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,pq,one_smul,
      ← smul_assoc, ← smul_assoc, ← add_smul,eq] at this
    exact this
  have T : Trail A R K (Real.log d) (Real.log e) a u V :=
    ⟨G,ha,un,conv,sub,fun s => lo.trans (ds s),fun s => (se s).trans hi,node,
      fun s b hb => le_trans (by
        rw [dist_eq_norm,add_sub_cancel_left,norm_smul,un,mul_one,
          Real.norm_of_nonneg (Real.exp_nonneg _)]) (sep _ (node s) b hb)⟩
  have px : x = T.point ⟨_,le_rfl,ls⟩ := Subtype.ext (by simp [Trail.point,Real.exp_log dp,hx])
  have py : y = T.point ⟨_,ls,le_rfl⟩ := Subtype.ext (by simp [Trail.point,Real.exp_log ep,hy])
  rw [px,py]
  exact T.chain _ _

/-! ## Cell covering method -/

def Patch (Ω : Set ℂ) (K : ℝ) (n : ℕ) (clip : U A → U A) (S : Set ℂ) : Prop :=
  ∀ x y : U A, (x:ℂ) ∈ S → (y:ℂ) ∈ S →
    ∃ V : Set ℂ, Convex ℝ V ∧ V ⊆ U A ∧
      (x:ℂ) ∈ V ∧ (clip x:ℂ) ∈ V ∧ (y:ℂ) ∈ V ∧ (clip y:ℂ) ∈ V ∧
      Chain Ω K n (direct (clip x) (clip y))

namespace Patch

open Path.Homotopic.Quotient

variable {Ω : Set ℂ} {n : ℕ} {clip : U A → U A} {S : Set ℂ} {x y z : U A}

def move (clip : U A → U A) (p : πpath x y) : πpath (clip x) (clip y) :=
  (direct (clip x) x).trans (p.trans (direct y (clip y)))

lemma move_trans (p : πpath x y) (q : πpath y z) :
    move clip (p.trans q) = (move clip p).trans (move clip q) := by
  simp only [move, trans_assoc]
  rw [← direct_symm y (clip y), πpath.trans_symm_trans]

lemma move_refl : move clip (.refl x) = .refl (clip x) := by
  rw [move,refl_trans,← direct_symm (clip x) x]
  simp

lemma cost (patch : Patch Ω K n clip S) (hx : (x:ℂ) ∈ S) (hy : (y:ℂ) ∈ S) :
    Chain Ω K n (move clip (direct x y)) := by
  obtain ⟨_,cv,sub,vx,ux,vy,uy,h⟩ := patch x y hx hy
  rw [move,direct_trans cv sub vx vy uy,direct_trans cv sub ux vx uy]
  exact h

lemma cost_segment {I : Type*} [Fintype I] (S : I → Set ℂ)
    (cov : ∀ t : U A, ∃ i, (t:ℂ) ∈ S i) (cls : ∀ i, IsClosed (S i))
    (patch : ∀ i, Patch Ω K n clip (S i))
    (seg : segment ℝ (x:ℂ) y ⊆ U A) :
    Chain Ω K (Fintype.card I * n) (move clip (direct x y)) := by
  let X := segment ℝ (x:ℂ) y
  let val (u : X) : U A := ⟨_,seg u.prop⟩
  have cv : Convex ℝ X := convex_segment ..
  have : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp cv.isPreconnected
  have vx : (x:ℂ) ∈ X := left_mem_segment ..
  refine flood (X := X) (fun i => Subtype.val ⁻¹' S i)
    (fun i => (cls i).preimage continuous_subtype_val) (fun u => cov (val u))
    (fun k u => Chain Ω K (k*n) (move clip (direct x (val u))))
    ⟨⟨_,vx⟩,?_⟩ ?_ ⟨_,right_mem_segment ..⟩
  · change Chain _ _ _ (move _ (direct x x))
    rw [direct_refl,move_refl]
    exact .refl
  · intro k u v i hu hv h
    rw [← direct_trans (y := val u) cv seg vx u.prop v.prop, move_trans, Nat.succ_mul]
    exact h.trans ((patch i).cost hu hv)

theorem walk {I : Type*} [Fintype I] (S : I → Set ℂ)
    (cov : ∀ t : U A, ∃ i, (t:ℂ) ∈ S i) (cls : ∀ i, IsClosed (S i))
    (patch : ∀ i, Patch Ω K n clip (S i))
    (fx : clip x = x) (fy : clip y = y)
    {p : πpath x y} {k : ℕ} (hp : Walk k p) :
    Chain Ω K (k * (Fintype.card I * n)) p := by
  have aux : Chain Ω K (k * (Fintype.card I * n)) (move clip p) := by
    clear fy
    induction hp with
    | refl => rw [move_refl]; exact .refl
    | step _ _ e ih =>
      rw [Nat.succ_mul, move_trans]
      exact ih.trans (cost_segment S cov cls patch e)
  rwa [move,fx,fy,direct_refl,direct_refl,trans_refl,refl_trans] at aux

end Patch

end OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.Jet.Lens
