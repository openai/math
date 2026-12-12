module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Sign cells above a base

Geometric step of real quantifier elimination for fixed dimension. Classical
cylindrical projection, here tracking persistence of sign rows rather than
the full homeomorphism type. No genericity or squarefree assumptions.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Semialgebraic.Fiber
open Polynomial Filter Topology Set SignType
open scoped NNReal

variable {B ι κ : Type*} [TopologicalSpace B]

/-- A family of univariate polynomials over B varying continuously with
constant degree (in particular, either zero throughout, or never zero). -/
structure Stable (p : B → ℝ[X]) : Prop where
  coeff (k : ℕ) : Continuous (fun b => (p b).coeff k)
  degree (a b : B) : (p a).degree = (p b).degree

/-- Sign guard: on the locus of zeros of a nonzero selector polynomial
(the *root locus*), the sign of the given polynomial is locally constant. -/
def Guard (q p : B → ℝ[X]) : Prop :=
  ∀ (a : B), q a ≠ 0 → ∀ x, (q a).eval x = 0 →
  ∀ᶠ z : B × ℝ in 𝓝 (a,x), (q z.1).eval z.2 = 0 →
    sign ((p z.1).eval z.2) = sign ((p a).eval x)

/-- The sign row of a point. -/
def row (p : ι → B → ℝ[X]) (a : B) (x : ℝ) : ι → SignType :=
  fun i => sign ((p i a).eval x)

/-- Selector roots hit all sign cells. Selector family contains the test
family (up to indexing). Test family is closed under taking derivative
unless zero derivative. -/
structure System (p : ι → B → ℝ[X]) (q : κ → B → ℝ[X]) : Prop where
  stable (j : κ) : Stable (q j)
  guard (j : κ) (i : ι) : Guard (q j) (p i)
  sub (i : ι) : ∃ j, p i = q j
  deriv (i : ι) : (∀ b, derivative (p i b) = 0) ∨ ∃ j, ∀ b, derivative (p i b) = p j b
  hit (a : B) (x : ℝ) : ∃ j y, q j a ≠ 0 ∧ (q j a).eval y = 0 ∧ row p a y = row p a x

namespace Stable
variable {p : B → ℝ[X]}

lemma zero_iff (h : Stable p) (a b : B) : p a = 0 ↔ p b = 0 := by
  rw [← degree_eq_bot, ← degree_eq_bot, h.degree a b]

lemma natDegree (h : Stable p) (a b : B) : (p a).natDegree = (p b).natDegree :=
  by rw [Polynomial.natDegree, Polynomial.natDegree, h.degree a b]

lemma eval (h : Stable p) : Continuous (fun z : B × ℝ => (p z.1).eval z.2) := by
  cases isEmpty_or_nonempty B with
  | inl _ => exact continuous_iff_continuousAt.mpr fun x => isEmptyElim x.1
  | inr he =>
    obtain ⟨a⟩ := he
    have e (b : B) (x : ℝ) := eval_eq_sum_range' (p := p b)
      (show (p b).natDegree < (p a).natDegree + 1 from Nat.lt_succ_of_le (h.natDegree b a).le) x
    simp_rw [e]
    exact continuous_finsetSum _ fun k _ =>
      ((h.coeff k).comp continuous_fst).mul (continuous_snd.pow _)

-- The root locus is closed over B and locally bounded. This gives a
-- convenient closed projection lemma for predicates on the locus.
private lemma bound (h : Stable p) {a : B} (ha : p a ≠ 0) :
    ∃ K : Set ℝ, IsCompact K ∧ ∀ᶠ b in 𝓝 a, ∀ x, (p b).eval x = 0 → x ∈ K := by
  have hc : Continuous (fun b => (p b).cauchyBound) := by
    have n (b : B) : p b ≠ 0 := (h.zero_iff b a).not.mpr ha
    have lc : Continuous (fun b => (p b).leadingCoeff) := by
      refine (h.coeff (p a).natDegree).congr ?_
      exact fun b => by rw [h.natDegree a b]; rfl
    have num : Continuous (fun b =>
        (Finset.range (p b).natDegree).sup (fun k => ‖(p b).coeff k‖₊)) := by
      have : Continuous (fun b =>
          (Finset.range (p a).natDegree).sup (fun k => ‖(p b).coeff k‖₊)) :=
        Continuous.finset_sup_apply fun k _ => (h.coeff k).nnnorm
      exact this.congr fun b => by rw [h.natDegree a b]
    exact (num.div lc.nnnorm (by simpa using n)).add continuous_const
  refine ⟨Metric.closedBall 0 ((p a).cauchyBound + 1), isCompact_closedBall .., ?_⟩
  filter_upwards [hc.continuousAt.eventually
    (gt_mem_nhds (show (p a).cauchyBound < (p a).cauchyBound + 1 from lt_add_one _))]
    with b hb x hx
  have hr : ‖x‖₊ < (p b).cauchyBound :=
    IsRoot.norm_lt_cauchyBound ((h.zero_iff b a).not.mpr ha) hx
  have : ‖x‖₊ < (p a).cauchyBound + 1 := hr.trans hb
  rw [Metric.mem_closedBall, dist_zero_right]
  exact_mod_cast this.le

end Stable

section System
variable {p : ι → B → ℝ[X]} {q : κ → B → ℝ[X]}
variable (h : System p q)
include h

lemma System.st (i : ι) : Stable (p i) :=
  (h.sub i).elim fun j hj => hj ▸ h.stable j

omit h in
private lemma stable_sign (z : ℝ) (hz : z ≠ 0) :
    ∀ᶠ y in 𝓝 z, sign y = sign z := by
  rcases lt_or_gt_of_ne hz with hz|hz
  · exact (gt_mem_nhds hz).mono fun y hy => (sign_neg hy).trans (sign_neg hz).symm
  · exact (lt_mem_nhds hz).mono fun y hy => (sign_pos hy).trans (sign_pos hz).symm

lemma System.guard_row [Finite ι] (j : κ) {a : B} {x : ℝ}
    (hq : q j a ≠ 0) (hx : (q j a).eval x = 0) :
    ∀ᶠ z in 𝓝 (a,x), (q j z.1).eval z.2 = 0 → row p z.1 z.2 = row p a x := by
  filter_upwards [eventually_all.mpr fun i => h.guard j i a hq x hx] with z hz he
  exact funext fun i => hz i he

-- Projection of each cell is closed: no new sign rows appear nearby.
lemma System.no_new [Finite ι] [Finite κ] (a : B) :
    ∀ᶠ b in 𝓝 a, range (row p b) ⊆ range (row p a) := by
  have aux (j : κ) :
      ∀ᶠ b in 𝓝 a, q j b ≠ 0 → ∀ y, (q j b).eval y = 0 → row p b y ∈ range (row p a) := by
    by_cases hn : q j a = 0
    · exact Eventually.of_forall fun b hb => (hb (((h.stable j).zero_iff b a).mpr hn)).elim
    obtain ⟨K,hK,hbound⟩ := (h.stable j).bound hn
    have claim : ∀ᶠ b in 𝓝 a, ∀ y ∈ K, (q j b).eval y = 0 → row p b y ∈ range (row p a) := by
      apply hK.eventually_forall_of_forall_eventually
      intro x _
      by_cases hx : (q j a).eval x = 0
      · exact (h.guard_row j hn hx).mono fun _ he he0 => ⟨x,(he he0).symm⟩
      · filter_upwards [((h.stable j).eval.continuousAt (x := (a,x))).eventually_ne hx]
        exact fun _ hne he0 => (hne he0).elim
    filter_upwards [claim,hbound] with b hb hb' _ y hy
    exact hb y (hb' y hy) hy
  filter_upwards [eventually_all.mpr aux] with b hb
  rintro _ ⟨x,rfl⟩
  obtain ⟨j,y,hn,hy,e⟩ := h.hit b x
  rw [← e]
  exact hb j hn y hy

omit h in
private lemma persists {p : B → ℝ[X]} (hp : Stable p) {a : B} {x : ℝ}
    (hx : (p a).eval x = 0) (hs : (derivative (p a)).eval x ≠ 0)
    {P : B → ℝ → Prop} (hP : ∀ᶠ z in 𝓝 (a,x), (p z.1).eval z.2 = 0 → P z.1 z.2) :
    ∀ᶠ b in 𝓝 a, ∃ y, P b y := by
  rw [nhds_prod_eq] at hP
  obtain ⟨S,hS,T,hT,hST⟩ := mem_prod_iff.mp hP
  obtain ⟨l,u,hlu,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hT
  have hl : Ioo l u ∈ 𝓝 x := Ioo_mem_nhds hlu.1 hlu.2
  obtain ⟨y,hy,hy'⟩ : ∃ y ∈ Ioo l u, (p a).eval y < 0 := by
    by_contra! H
    have hm : IsLocalMin (fun t => (p a).eval t) x :=
      eventually_of_mem hl fun y hy => hx.trans_le (H y hy)
    exact hs (by simpa [Polynomial.deriv] using hm.deriv_eq_zero)
  obtain ⟨z,hz,hz'⟩ : ∃ z ∈ Ioo l u, 0 < (p a).eval z := by
    by_contra! H
    have hm : IsLocalMax (fun t => (p a).eval t) x :=
      eventually_of_mem hl fun z hz => (H z hz).trans hx.ge
    exact hs (by simpa [Polynomial.deriv] using hm.deriv_eq_zero)
  have cont (w : ℝ) : Tendsto (fun b => (p b).eval w) (𝓝 a) (𝓝 ((p a).eval w)) :=
    hp.eval.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
  filter_upwards [hS, (cont y).eventually (gt_mem_nhds hy'),
    (cont z).eventually (lt_mem_nhds hz')] with b hb hn hp'
  change (p b).eval y < 0 at hn
  change 0 < (p b).eval z at hp'
  obtain ⟨w,hw,hw0⟩ := isPreconnected_Ioo.intermediate_value hy hz
    ((p b).differentiable).continuous.continuousOn ⟨hn.le,hp'.le⟩
  exact ⟨w,hST (a := (b,w)) ⟨hb,hsub hw⟩ hw0⟩

-- Around each point the same sign row persists, even within any open
-- containing the point. Indeed if there's an active equation, choose
-- one of least degree; then derivative closure gives a simple root.
lemma System.open [Finite ι] (a : B) (x : ℝ)
    {S : Set (B × ℝ)} (hS : S ∈ 𝓝 (a,x)) :
    ∀ᶠ b in 𝓝 a, ∃ y, row p b y = row p a x ∧ (b,y) ∈ S := by
  let Z := { i | p i a ≠ 0 ∧ (p i a).eval x = 0 }
  by_cases hz : Z.Nonempty
  · obtain ⟨i,⟨hn,hx⟩,hm⟩ := Z.exists_min_image (fun i => (p i a).natDegree) (toFinite _) hz
    have hd : (p i a).natDegree ≠ 0 := by
      intro he
      rw [eq_C_of_natDegree_eq_zero he, eval_C] at hx
      exact hn (by rw [eq_C_of_natDegree_eq_zero he,hx,map_zero])
    have hne := derivative_ne_zero.mpr hd
    have hlt := natDegree_derivative_lt hd
    apply persists (h.st i) hx
    · rcases h.deriv i with h0|⟨k,hk⟩
      · exact False.elim (hne (h0 _))
      · intro e
        rw [hk] at hne hlt e
        exact hlt.not_ge (hm k ⟨hne,e⟩)
    · obtain ⟨j,hj⟩ := h.sub i
      rw [hj] at hn hx ⊢
      filter_upwards [h.guard_row j hn hx,hS] with _ hw hS'
      exact fun e => ⟨hw e,hS'⟩
  · have H : ∀ᶠ z in 𝓝 (a,x), row p z.1 z.2 = row p a x := by
      simp only [funext_iff, row, eventually_all]
      intro i
      by_cases hn : p i a = 0
      · exact Eventually.of_forall fun z => by
          rw [((h.st i).zero_iff z.1 a).mpr hn, hn, eval_zero, eval_zero]
      · exact (h.st i).eval.continuousAt.eventually
          (stable_sign _ fun e => hz ⟨i,hn,e⟩)
    have t : Tendsto (fun b => (b,x)) (𝓝 a) (𝓝 (a,x)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact (t.eventually (H.and hS)).mono fun _ hw => ⟨_,hw⟩

lemma System.clopen [Finite ι] [Finite κ] (s : ι → SignType) :
    IsClopen {a | s ∈ range (row p a)} := by
  constructor
  · constructor
    rw [isOpen_iff_mem_nhds]
    intro a ha
    exact (h.no_new a).mono fun _ hb he => ha (hb he)
  · rw [isOpen_iff_mem_nhds]
    rintro a ⟨x,rfl⟩
    exact (h.open a x (S := univ) univ_mem).mono fun b hb =>
      hb.elim fun y hy => ⟨y,hy.1⟩

lemma System.transfer [PreconnectedSpace B] [Finite ι] [Finite κ] (a b : B) (x : ℝ) :
    ∃ y, row p b y = row p a x := by
  have e := (h.clopen (row p a x)).eq_univ ⟨a,x,rfl⟩
  exact e.symm.subset (mem_univ b)

/-- Squeezing by monotonicity (cf. saturated interpolation
`OAI.NumberTheory.Transcendence.Effective.RealQE.Saturated.positive` for weak signs). -/
lemma System.fiber (a : B) (s : ι → SignType) :
    IsPreconnected {x | row p a x = s} := by
  apply OrdConnected.isPreconnected
  rw [ordConnected_iff]
  intro x hx y hy hl z hz
  change row p a x = s at hx
  change row p a y = s at hy
  change row p a z = s
  funext i
  induction n : (p i a).natDegree using Nat.strong_induction_on generalizing z i with
  | h d ih =>
    have H : (∀ z ∈ Icc x y, 0 ≤ (derivative (p i a)).eval z) ∨
        (∀ z ∈ Icc x y, (derivative (p i a)).eval z ≤ 0) := by
      by_cases h0 : derivative (p i a) = 0
      · simp [h0]
      have hd := (natDegree_derivative_lt (derivative_ne_zero.mp h0)).trans_eq n
      rcases h.deriv i with h'|⟨j,hj⟩
      · exact (h0 (h' a)).elim
      rw [hj a] at hd ⊢
      rcases le_total 0 (s j) with hs|hs
      · exact Or.inl fun t ht => sign_nonneg_iff.mp (hs.trans_eq (ih _ hd ht j rfl).symm)
      · exact Or.inr fun t ht => sign_nonpos_iff.mp ((ih _ hd ht j rfl).le.trans hs)
    have hx' : x ∈ Icc x y := left_mem_Icc.mpr hl
    have hy' : y ∈ Icc x y := right_mem_Icc.mpr hl
    have hd := (p i a).differentiable
    rcases H with H|H
    · have m := monotoneOn_of_deriv_nonneg (convex_Icc x y) hd.continuous.continuousOn
        hd.differentiableOn fun t ht => by rw [Polynomial.deriv]; exact H t (interior_subset ht)
      exact le_antisymm
        ((sign.monotone (m hz hy' hz.2)).trans_eq (congrFun hy i))
        ((congrFun hx i).ge.trans (sign.monotone (m hx' hz hz.1)))
    · have m := antitoneOn_of_deriv_nonpos (convex_Icc x y) hd.continuous.continuousOn
        hd.differentiableOn fun t ht => by rw [Polynomial.deriv]; exact H t (interior_subset ht)
      exact le_antisymm
        ((sign.monotone (m hx' hz hz.1)).trans_eq (congrFun hx i))
        ((congrFun hy i).ge.trans (sign.monotone (m hz hy' hz.2)))

lemma System.connected [PreconnectedSpace B] [Finite ι] [Finite κ] (s : ι → SignType) :
    IsPreconnected {z : B × ℝ | row p z.1 z.2 = s} := by
  rintro u v hu hv huv ⟨⟨a,x⟩,ha,hx⟩ ⟨⟨b,y⟩,hb,hy⟩
  change row p a x = s at ha
  let r (U : Set (B × ℝ)) := {a | ∃ x, row p a x = s ∧ (a,x) ∈ U}
  have op (U) (o : IsOpen U) : IsOpen (r U) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro c ⟨t,e,ht⟩
    have w := h.open c t (o.mem_nhds ht)
    rw [e] at w
    exact w
  have cov : univ ⊆ r u ∪ r v := by
    intro c _
    obtain ⟨t,e⟩ := h.transfer a c x
    rw [ha] at e
    rcases huv (a := (c,t)) e with z|z
    · exact Or.inl ⟨t,e,z⟩
    · exact Or.inr ⟨t,e,z⟩
  obtain ⟨c,-,uc,vc⟩ := isPreconnected_univ _ _ (op u hu) (op v hv) cov
    ⟨a, trivial, x, ha, hx⟩ ⟨b, trivial, y, hb, hy⟩
  have hc : Continuous (fun t : ℝ => (c,t)) := continuous_const.prodMk continuous_id
  obtain ⟨t,e,tu,tv⟩ := h.fiber c s _ _ (hu.preimage hc) (hv.preimage hc)
    (fun _ h' => huv h') uc vc
  exact ⟨(c,t),e,tu,tv⟩

end System

/-! ### A sufficient family of selectors

Over a point x in a root-free gap of the sign family, either x is
in a bounded gap, a half-line, or the whole line. In a bounded gap
with endpoints roots of p,q, use derivative(p*q) and Rolle. On a
half-line use p shifted by one. -/

theorem hit {ι κ : Type*} [Finite ι] (p : ι → ℝ[X]) (q : κ → ℝ[X])
    (sub : ∀ i, ∃ j, q j = p i)
    (deriv : ∀ i k, ∃ j, q j = derivative (p i * p k))
    (plus : ∀ i, ∃ j, q j = (p i).comp (X + 1))
    (minus : ∀ i, ∃ j, q j = (p i).comp (X - 1))
    (zero : ∃ j, q j = X)
    (x : ℝ) :
    ∃ j y, q j ≠ 0 ∧ (q j).eval y = 0 ∧
      ∀ i, sign ((p i).eval y) = sign ((p i).eval x) := by
  let S := {t | ∃ i, p i ≠ 0 ∧ (p i).eval t = 0}
  have fin : S.Finite := by
    apply (finite_iUnion fun i => (p i).roots.toFinset.finite_toSet).subset
    rintro t ⟨i,hi,e⟩
    exact mem_iUnion.mpr ⟨i,Multiset.mem_toFinset.mpr ((mem_roots hi).mpr e)⟩
  by_cases hx : x ∈ S
  · obtain ⟨i,hi,e⟩ := hx
    obtain ⟨j,hj⟩ := sub i
    exact ⟨j,x,hj.symm ▸ hi, hj.symm ▸ e,fun _ => rfl⟩
  have same (U : Set ℝ) (hU : IsPreconnected U) (ux : x ∈ U)
      (hn : ∀ t ∈ S, t ∉ U) {y} (uy : y ∈ U) (i : ι) :
      sign ((p i).eval y) = sign ((p i).eval x) := by
    by_cases h : p i = 0
    · simp [h]
    have same' (a b) (ua : a ∈ U) (ub : b ∈ U) :
        (p i).eval a ≤ 0 → (p i).eval b < 0 := by
      intro ha
      by_contra! hb
      obtain ⟨t,ut,e⟩ := hU.intermediate_value ua ub
        (p i).differentiable.continuous.continuousOn ⟨ha,hb⟩
      exact hn t ⟨i,h,e⟩ ut
    rcases lt_or_ge 0 ((p i).eval x) with hl|hl
    · rw [sign_pos hl, sign_eq_one_iff]
      exact lt_of_not_ge fun hy => hl.not_gt (same' y x uy ux hy)
    · rw [sign_neg (same' x x ux ux hl), sign_eq_neg_one_iff]
      exact same' x y ux uy hl
  have cne (i : ι) (hi : p i ≠ 0) (r : ℝ[X]) (hr : r.coeff 1 = 1) :
      (p i).comp r ≠ 0 := by
    intro e
    have h := ((comp_eq_zero_iff.mp e).resolve_left hi).2
    exact one_ne_zero <| hr.symm.trans <| (congrArg (fun z : ℝ[X] => z.coeff 1) h).trans (by simp)
  by_cases hL : (S ∩ Iic x).Nonempty
  · obtain ⟨a,⟨ha,ha'⟩,hma⟩ := exists_max_image _ id (fin.inter_of_left _) hL
    have hax := lt_of_le_of_ne (show a ≤ x from ha') (by rintro rfl; contradiction)
    obtain ⟨i,hi,ea⟩ := ha
    by_cases hR : (S ∩ Ici x).Nonempty
    · obtain ⟨b,⟨hb,hb'⟩,hmb⟩ := exists_min_image _ id (fin.inter_of_left _) hR
      have hxb := lt_of_le_of_ne (show x ≤ b from hb') (by rintro rfl; contradiction)
      obtain ⟨k,hk,eb⟩ := hb
      obtain ⟨j,hj⟩ := deriv i k
      have za : (p i * p k).eval a = 0 := by rw [eval_mul,ea,zero_mul]
      have zb : (p i * p k).eval b = 0 := by rw [eval_mul,eb,mul_zero]
      obtain ⟨y,hy,e⟩ := exists_deriv_eq_zero (hax.trans hxb)
        (p i * p k).differentiable.continuous.continuousOn (za.trans zb.symm)
      rw [Polynomial.deriv] at e
      refine ⟨j,y,?_,hj.symm ▸ e,same _ isPreconnected_Ioo ⟨hax,hxb⟩ ?_ hy⟩
      · rw [hj, derivative_ne_zero]
        intro hd
        rw [eq_C_of_natDegree_eq_zero hd, eval_C] at za
        exact mul_ne_zero hi hk (by rw [eq_C_of_natDegree_eq_zero hd,za,map_zero])
      · intro t ht h
        rcases le_total t x with h'|h'
        · exact h.1.not_ge (hma t ⟨ht,h'⟩)
        · exact h.2.not_ge (hmb t ⟨ht,h'⟩)
    · obtain ⟨j,hj⟩ := minus i
      refine ⟨j,a+1, hj.symm ▸ cne i hi _ (by simp [coeff_one]), ?_,
        same _ isPreconnected_Ioi hax ?_ (lt_add_one a)⟩
      · simp [hj,ea]
      · intro t ht
        rcases le_total t x with h'|h'
        · exact not_lt.mpr (hma t ⟨ht,h'⟩)
        · exact (hR ⟨t,ht,h'⟩).elim
  · by_cases h : S.Nonempty
    · obtain ⟨b,hb,hmb⟩ := exists_min_image _ id fin h
      have hxb : x < b := lt_of_not_ge fun e => hL ⟨b,hb,e⟩
      obtain ⟨k,hk,eb⟩ := hb
      obtain ⟨j,hj⟩ := plus k
      refine ⟨j,b-1,hj.symm ▸ cne k hk _ (by simp [coeff_one]), ?_,
        same _ isPreconnected_Iio hxb (fun t ht => not_lt.mpr (hmb t ht)) (sub_one_lt b)⟩
      simp [hj,eb]
    · obtain ⟨j,hj⟩ := zero
      exact ⟨j,0,hj.symm ▸ X_ne_zero, by simp [hj],
        same _ isPreconnected_univ trivial (fun t ht => (h ⟨t,ht⟩).elim) trivial⟩

structure Controlled (p : B → ℝ[X]) : Prop where
  coeff (k : ℕ) : Continuous (fun b => (p b).coeff k)
  zero (a b : B) (k : ℕ) : (p a).coeff k = 0 ↔ (p b).coeff k = 0

namespace Controlled
variable {p : B → ℝ[X]}

lemma stable (h : Controlled p) : Stable p := by
  have le (a b : B) : (p a).degree ≤ (p b).degree :=
    (degree_le_iff_coeff_zero _ _).mpr fun k hk => (h.zero _ _ _).mpr (coeff_eq_zero_of_degree_lt hk)
  exact ⟨h.coeff, fun a b => le_antisymm (le a b) (le b a)⟩

private lemma divX (h : Controlled p) : Controlled (fun b => (p b).divX) where
  coeff k := by simpa only [coeff_divX] using h.coeff (k+1)
  zero a b k := by simpa only [coeff_divX] using h.zero a b (k+1)

-- A uniform gap to nonzero roots near a base point.
lemma gap (h : Controlled p) (a : B) (ha : p a ≠ 0) :
    ∀ᶠ z in 𝓝 (a,(0:ℝ)), (p z.1).eval z.2 = 0 → z.2 = 0 := by
  induction n : (p a).natDegree using Nat.strong_induction_on generalizing p with
  | h d ih =>
    by_cases h0 : (p a).coeff 0 = 0
    · have E (b) : X * (p b).divX = p b := by
        simpa only [(h.zero a b 0).mp h0,map_zero,add_zero] using (p b).X_mul_divX_add
      have hne : (p a).divX ≠ 0 :=
        fun e => ha ((E a).symm.trans (by rw [e,mul_zero]))
      have hlt : (p a).divX.natDegree < d :=
        Nat.lt_succ_self _ |>.trans_eq (by rw [Nat.succ_eq_add_one, ← natDegree_X_mul hne,E,n])
      filter_upwards [ih _ hlt h.divX hne rfl] with z hz he
      rw [← E, eval_mul, eval_X] at he
      exact (mul_eq_zero.mp he).elim id hz
    · rw [coeff_zero_eq_eval_zero] at h0
      filter_upwards [h.stable.eval.continuousAt.eventually_ne h0]
      exact fun _ hne he => (hne he).elim

end Controlled

lemma guard_of {q p : B → ℝ[X]} (hp : Stable p)
    (H : ∀ a, q a ≠ 0 → ∃ g : B → ℝ[X], Controlled g ∧ g a ≠ 0 ∧
      ∀ b y, (q b).eval y = 0 → (g b).eval ((p b).eval y) = 0) :
    Guard q p := by
  intro a hqa x _
  by_cases hx : (p a).eval x = 0
  · obtain ⟨g,hg,hn,hr⟩ := H a hqa
    have ht : Tendsto (fun z : B × ℝ => (z.1, (p z.1).eval z.2))
        (𝓝 (a,x)) (𝓝 (a,0)) := by
      rw [← hx]
      exact continuous_fst.continuousAt.prodMk_nhds hp.eval.continuousAt
    filter_upwards [ht.eventually (hg.gap a hn)] with z h e
    change (_ → (p z.1).eval z.2 = 0) at h
    rw [h (hr _ _ e),hx]
  · filter_upwards [hp.eval.continuousAt.eventually (stable_sign _ hx)]
    exact fun _ h _ => h

end OAI.NumberTheory.Transcendence.PeriodRelations.Semialgebraic.Fiber
