module

public import OAI.NumberTheory.Transcendence.Exponential.Fields.BetaTaylor
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.GroupTheory.CosetCover

/-!
# Incomplete beta monodromy and algebraicity

Main argument for CM periods. Given a projectively uniformized torus
with periods and addition law as specified below, show the proportionality
factors of periods with prescribed beta values are algebraic.

* Map to the torus by scaled beta primitives; monodromy finite due to
  the prescribed period vectors.
* Thus the coordinate ratios are algebraic functions (`BetaAlgebraicity`).
* Replace the scaling factors by any conjugates over the algebraic numbers.
  Coordinate ratios remain algebraic, by Taylor conjugation (`BetaTaylor`).
* Hence still finite monodromy, so periods also with those conjugate
  scaling factors. Use countability.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Beta

open Complex Set Filter Topology

variable {J K : Type*} [Fintype J] [DecidableEq J] [Fintype K]

structure Torus (J K : Type*) [Fintype J] [DecidableEq J] [Fintype K] where
  coord : (J → ℂ) → K → ℂ
  lattice : AddSubgroup (J → ℂ)
  countable : (lattice : Set (J → ℂ)).Countable
  analytic : ∀ x, AnalyticAt ℂ coord x
  nz : ∀ x, coord x ≠ 0
  fibers : ∀ x y, (∃ c : ℂ, coord x = c • coord y) ↔ x-y ∈ lattice
  arithmetic : ∃ b, coord 0 b ≠ 0 ∧ Nonempty (Law (fun x i => coord x i / coord x b))

namespace Torus

variable (X : Torus J K)

theorem ana (i : K) (x) : AnalyticAt ℂ (fun x => X.coord x i) x :=
  analyticAt_pi_iff.mp (X.analytic x) i

def den (d : K → qbar) (x : J → ℂ) := ∑ i, d i * X.coord x i

theorem anaDen (d : K → qbar) (x) : AnalyticAt ℂ (X.den d) x := by
  have := X.ana
  unfold den
  fun_prop

theorem existsDen {s : Set (J → ℂ)} (hs : s.Finite) :
    ∃ d, ∀ x ∈ s, X.den d x ≠ 0 := by
  classical
  let f (x : J → ℂ) : (K → qbar) →ₗ[qbar] ℂ := {
    toFun := fun d => X.den d x
    map_add' := by simp [den, add_mul, Finset.sum_add_distrib]
    map_smul' := by simp [den, mul_assoc, Finset.mul_sum, Algebra.smul_def] }
  by_contra! h
  have := hs.to_subtype
  have hc : ⋃ x : s, ((f x.val).ker : Set (K → qbar)) = univ := by
    rw [iUnion_eq_univ_iff]
    intro d
    obtain ⟨x,hx,e⟩ := h d
    exact ⟨⟨x,hx⟩, e⟩
  obtain ⟨x,hx⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hc
  apply X.nz x
  funext i
  have e : X.den (Pi.single i 1) x = 0 :=
    show Pi.single i 1 ∈ (f x.val).ker from hx.symm ▸ Submodule.mem_top
  simpa [den, Pi.single_apply, apply_ite] using e

theorem ratio_eq (d : K → qbar) (i : K) {x y} (e : x-y ∈ X.lattice) :
    X.coord x i / X.den d x = X.coord y i / X.den d y := by
  obtain ⟨c,hc⟩ := (X.fibers x y).mpr e
  have hn : c ≠ 0 := by rintro rfl; simp [X.nz] at hc
  have he : X.den d x = c * X.den d y := by
    simp [den, hc, Finset.mul_sum, mul_left_comm]
  rw [he, hc, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hn]

theorem ratio_matched {σ : Aut} {n} {x x' : ℂ → J → ℂ} (h0 : x mid = 0) (h0' : x' mid = 0)
    (h : ∀ j, Matched σ n (fun z => x z j) (fun z => x' z j))
    {d : K → qbar} (hd : X.den d 0 ≠ 0) (i : K) :
    Matched σ n (fun z => X.coord (x z) i / X.den d (x z))
      (fun z => X.coord (x' z) i / X.den d (x' z)) := by
  obtain ⟨b,hb,⟨L⟩⟩ := X.arithmetic
  have hr := L.matched h0 h0' h
  have hd' : Matched σ n (fun z => X.den d (x z) / X.coord (x z) b)
      (fun z => X.den d (x' z) / X.coord (x' z) b) := by
    simp_rw [den, Finset.sum_div, mul_div_assoc]
    exact .sum _ fun k => (Matched.const (fixed (d k).property)).mul (hr k)
  have eqn (x : ℂ → J → ℂ) (h0 : x mid = 0) (ha : AnalyticAt ℂ x mid) :
      ∀ᶠ z in 𝓝 mid, X.coord (x z) i / X.coord (x z) b / (X.den d (x z) / X.coord (x z) b) =
        X.coord (x z) i / X.den d (x z) := by
    have hlim : Tendsto x (𝓝 mid) (𝓝 0) := h0 ▸ ha.continuousAt
    filter_upwards [hlim.eventually ((X.ana b 0).continuousAt.eventually_ne hb)] with z hz
    exact div_div_div_cancel_right₀ hz _ _
  exact ((hr i).div hd' (by rw [h0]; exact div_ne_zero hd hb)).congr
    (eqn x h0 (analyticAt_pi_iff.mpr fun j => (h j).left))
    (eqn x' h0' (analyticAt_pi_iff.mpr fun j => (h j).right))

/-- Coordinate ratio has an algebraic equation on an arc at the midpoint. -/
def Rel (d : K → qbar) (x : ℂ → J → ℂ) :=
  ∀ i, ∃ (n : ℕ) (P : Form n), P ≠ 0 ∧
    OnArc P (fun z => X.coord (x z) i) (fun z => X.den d (x z)) half

open Params (infLimit) in
theorem rel_of_plates {ι : Type*} [Fintype ι] (b : ι → Bool) (x : ι → ℂ → J → ℂ)
    (ha : ∀ i, AnalyticOnNhd ℂ (x i) (reg (b i)))
    (hc : ∀ i, ContinuousOn (x i) (plane (b i)))
    (hi : ∀ i, ∃ l, Tendsto (x i) (infLimit (b i)) (𝓝 l))
    (hm : ∀ i (t : ℝ), ∃ j, b j = (!b i) ∧ x i t - x j t ∈ X.lattice)
    (k : ι) :
    ∃ d, X.den d 0 ≠ 0 ∧ X.Rel d (x k) := by
  choose l hl using hi
  obtain ⟨d, hd⟩ := X.existsDen ((((finite_range (fun i => x i 0)).union
    (finite_range (fun i => x i 1))).union (finite_range l)).insert 0)
  simp only [forall_mem_insert, mem_union, or_imp, forall_and, forall_mem_range] at hd
  obtain ⟨hd, ⟨h0,h1⟩, hInf⟩ := hd
  refine ⟨d, hd, fun u => ?_⟩
  let p (i) : Plate := {
    b := b i
    a := fun z => X.coord (x i z) u
    d := fun z => X.den d (x i z)
    aa := fun z hz => (X.ana u _).comp (ha i z hz)
    ad := fun z hz => (X.anaDen d _).comp (ha i z hz)
    ca := fun z hz => (X.ana u _).continuousAt.comp_continuousWithinAt (hc i z hz)
    cd := fun z hz => (X.anaDen d _).continuousAt.comp_continuousWithinAt (hc i z hz)
    aInf := X.coord (l i) u
    dInf := X.den d (l i)
    ia := (X.ana u _).continuousAt.tendsto.comp (hl i)
    id := (X.anaDen d _).continuousAt.tendsto.comp (hl i)
    d0 := h0 i
    d1 := h1 i
    di := hInf i }
  have hpm : Matches p := by
    intro i t _ _
    obtain ⟨j,hb,e⟩ := hm i t
    exact ⟨j,hb,X.ratio_eq _ _ e⟩
  obtain ⟨n,P,hp,he⟩ := relation hpm
  refine ⟨n,P,hp,?_⟩
  have hkr : (half : ℂ) ∈ reg (p k).b := ofReal_half.symm ▸ mid_reg _
  filter_upwards [(punctured_real half).eventually ((p k).den_eventually hkr)] with t ht
  exact ⟨(mul_ne_zero_iff.mp ht).2, he k _ (real_plane _ _) ht⟩

theorem rel_matched {σ : Aut} {x x' : ℂ → J → ℂ} (h0 : x mid = 0) (h0' : x' mid = 0)
    (h : ∀ n j, Matched σ n (fun z => x z j) (fun z => x' z j))
    {d : K → qbar} (hd : X.den d 0 ≠ 0)
    (r : X.Rel d x) : X.Rel d x' := by
  intro i
  obtain ⟨n,P,hp,he⟩ := r i
  refine ⟨n, σ ∘ P, fun e => hp (funext fun i => (map_eq_zero σ).mp (congrFun e i)), ?_⟩
  have hm (m) := (X.ratio_matched h0 h0' (h m) hd i).relation P
  have ht : Tendsto ofReal (𝓝[≠] half) (𝓝[≠] mid) := ofReal_half ▸ punctured_real half
  have hv := Matched.vanish hm (((hm 0).left.frequently_zero_iff_eventually_zero).mp
    (ht.frequently (he.mono fun _ h => h.2).frequently))
  have ha' : AnalyticAt ℂ x' mid := analyticAt_pi_iff.mpr fun j => (h 0 j).right
  have hd' := ((X.anaDen d 0).comp_of_eq ha' h0').continuousAt.eventually_ne (by
    simpa only [Function.comp_apply, h0'] using hd)
  exact (ht.mono_right nhdsWithin_le_nhds).eventually (hd'.and hv)

end Torus

namespace Family

variable (p : J → Params)

def F (b : Bool) (z : ℂ) : J → ℂ := fun j => (p j).F b z
def B : J → ℂ := fun j => (p j).B
def R : J → ℂ := fun j => cisQ (p j).r
def S : J → ℂ := fun j => cisQ (-(p j).s)
def D := (1-S p) * B p
def delta := (R p-1) * D p

omit [Fintype J] [DecidableEq J] in
theorem delta_ne (j) : delta p j ≠ 0 := by
  have hr := (p j).hr
  have hs := (p j).hs
  have hl := (p j).h
  have er : R p j ≠ 1 := by
    intro e
    have := cisQ_eq_one.mp (Subtype.ext e)
    rw [Int.fract_eq_self.mpr ⟨hr.le, by linarith⟩] at this
    exact hr.ne' this
  have es : S p j ≠ 1 := by
    intro e
    have := cisQ_eq_one.mp (Subtype.ext e)
    rw [← Int.fract_add_one, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at this
    linarith
  exact mul_ne_zero (sub_ne_zero.mpr er) <| mul_ne_zero (sub_ne_zero.mpr es.symm)
    (betaQ_ne_zero hr hs)

def curve (b : Bool) (m c : J → ℂ) (z : ℂ) := m * F p b z + c
def base (m : J → ℂ) := curve p true m (-(m * F p true mid))

section
omit [DecidableEq J]
variable (b : Bool) (m c : J → ℂ)

theorem curve_ana : AnalyticOnNhd ℂ (curve p b m c) (reg b) :=
  fun _ hz => analyticAt_pi_iff.mpr fun j =>
    (analyticAt_const.mul ((p j).analytic_F hz)).add analyticAt_const

omit [Fintype J]
theorem curve_cont : ContinuousOn (curve p b m c) (plane b) :=
  (continuousOn_const.mul (continuousOn_pi.mpr fun j => (p j).continuousOn_F b)).add
    continuousOn_const

theorem curve_inf : ∃ v, Tendsto (curve p b m c) (Params.infLimit b) (𝓝 v) := by
  choose v hv using fun j => (p j).infinity_F b
  exact ⟨_, (tendsto_const_nhds.mul (tendsto_pi_nhds.mpr hv)).add tendsto_const_nhds⟩

theorem base_mid : base p m mid = 0 := add_neg_cancel _

theorem base_matched (σ : Aut) (n : ℕ) (j : J) :
    Matched σ n (fun z => base p m z j) (fun z => base p (σ ∘ m) z j) := by
  simp only [base, curve, Pi.add_apply, Pi.neg_apply, Pi.mul_apply,
    ← sub_eq_add_neg, ← mul_sub]
  exact (Matched.const rfl).mul (p j).matched_F

theorem middle {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : F p true x = F p false x :=
  funext fun j => (p j).middle hx

theorem left {x : ℝ} (hx : x < 0) : F p true x = R p * F p false x :=
  funext fun j => (p j).left hx

theorem right {x : ℝ} (hx : 1 < x) : F p true x = S p * F p false x + D p :=
  funext fun j => (p j).right hx

end

variable (X : Torus J K)

section continuation

variable {n : ℕ} (d : K → qbar) (i : K) (P : Form n)

def Good (b : Bool) (m c : J → ℂ) (x := half) :=
  OnArc P (fun z => X.coord (curve p b m c z) i) (fun z => X.den d (curve p b m c z)) x

theorem good_move {b} {m c} {x y : ℝ} (h : Good p X d i P b m c x)
    (hx : (x : ℂ) ∈ reg b) (hy : (y : ℂ) ∈ reg b) :
    Good p X d i P b m c y :=
  OnArc.move h (fun z hz => (X.ana i _).comp (curve_ana p b m c z hz))
    (fun z hz => (X.anaDen d _).comp (curve_ana p b m c z hz)) hx hy

theorem good_cross' {b b'} {m c m' c'} {x : ℝ} (h0 : x ≠ 0) (h1 : x ≠ 1)
    (he : ∀ᶠ (t : ℝ) in 𝓝 x, curve p b m c t = curve p b' m' c' t)
    (h : Good p X d i P b m c) : Good p X d i P b' m' c' := by
  have hh (b) : (half : ℂ) ∈ reg b := ofReal_half.symm ▸ mid_reg _
  refine good_move p X d i P ?_ (real_reg _ h0 h1) (hh _)
  refine OnArc.congr (good_move p X d i P h (hh _) (real_reg _ h0 h1)) ?_
  exact he.mono fun t e => by rw [e]; exact ⟨rfl,rfl⟩

theorem good_cross {b b'} {m c m' c'} (x : ℝ) (h0 : x ≠ 0) (h1 : x ≠ 1)
    (he : ∀ᶠ (t : ℝ) in 𝓝 x, curve p b m c t = curve p b' m' c' t) :
    Good p X d i P b m c ↔ Good p X d i P b' m' c' :=
  ⟨good_cross' p X d i P h0 h1 he,
   good_cross' p X d i P h0 h1 (he.mono fun _ => Eq.symm)⟩

theorem good_shift (m c) :
    Good p X d i P true m c ↔ Good p X d i P true m (c + m * delta p) := by
  have mid' (m c) : Good p X d i P true m c ↔ Good p X d i P false m c := by
    refine good_cross p X d i P (1/2) (by norm_num) (by norm_num) ?_
    filter_upwards [Icc_mem_nhds (show (0 : ℝ) < 1/2 by norm_num) (show (1:ℝ)/2 < 1 by norm_num)] with t ht
    rw [curve,curve,middle p ht]
  have l (m c) : Good p X d i P true m c ↔ Good p X d i P true (m * R p) c := by
    rw [mid' (m * R p)]
    refine good_cross p X d i P (-1) (by norm_num) (by norm_num) ?_
    filter_upwards [gt_mem_nhds (show (-1:ℝ)<0 by norm_num)] with t ht
    rw [curve,curve,left p ht,mul_assoc]
  have r (m c) : Good p X d i P true m c ↔
      Good p X d i P true (m * S p) (m * D p + c) := by
    rw [mid' (m * S p)]
    refine good_cross p X d i P 2 (by norm_num) (by norm_num) ?_
    filter_upwards [lt_mem_nhds (show (1:ℝ)<2 by norm_num)] with t ht
    rw [curve,curve,right p ht,mul_add,mul_assoc,add_assoc]
  rw [l m c, r (m * R p), r m, l (m * S p), mul_right_comm m (R p) (S p),
    show m * R p * D p + c = m * D p + (c + m * delta p) by unfold delta; ring]

theorem collision {d} {m} (r : X.Rel d (base p m)) :
    ∃ k l : ℕ, k ≠ l ∧ ((k: J → ℂ) - l) * (m * delta p) ∈ X.lattice := by
  let c (k : ℕ) := -(m * F p true mid) + k * (m * delta p)
  have h (i : K) : ∃ (n : ℕ) (P : Form n), P ≠ 0 ∧ ∀ k, Good p X d i P true m (c k) := by
    obtain ⟨n,P,hp,he⟩ := r i
    refine ⟨n,P,hp,fun k => ?_⟩
    induction k with
    | zero =>
      simp only [c, Nat.cast_zero, zero_mul, add_zero]
      exact he
    | succ k ih =>
      rw [show c (k+1) = c k + m * delta p by simp [c, add_mul, add_assoc]]
      exact (good_shift p X d i P m _).mp ih
  obtain ⟨k,l,hne,z,u,e⟩ := onArc_collision
    (fun k z => X.coord (curve p true m (c k) z))
    (fun k z => X.den d (curve p true m (c k) z)) (x := half) h
  refine ⟨k,l,hne,?_⟩
  convert (X.fibers _ _).mp ⟨u,e⟩ using 1
  simp [curve, c, sub_mul]

end continuation

theorem alg_of_rel {m d} (hd : X.den d 0 ≠ 0) (r : X.Rel d (base p m)) (j : J) :
    m j ∈ qbar := by
  have : Uncountable ℂ := ofReal_injective.uncountable
  refine mem_algebraicClosure_iff'.mpr (isIntegral_trans _
    (Fields.isAlgebraic_of_countable_orbit (F := qbar) _ ?_).isIntegral)
  refine (X.countable.image2 (countable_univ (α := ℕ × ℕ))
    (fun w n => w j / ((n.1-n.2 : ℂ)*delta p j))).mono ?_
  rintro _ ⟨σ,rfl⟩
  obtain ⟨k,l,hne,e⟩ := collision p X (X.rel_matched (base_mid p _) (base_mid p _)
    (base_matched p m σ) hd r)
  refine ⟨_, e, (k,l), mem_univ _, ?_⟩
  rw [div_eq_iff (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne)) (delta_ne p j))]
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.natCast_apply, Function.comp_apply]
  ring

open Submonoid

theorem alg {m z : J → ℂ} (hz : IsOfFinOrder z)
    (hR : R p ∈ powers z) (hS : S p ∈ powers z)
    (hm : ∀ k : ℕ, z^k * (m * B p) ∈ X.lattice) (j : J) :
    m j ∈ qbar := by
  let : Fintype (powers z) := hz.finite_powers.fintype
  have hm' (i : powers z) : i.val * (m * B p) ∈ X.lattice := by
    obtain ⟨k,e⟩ := (mem_powers_iff _ _).mp i.property
    rw [← e]
    exact hm k
  let state (i : Bool × powers z) :=
    curve p i.1 (i.2.val * m) (-(m * F p true mid))
  have cross (t : ℝ) : ∃ k : powers z, ∀ i : powers z,
      state (true, i) t - state (false, i*k) t ∈ X.lattice := by
    simp only [state, curve, add_sub_add_right_eq_sub, Submonoid.coe_mul]
    rcases lt_or_ge t 0 with ht|ht
    · refine ⟨⟨R p,hR⟩, ?_⟩
      intro i
      rw [left p ht, ← mul_assoc, mul_right_comm (i.val) (R p) m, sub_self]
      exact zero_mem _
    rcases le_or_gt t 1 with ht'|ht'
    · exact ⟨1, by simp [middle p ⟨ht,ht'⟩]⟩
    · refine ⟨⟨S p,hS⟩, ?_⟩
      intro i
      rw [right p ht']
      convert X.lattice.sub_mem (hm' i) (hm' (i*⟨S p,hS⟩)) using 1
      simp only [D, Submonoid.coe_mul]
      ring
  have hmch : ∀ i (t : ℝ), ∃ l, l.1 = (!i.1) ∧ state i t - state l t ∈ X.lattice := by
    rintro ⟨b,i⟩ t
    obtain ⟨k,hk⟩ := cross t
    cases b
    · have hu : IsUnit k.val := by
        obtain ⟨n,e⟩ := (mem_powers_iff _ _).mp k.property
        exact e ▸ hz.isUnit.pow n
      have hinj : Function.Injective (fun i : powers z => i*k) :=
        fun _ _ e => Subtype.ext (hu.mul_right_cancel (congrArg Subtype.val e))
      obtain ⟨a,rfl⟩ := Finite.surjective_of_injective hinj i
      exact ⟨(true,a), rfl, by simpa using X.lattice.neg_mem (hk a)⟩
    · exact ⟨(false,i*k), rfl, hk i⟩
  obtain ⟨d,hd,r⟩ := X.rel_of_plates Prod.fst state
    (fun i => curve_ana p _ _ _) (fun i => curve_cont p _ _ _) (fun i => curve_inf p _ _ _) hmch (true,1)
  exact alg_of_rel p X hd (m := m) (by simpa [state, base] using r) j

end Family

end OAI.NumberTheory.Transcendence.Exponential.Beta
