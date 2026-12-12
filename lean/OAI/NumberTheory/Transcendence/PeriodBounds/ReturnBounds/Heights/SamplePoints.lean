module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Sampling
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.GapTransfer
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.FineCoordinates
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Height
import OAI.NumberTheory.Transcendence.Arith.Arch
import OAI.NumberTheory.Transcendence.Arith.Scl
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.RootBounds
import OAI.NumberTheory.Transcendence.IteratedPeriods.ComparisonSheetHeight
import OAI.NumberTheory.Transcendence.PeriodRelations.Semialgebraic.SignCells
import all OAI.NumberTheory.Transcendence.PeriodLemmas.Branch.Eliminate
import Mathlib.Topology.Algebra.MvPolynomial


noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Bit

open Arith Elim Dioph MvPolynomial Real
open OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap (Fits)
open Filter hiding map
open scoped _root_.Topology

variable {ι B : Type} [TopologicalSpace B]
variable {w q d : ℝ}

abbrev Test (ι : Type) (d : ℝ) := {p : MvPolynomial ι ℤ // Fits d p}

local instance [Finite ι] (d : ℝ) : Finite (Test ι d) :=
  PeriodLemmas.Branch.fin_fits (ι := ι) d

/-! ## Locally calm patches -/

def up (x : ι → ℝ) (i : ι) : ℂ := x i

lemma cont : Continuous (up (ι := ι)) := by unfold up; fun_prop

lemma up_snoc (x : ι → ℝ) (y : ℝ) :
    up (snoc x y) = snoc (up x) (y : ℂ) := by funext i; cases i <;> rfl

lemma up_eval (x : ι → ℝ) (P : MvPolynomial ι ℤ) :
    aeval (up x) P = (aeval x P : ℝ) := by
  change _ = (Complex.ofRealAm.restrictScalars ℤ) (aeval x P)
  rw [← AlgHom.comp_apply, comp_aeval]; rfl

lemma up_holds (x : ι → ℝ) {P : MvPolynomial (Option ι) ℤ} {y : ℝ} (h : Holds x P y) :
    Holds (up x) P (y : ℂ) :=
  (holds_embed x P (Complex.ofRealAm.restrictScalars ℤ) y).mpr h

lemma evalContinuous {R K : Type} [CommRing R] [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [Algebra R K] (P : MvPolynomial ι R)
    {x : B → ι → K} (h : Continuous x) : Continuous (fun b => aeval (x b) P) := by
  simpa only [Function.comp_def,eval_map] using! (P.map (algebraMap R K)).continuous_eval.comp h

/-- Our patch satisfies the bi-sided estimates locally. -/
structure Calm (q : ℝ) (a : B → ι → ℝ) : Prop where
  continuous : Continuous a
  locally (b : B) : ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ c in 𝓝 b, Bi (up (a c)) q q q M

variable {a : B → ι → ℝ}

lemma calm_of_int [Finite ι] (hq : Nat.card ι + (2:ℝ) ≤ q) (ha : Continuous a)
    (h : ∀ P, Fits (q^7) P → ∀ b c, aeval (a b) P = 0 → aeval (a c) P = 0) :
    Calm q a := by
  have one : 1 ≤ q := by scl only [hq]
  refine ⟨ha, fun b => ?_⟩
  have each (p : Test ι (q^7)) :
      ∀ᶠ M in atTop, ∀ᶠ c in 𝓝 b, |log ‖aeval (up (a c)) p.1‖| ≤ M := by
    simp only [up_eval, Complex.norm_real]
    by_cases z : aeval (a b) p.1 = 0
    · filter_upwards [eventually_ge_atTop 0] with M hm
      exact Eventually.of_forall fun c => by rw [h _ p.2 b c z]; simpa using hm
    filter_upwards [eventually_gt_atTop |log ‖aeval (a b) p.1‖|] with M hm
    exact ((evalContinuous p.1 ha).continuousAt.norm.log (norm_ne_zero_iff.mpr z)).abs.eventually
      (ge_mem_nhds hm)
  obtain ⟨M,ge,all⟩ := ((eventually_ge_atTop 1).and (eventually_all.mpr each)).exists
  refine ⟨_,show 1 ≤ 3*M by linarith,?_⟩
  filter_upwards [eventually_all.mpr all] with c hc
  refine Bi.of_int hq one ge (fun p f _ => hc ⟨p,?_⟩)
  exact f.mono (pow_le_pow_right₀ one (by decide)) (by rw [← pow_succ])

namespace Calm

lemma sign_eq (h : Calm q a) {P : MvPolynomial ι qbar} (f : B → ℝ) (c : Continuous f)
    (sz : MvSize q q q P) (z : ∀ b, f b = 0 ↔ aeval (up (a b)) P = 0) :
    IsLocallyConstant (fun b => SignType.sign (f b)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun b => ?_
  by_cases hz : f b = 0
  · obtain ⟨M, -, hm⟩ := h.locally b
    have contt := (evalContinuous P (cont.comp h.continuous)).norm
    have hb : ‖aeval (up (a b)) P‖ < exp (-M) := by
      rw [(z b).mp hz,norm_zero]; exact exp_pos _
    filter_upwards [hm, contt.continuousAt.eventually (gt_mem_nhds hb)] with c hc lt
    rw [hz,(z c).mpr ?_]
    by_contra ne
    exact not_le.mpr lt ((log_bounds ne).mp (hc sz ne)).1
  · exact ((continuousAt_sign_of_ne_zero hz).tendsto.comp c.continuousAt).eventually
      (show ∀ᶠ z in 𝓝 (SignType.sign (f b)), z = SignType.sign (f b) by simp)

lemma intSign (h : Calm q a) (one : 1 ≤ q) {P} (f : Fits q P) :
    IsLocallyConstant (fun b => SignType.sign (aeval (a b) P)) := by
  apply h.sign_eq (P := map (algebraMap ℤ qbar) P) _ (evalContinuous _ h.continuous)
    ((IntMvSize.mvSize _ f (zero_le_one.trans one)).mono le_rfl one le_rfl)
  intro b
  rw [aeval_map_algebraMap,up_eval,Complex.ofReal_eq_zero]

end Calm

lemma snoc_cont {X : Type} [TopologicalSpace X] (ha : Continuous a)
    {z : X → B × ℝ} (hz : Continuous z) :
    Continuous (fun x => snoc (a (z x).1) (z x).2) := by
  refine continuous_pi ?_
  rintro (_|i)
  · exact hz.snd
  · exact (continuous_apply i).comp (ha.comp hz.fst)

open OAI.NumberTheory.Transcendence.PeriodRelations.Semialgebraic.Fiber

def family (a : B → ι → ℝ) (P : MvPolynomial (Option ι) ℤ) (b : B) : Polynomial ℝ :=
  atTuple (a b) P

namespace Calm

variable [PreconnectedSpace B] (h : Calm (d^7) a)
include h

lemma stable (one : 1 ≤ d) {P} (f : Fits d P) :
    Stable (family a P) := by
  refine Controlled.stable ⟨fun k => ?_, fun b c k => ?_⟩
  · simp_rw [family,coeff_atTuple]
    exact evalContinuous _ h.continuous
  · rw [family,family,coeff_atTuple,coeff_atTuple]
    have hd : d ≤ d^7 := le_self_pow₀ one (by decide)
    have e := (h.intSign (one.trans hd)
      ((f.inc hd).optionCoeff k)).apply_eq_of_preconnectedSpace b c
    rw [← _root_.sign_eq_zero_iff, e, _root_.sign_eq_zero_iff]

variable [Finite ι]

lemma guard (hd : Nat.card ι + (2:ℝ) ≤ d) {Q P} (fq : Fits d Q) (fp : Fits d P) :
    Guard (family a Q) (family a P) := by
  intro b ne y root
  have one : 1 ≤ d := by scl only [hd]
  let S := {z : B × ℝ | (family a Q z.1).eval z.2 = 0}
  let a' (x : S) := snoc (a x.val.1) x.val.2
  have lifts : Calm d a' := by
    refine ⟨snoc_cont h.continuous continuous_subtype_val, fun x => ?_⟩
    obtain ⟨M,hM,loc⟩ := h.locally x.val.1
    refine ⟨3*M,by linarith,?_⟩
    filter_upwards [(continuous_subtype_val (p := fun z => z ∈ S)).fst.continuousAt.eventually loc]
      with z hz
    dsimp only [a']
    rw [up_snoc]
    obtain ⟨R,fR,hR⟩ := Shelf.widen one fq (up_holds _ (y := z.val.2)
      ⟨((h.stable one fq).zero_iff z.val.1 b).not.mpr ne,z.prop⟩)
    have le : d^6 ≤ d^7 := pow_le_pow_right₀ one (by decide)
    exact Bi.snoc hd one one hM (hz.mono le le (by rw [← pow_succ]) le_rfl) fR hR
  have e := (lifts.intSign one fp).eventually_eq ⟨(b,y),root⟩
  rw [nhds_subtype_eq_comap, Filter.eventually_comap] at e
  filter_upwards [e] with z hz rz
  rw [family,family,eval_atTuple,eval_atTuple]
  exact hz ⟨z,rz⟩ rfl

end Calm

/-! ## Tests and selectors -/

abbrev Probe (ι : Type) (w : ℝ) :=
  Test (Option ι) w × Fin (⌊w⌋₊ + 1)

def Probe.p (i : Probe ι w) : MvPolynomial (Option ι) ℤ :=
  (pderiv none)^[i.2.val] i.1.val

lemma Probe.size (i : Probe ι w) (hw : 2 ≤ w) : Fits (w^3) i.p :=
  (fits_jet none i.1.prop (by linarith) (k := i.2.val)
    ((Nat.cast_le.mpr (Nat.le_of_lt_succ i.2.isLt)).trans
      (Nat.floor_le (by positivity)))).inc (by scl only [hw])

omit [TopologicalSpace B] in
lemma Probe.derivative (i : Probe ι w) :
    (∀ b, Polynomial.derivative (family a i.p b) = 0) ∨
    ∃ j : Probe ι w, ∀ b, Polynomial.derivative (family a i.p b) = family a j.p b := by
  by_cases hk : i.2.val + 1 < ⌊w⌋₊ + 1
  · right
    refine ⟨(i.1,⟨_,hk⟩), fun b => ?_⟩
    rw [family, family, ← OAI.NumberTheory.Transcendence.Arith.atTuple_pderiv_none, Probe.p, Probe.p, Function.iterate_succ_apply']
  · left
    intro b
    rw [family, ← OAI.NumberTheory.Transcendence.Arith.atTuple_pderiv_none, Probe.p,
      ← Function.iterate_succ_apply' (pderiv none),
      Function.Semiconj.iterate_right (OAI.NumberTheory.Transcendence.Arith.atTuple_pderiv_none _)]
    apply Polynomial.iterate_derivative_eq_zero
    exact lt_of_le_of_lt ((natDegree_atTuple ..).trans (Nat.le_floor i.1.prop.deg)) (by omega)

section Costs

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

lemma fitsX (h : 1 ≤ d) (i : ι) : Fits d (X i) := by
  refine ⟨by simpa using h, fun j => (norm_coeff_le ..).trans ?_⟩
  rw [norm_X]
  exact one_le_exp (by positivity)

lemma fitsMul [Finite ι] (hq : Nat.card ι + (2:ℝ) ≤ q)
    {P Q : MvPolynomial ι ℤ} (p : Fits q P) (r : Fits q Q) :
    Fits (q^4) (P * Q) := by
  have two : 2 ≤ q := by scl only [hq]
  constructor
  · exact (Nat.cast_le.mpr (totalDegree_mul ..)).trans (by scl only [two,p.deg,r.deg])
  intro i
  have pc := CoeffBound.norm_le (show CoeffBound q P from p.2)
  have rc := CoeffBound.norm_le (show CoeffBound q Q from r.2)
  refine (norm_coeff_le ..).trans ((norm_mul_le ..).trans ?_)
  refine (mul_le_mul pc rc (norm_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  scl only [hq,two,p.deg,r.deg]

lemma fitsShift [Finite ι] (hq : Nat.card (Option ι) + (2:ℝ) ≤ q)
    {P} (p : Fits q P) (x : ι → ℝ) (z : ℤ) (hz : ‖z‖ ≤ 1) :
    ∃ Q, Fits (q^4) Q ∧ atTuple x Q =
      (atTuple x P).comp (Polynomial.X + (z : Polynomial ℝ)) := by
  let t := snoc (fun i => X (some i)) (X none + C z) (X := MvPolynomial (Option ι) ℤ)
  have n i : ‖t i‖ ≤ 2 := by
    cases i with
    | none =>
      refine (norm_add_le ..).trans ?_
      rw [norm_X,norm_C]; linarith
    | some i =>
      change ‖X (some i) (R := ℤ)‖ ≤ _
      rw [norm_X]; norm_num
  have d i : (t i).totalDegree ≤ 1 := by
    cases i with
    | none => exact (totalDegree_add ..).trans (by rw [totalDegree_X,totalDegree_C]; simp)
    | some i => exact (totalDegree_X ..).le
  refine ⟨bind₁ t P, ⟨(Nat.cast_le.mpr (totalDegree_bind₁_le d P)).trans ?_,
      fun j => (norm_coeff_le ..).trans ((norm_bind₁_le_pow one_le_two n P).trans ?_)⟩, ?_⟩
  · scl only [p.deg,hq]
  · scl only [CoeffBound.norm_le (show CoeffBound q P from p.2),p.deg,hq]
  · apply Polynomial.funext
    intro y
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_intCast,
      eval_atTuple, eval_atTuple, aeval_bind₁]
    congr 2
    funext i
    cases i <;> simp [t,snoc]

end Costs

lemma system [Finite ι] [PreconnectedSpace B]
    (hw : Nat.card ι + (3:ℝ) ≤ w)
    (hd : w ^ 36 ≤ d)
    (h : Calm (d^7) a) :
    System (fun i : Probe ι w => family a i.p)
      (fun j : Test (Option ι) d => family a j.val) := by
  have two : 2 ≤ w := by scl only [hw]
  have big : Nat.card ι + (2:ℝ) ≤ d := by scl only [hw,hd]
  have one : 1 ≤ d := by scl only [big]
  have size (i : Probe ι w) : Fits d i.p :=
    (i.size two).inc (by scl only [two,hd])
  refine ⟨fun j => h.stable one j.prop,
    fun j i => h.guard big j.prop (size i),
    fun i => ⟨⟨_,size i⟩, rfl⟩,
    fun i => i.derivative, ?_⟩
  have card : Nat.card (Option ι) + (2:ℝ) ≤ w^3 := by
    cases nonempty_fintype ι
    rw [Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card]
    scl only [hw]
  have cheap : (w^3)^4 ≤ d := by scl only [two,hd]
  intro b x
  simp only [funext_iff, row]
  refine hit
    (fun i : Probe ι w => atTuple (a b) i.p)
    (fun j : Test (Option ι) d => atTuple (a b) j.val)
    (fun i => ⟨⟨_,size i⟩, rfl⟩)
    ?_ ?_ ?_ ?_ x
  · intro i k
    have mul := fitsMul card (i.size two) (k.size two)
    have der := fits_jet none mul (by scl only [two]) (k := 1) (by scl only [two])
    rw [Function.iterate_one] at der
    rw [← map_mul, ← OAI.NumberTheory.Transcendence.Arith.atTuple_pderiv_none]
    exact ⟨⟨_,der.inc (by scl only [two,hd])⟩,rfl⟩
  · intro i
    obtain ⟨Q,f,e⟩ := fitsShift card (i.size two) (a b) 1 (by simp)
    rw [Int.cast_one] at e
    exact ⟨⟨_,f.inc cheap⟩,e⟩
  · intro i
    obtain ⟨Q,f,e⟩ := fitsShift card (i.size two) (a b) (-1) (by simp)
    rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg] at e
    exact ⟨⟨_,f.inc cheap⟩,e⟩
  · refine ⟨⟨_,fitsX one none⟩, ?_⟩
    simp [atTuple,snoc]

/-! ## Induction -/

open OAI.NumberTheory.Transcendence.IteratedPeriods

def Patch (x : ι → ℝ) (q r : ℝ) : Prop :=
  ∃ (B : Type) (_ : TopologicalSpace B) (_ : PreconnectedSpace B)
    (a : B → ι → ℝ) (_ : Calm q a) (b c : B),
    a b = x ∧ OAI.NumberTheory.Transcendence.Arith.HasBoundedHeightCost (up (a c)) r

lemma extend [Fintype ι] {r : ℝ} (x : Option ι → ℝ)
    (hq : Nat.card (Option ι) + (4:ℝ) ≤ q)
    (hd : (q ^ 7)^36 ≤ d)
    (hr : d^7 ≤ r)
    (h : Patch (x ∘ some) (d^7) r) :
    Patch x q (r^4) := by
  have hw : Nat.card ι + (3:ℝ) ≤ q^7 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card] at hq
    scl only [hq]
  have big : Nat.card ι + (3:ℝ) ≤ d := by scl only [hw,hd]
  obtain ⟨B, _, _, a, calm, b, c, hb, cheap⟩ := h
  let x0 := x none
  have sys := system hw hd calm
  let p := fun i : Probe ι (q^7) => family a i.p
  let s := row p b x0
  let S := {z : B × ℝ | row p z.1 z.2 = s}
  let a' (u : S) := snoc (a u.val.1) u.val.2
  obtain ⟨y,hy⟩ := sys.transfer b c x0
  obtain ⟨j,z,n,e,hz⟩ := sys.hit c y
  refine ⟨S, inferInstance, isPreconnected_iff_preconnectedSpace.mp (sys.connected s),
    a', ?_, ⟨(b,x0),rfl⟩, ⟨(c,z),hz.trans hy⟩, ?_, ?_⟩
  · refine calm_of_int (by scl only [hq])
      (snoc_cont calm.continuous continuous_subtype_val) ?_
    intro P f u v
    let i : Probe ι (q^7) := (⟨P,f⟩,0)
    have ur : row p u.val.1 u.val.2 = s := u.prop
    have vr : row p v.val.1 v.val.2 = s := v.prop
    have same := congrFun (ur.trans vr.symm) i
    simp only [row,p,family,eval_atTuple] at same
    dsimp only [a']
    change aeval _ i.p = 0 → aeval _ i.p = 0
    rw [← _root_.sign_eq_zero_iff,same,_root_.sign_eq_zero_iff]
    exact id
  · change snoc (a b) x0 = x
    rw [hb]; funext i; cases i <;> rfl
  · change OAI.NumberTheory.Transcendence.Arith.HasBoundedHeightCost (up (snoc (a c) z)) _
    rw [up_snoc]
    exact (cheap.option (cheap.root (by scl only [big]) j.prop (up_holds _ ⟨n,e⟩))).mono
      (by scl only [hr,big])

def Cover (ι : Type) : Prop :=
  ∃ N : ℕ, N ≠ 0 ∧ ∀ q : ℝ, Nat.card ι + (4:ℝ) ≤ q →
    ∀ x : ι → ℝ, Patch x q (q^N)

lemma Cover.equiv {κ : Type} (e : ι ≃ κ) (h : Cover ι) : Cover κ := by
  obtain ⟨N,hN,H⟩ := h
  refine ⟨N,hN, fun q hq x => ?_⟩
  obtain ⟨B,_,_,a,calm,b,c,hb,cheap⟩ := H q (by rwa [Nat.card_congr e]) (x ∘ e)
  refine ⟨B,inferInstance,inferInstance, fun u => a u ∘ e.symm, ?_, b,c,
    by ext; simp [hb], cheap.comp e.symm⟩
  refine ⟨continuous_pi (fun i => (continuous_apply _).comp calm.continuous), fun u => ?_⟩
  obtain ⟨M,hM,loc⟩ := calm.locally u
  exact ⟨M,hM,loc.mono fun _ h => h.comp e.symm.injective⟩

lemma cover (ι : Type) [Finite ι] : Cover ι := by
  refine Finite.induction_empty_option (P := Cover) Cover.equiv ?_ ?_ ι
  · refine ⟨1,one_ne_zero,fun q hq x => ?_⟩
    refine ⟨Unit,inferInstance,inferInstance,fun _ => x,
      calm_of_int (by scl only [hq]) continuous_const (fun _ _ _ _ => id), (),(),rfl,?_⟩
    rw [Subsingleton.elim (up x) 0]
    exact OAI.NumberTheory.Transcendence.Arith.HasBoundedHeightCost.zero.mono (by scl only [hq])
  · rintro ι _ ⟨N,hN,H⟩
    refine ⟨7*(36*(7*(N*4))), by simp [hN], fun q hq x => ?_⟩
    have h : Nat.card ι + (4:ℝ) ≤ q := by
      rw [Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card] at hq
      scl only [hq]
    rw [pow_mul,pow_mul,pow_mul,pow_mul]
    have one : 1 ≤ q := by scl only [h]
    have hd : q ≤ ((q^7)^36)^7 :=
      ((le_self_pow₀ one (by decide : 7 ≠ 0)).trans (le_self_pow₀
        (one_le_pow₀ one) (by decide : 36 ≠ 0))).trans
        (le_self_pow₀ (one_le_pow₀ (one_le_pow₀ one)) (by decide : 7 ≠ 0))
    exact extend x hq le_rfl (le_self_pow₀ (one.trans hd) hN) (H _ (h.trans hd) _)

/-! ## Reading the table -/

open scoped ComplexConjugate

def bar (P : MvPolynomial ι qbar) := map (conjQ : qbar →+* qbar) P

lemma eval_bar (x : ι → ℝ) (P : MvPolynomial ι qbar) :
    aeval (up x) (bar P) = conj (aeval (up x) P) := by
  unfold bar
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, aeval_C, aeval_C]
    exact coe_conjQ a
  | add P Q hp hq => rw [map_add, map_add, map_add, hp, hq,map_add]
  | mul_X P i hp =>
    rw [map_mul, map_mul,map_X,aeval_X, hp, map_mul,aeval_X,map_mul]
    simp [up]

lemma Calm.signs [PreconnectedSpace B] (h : Calm (d^5) a) (hd : 2 ≤ d) (b c : B)
    (P : MvPolynomial ι qbar) (p : MvSize d d d P) :
    SignType.sign (aeval (up (a b)) P).re = SignType.sign (aeval (up (a c)) P).re ∧
      SignType.sign (aeval (up (a b)) P).im = SignType.sign (aeval (up (a c)) P).im := by
  have co := evalContinuous P (cont.comp h.continuous)
  have t : MvSize d d d (bar P) := (mvSize_map_iff _).mpr p
  have pos : d ≤ d^5 := by scl only [hd]
  constructor
  · have sz : MvSize (d^5) (d^5) (d^5) (P + bar P) := by
      have e : P + bar P = P - ((P - P) - bar P) := by abel
      rw [e]
      exact (p.sub ((p.sub p).sub t)).mono pos (by scl only [hd]) (by scl only [hd])
    refine (h.sign_eq _ (Complex.continuous_re.comp co) sz ?_).apply_eq_of_preconnectedSpace b c
    intro u
    rw [map_add, eval_bar,Complex.add_conj]
    simp
  · have sz : MvSize (d^5) (d^5) (d^5) (P - bar P) :=
      (p.sub t).mono pos (by scl only [hd]) (by scl only [hd])
    refine (h.sign_eq _ (Complex.continuous_im.comp co) sz ?_).apply_eq_of_preconnectedSpace b c
    intro u
    rw [map_sub,eval_bar,Complex.sub_conj]
    simp

lemma cheapLow {x : ι → ℂ} (hx : OAI.NumberTheory.Transcendence.Arith.HasBoundedHeightCost x q) : Low q x := by
  refine ⟨jointField x, FiniteDimensional.of_finrank_pos hx.pos, hx.degree, mem_jointField _, ?_⟩
  obtain ⟨v,rfl,hv,h⟩ := hx.exists_algebraic_lift
  intro i
  change height (algebraMap qbar ℂ (v i)) ≤ _
  rw [height_map]
  exact (height_le_affineHeight hv i).trans
    ((le_add_of_nonneg_left (by positivity)).trans h)

public theorem Sampling.of_prerequisites : Sampling := by
  intro ι _
  obtain ⟨N,-,H⟩ := cover ι
  refine ⟨(2 * Nat.card ι + 1) * (5 * N), fun q hq S table x hx => ?_⟩
  rw [pow_mul,pow_mul]
  have two : 2 ≤ q := by scl only [hq]
  have le : q ≤ q ^ (2 * Nat.card ι + 1) := le_self_pow₀ (by linarith) (by simp)
  obtain ⟨B, _, _, a, calm, b, c, rfl, cost⟩ :=
    H ((q ^ (2 * Nat.card ι + 1))^5) (by scl only [hq,le]) x
  refine ⟨a c, (isPreconnected_range calm.continuous).subset_connectedComponentIn
    (Set.mem_range_self b) ?_ (Set.mem_range_self c), cheapLow cost⟩
  rintro _ ⟨u,rfl⟩
  apply table (a b) hx
  intro P hp
  obtain ⟨Q,rfl,hQ⟩ := lift_poly two le_rfl hp
  rw [eval_map,eval_map]
  exact calm.signs (two.trans le) u b Q hQ

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Bit
