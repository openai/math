module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.LocalLawState
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.FiniteExperiment
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.FiniteCoordinates
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.FieldArray
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotation
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.SameCalls
import Mathlib.Analysis.Convex.Continuous

/-!
# Finite-place states, from fusion to coordinate kernel

* All configurations in support share a single orbit (fusion+glue).
* Not just on support: averaging any representative over Haar rotations reproduces
  all calls by invariance.
* As configurations and phases converge, so do the Haar averages and also
  the calls themselves by convexity. Thus the arrays on support are closed
  jointly in phases.
* We can now apply `CoordinatesResult`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology _root_.MeasureTheory
open scoped ENNReal Pointwise

private lemma max_zero {X Y Z : Type} {px : (X → ℝ) → ℝ}
    {py : (Y → ℝ) → ℝ} {pz : (Z → ℝ) → ℝ} {t : ℝ} {obs}
    (h : MaxConvex px py pz t obs) {f g k}
    (hf : ObsCone t obs f g k) :
    py (g ⊔ 0) ≤ (1-t)*px (f ⊔ 0) + t*pz (k ⊔ 0) := by
  have hz : ObsCone t obs 0 0 0 := by simpa using! ObsCone.aff (t := t) (obs := obs) 0 0
  have m := h (fun b : Bool => if b then 0 else f)
    (fun b => if b then 0 else g) (fun b => if b then 0 else k)
    (by rintro (_|_); exact hf; exact hz)
  simpa [sup_comm] using m

namespace FiniteExperiment

open MeasureTheory.Langlands

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable (E : FiniteExperiment D)
variable {I : Type} [Finite I]
variable [AtPrime D]

omit [Finite I] [AtPrime D] in
lemma probe_test {w : I → ℝ} (p : Probe D w) : NTest univ p.f :=
  p.test.mono (subset_univ _)

variable {w : I → ℝ} {ι : Type} [Fintype ι]

def put (p : ι → Probe D w) (c : ℝ) (x : I → ℝ) :=
  (E.atPrice x).mean.expect (fun ω => max (c - ∑ i, (E.atPrice x).read (p i) ω) 0)

lemma put_convex (p : ι → Probe D w) (c : ℝ) :
    ConvexOn ℝ {x | ∀ i, 0 < x i} (E.put p c) := by
  have h : Convex ℝ {x : I → ℝ | ∀ i, 0 < x i} :=
    fun _ hx _ hz _ _ ha hb e i => (convex_Ioi (0 : ℝ)) (hx i) (hz i) ha hb e
  refine ⟨h, ?_⟩
  intro x hx z hz a t ha ht he
  rcases ht.eq_or_lt with rfl | ht
  · simp_all only [add_zero,zero_smul,one_smul,le_refl]
  rcases ha.eq_or_lt with rfl | ha
  · simp_all only [zero_add,zero_smul,one_smul,le_refl]
  have : a = 1-t := eq_sub_of_add_eq he
  subst a
  let y := (1-t) • x + t • z
  have hy := h hx hz ha.le ht.le he
  have comp : (E.atPrice x).Comparison (E.atPrice y) (E.atPrice z) t (scoreRule x y z t) :=
     E.ordinary.comparison x y z hx hy hz t ⟨ht,sub_pos.mp ha⟩ (fun _ => rfl)
  let obs := (E.atPrice x).Obs (E.atPrice y) (E.atPrice z) (scoreRule x y z t)
  let f (s : Finset ι) (x) (ω) := c - ∑ i ∈ s, (E.atPrice x).read (p i) ω
  suffices hh : ∀ s, ObsCone t obs (f s x) (f s y) (f s z) from
    max_zero comp (hh Finset.univ)
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simpa [f, show (1-t)*c + t*c = c by ring] using ObsCone.aff (t := t) (obs := obs) c c
  | @insert i s hi ih =>
    have e (x) : f (insert i s) x = f s x + (-1 : ℝ) • (E.atPrice x).read (p i) := by
      funext ω
      simp [f,Finset.sum_insert hi]
      ring
    rw [e,e,e]
    have hm := probe_test (p i)
    exact ih.add (.basic (.score (-1) _ _ _ (p i).distinct
      ⟨hm.finite_allowed .., hm.finite_allowed .., hm.finite_allowed ..,
       Or.inl (neg_nonpos.mpr zero_le_one)⟩))

lemma put_continuous (p : ι → Probe D w) (c : ℝ) :
    Continuous (fun s => E.put p c (prices s)) := by
  let := Fintype.ofFinite I
  have h : IsOpen {x : I → ℝ | ∀ i, 0 < x i} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply _)
  exact ((E.put_convex p c).continuousOn h).comp_continuous
    (continuous_pi fun i => Real.continuous_exp.comp (continuous_apply _)) prices_pos

abbrev Ed (D I : Type) [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D] :=
  I → I → SliceField D

def read (p : Probe D w) (x : I → ℝ) (e : Ed D I) (l : I → kerTime D) :=
  ((e p.i p.j).rot (l p.i : D) (l p.j)).pairing (x p.i) (x p.j) p.f

def cost (p : ι → Probe D w) (c : ℝ) (x : I → ℝ) (e : Ed D I) (l : I → kerTime D) :=
  max (c - ∑ i, read (p i) x e l) 0

omit [Finite I] in
lemma cont_read (p : Probe D w)
    {B : Type} [TopologicalSpace B] {x : B → I → ℝ} {e : B → Ed D I}
    {l : B → I → kerTime D} (cx : Continuous x) (ce : Continuous e) (cl : Continuous l) :
    Continuous (fun b => read p (x b) (e b) (l b)) :=
  SliceField.continuous_pairing ((continuous_apply p.i).comp cx)
    ((continuous_apply p.j).comp cx)
    (SliceField.continuous_rot.comp
      ((((continuous_apply p.i).comp cl).prodMk ((continuous_apply p.j).comp cl)).prodMk
        ((continuous_apply p.j).comp ((continuous_apply p.i).comp ce))))
    p.test.hasCompactSupport

omit [Finite I] in
lemma cont_cost (p : ι → Probe D w) (c : ℝ)
    {B : Type} [TopologicalSpace B] {x : B → I → ℝ} {e : B → Ed D I}
    {l : B → I → kerTime D} (cx : Continuous x) (ce : Continuous e) (cl : Continuous l) :
    Continuous (fun b => cost p c (x b) (e b) (l b)) :=
  (continuous_const.sub (continuous_finsetSum _ (fun _ _ => cont_read _ cx ce cl))).max
    continuous_const

variable {x : I → ℝ}

lemma rotated_put (p : ι → Probe D w) (c : ℝ) (hx : ∀ i, 0 < x i)
    {v : (E.atPrice x).space → Ed D I} (hv : ∀ ω, E.Fields x ω (v ω)) (l : I → kerTime D) :
    E.put p c x = (E.atPrice x).mean.expect (fun ω => cost p c x (v ω) l) := by
  let q (i) : Probe D x := ⟨(p i).i,(p i).j,(p i).f,(p i).distinct,
    (probe_test (p i)).finite_allowed ..⟩
  let a : I → D := fun i => (l i : D)⁻¹
  have ha (i) : x i * scale (a i) = 1 * x i := by simp [a]
  have h := E.ordinary.transform x x hx 1 zero_lt_one a ha q c
  simp only [one_mul] at h
  refine h.trans ((E.atPrice x).mean.congr fun ω => congrArg (fun r => max (c-r) 0)
    (Finset.sum_congr rfl fun i _ => ?_))
  rw [read, SliceField.pairing_rot _ _ _ _ _ (p i).test.continuous,
    scale_ker, scale_ker, mul_one, mul_one]
  exact hv ω _ _ (p i).distinct _
    (((q i).test.liftTest _ _ one_ne_zero (ha _) (ha _)).mono (subset_univ _))

variable (F : FusionResult)
include F

lemma averaged_put (p : ι → Probe D w) (c : ℝ) {s : I → ℝ} {e}
    (he : E.arrays.possible s e) :
    (Haar (I → kerTime D)).expect (cost p c (prices s) e) = E.put p c (prices s) := by
  obtain ⟨v,cv,hv⟩ := E.fields (prices_pos s)
  let cost' := cost p c (prices s)
  let μ := Haar (I → kerTime D)
  let m := (E.atPrice (prices s)).mean
  have key (ω) : μ.expect (cost' e) = μ.expect (cost' (v ω)) := by
    obtain ⟨l,hl⟩ := (E.fusion F).orbit he
      ((E.possible s (v ω)).mpr ⟨ω,hv ω⟩)
    refine (haar_left (f := cost' e) l
        (cont_cost p c continuous_const continuous_const continuous_id)).symm.trans
      (μ.congr fun l' => congrArg (fun r => max (c-r) 0)
        (Finset.sum_congr rfl fun i _ => ?_))
    have h : v ω (p i).i (p i).j = SliceField.rot _ _ _ := hl _ _ (p i).distinct
    rw [read,read,h,SliceField.rot_comp]
    rfl
  calc
    _ = m.expect (fun ω => μ.expect (cost' (v ω))) :=
      (m.expect_const _).symm.trans (m.congr key)
    _ = μ.expect (fun l => m.expect (fun ω => cost' (v ω) l)) :=
      m.swap μ (cont_cost _ _ continuous_const (cv.comp continuous_fst) continuous_snd)
    _ = _ := (μ.congr (fun l => (E.rotated_put p c (prices_pos s) hv l).symm)).trans
      (μ.expect_const _)

lemma closed : E.arrays.Closed := by
  intro J _
  apply isClosed_of_closure_subset
  rintro ⟨s,e⟩ h
  have calls : SameCalls (Haar (J → kerTime D)) (E.atPrice (prices s)).mean
      (fun p : Probe D (prices s) => read p (prices s) e)
      (E.atPrice (prices s)).read := by
    intro ι _ p c
    have ce : Continuous (fun u : (J → ℝ) × Ed D J =>
          (Haar (J → kerTime D)).expect (cost p c (prices u.1) u.2)) :=
      Mean.continuous_mean _ (cont_cost p c
        (continuous_pi fun i =>
          Real.continuous_exp.comp ((continuous_apply i).comp continuous_fst.fst))
        continuous_fst.snd continuous_snd)
    change (Haar (J → kerTime D)).expect (cost p c (prices s) e) = E.put p c (prices s)
    have hc := isClosed_eq ce ((E.put_continuous p c).comp continuous_fst)
    have hu := closure_minimal (s := {p : (J → ℝ) × Ed D J | E.arrays.possible p.1 p.2})
      ?_ hc h
    · exact hu
    · rintro ⟨t,v⟩ hv
      exact E.averaged_put F p c (s := t) (e := v) hv
  obtain ⟨ω,hω⟩ := calls.realize
    (fun p => cont_read p continuous_const continuous_const continuous_id)
    (E.ordinary.good _ (prices_pos s)).continuous (full_haar _) 1
  change E.arrays.possible s e
  refine ⟨ω,fun i j hij f hf => ?_⟩
  have hm := hω ⟨i,j,f,hij,hf.finite_allowed ..⟩
  have hone : SliceField.rot (1 : D) 1 (e i j) = e i j := (SliceField.rotations D).one _
  rw [← hone]
  exact hm.symm

omit F

private lemma haar_surj {G H : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (q : G →ₜ* H) (hq : Function.Surjective q)
    {f : H → ℝ} (cf : Continuous f) :
    (Haar G).expect (fun g => f (q g)) = (Haar H).expect f := by
  borelize G H
  rw [haar_integral (by fun_prop),haar_integral cf]
  have p := haarProb_preserving q hq
  rw [← p.map_eq, integral_map p.measurable.aemeasurable cf.aestronglyMeasurable]

variable {E} (C : Coordinates E.arrays (SliceField.rotations D))

def fld (p q : ℝ) (x y) := C.k (Real.log p) (Real.log q) x y

lemma measure (p q : ℝ) (x y) :
    ∃ μ, 0 < p → 0 < q →
      LocalOn (allowed p q) μ ∧ (fld C p q x y).Realizes p q μ := by
  by_cases h : 0 < p ∧ 0 < q
  swap
  · exact ⟨0, fun hp hq => (h ⟨hp,hq⟩).elim⟩
  let z : Bool → ℝ := Bool.rec p q
  have hz : ∀ i, 0 < z i := by rintro (_|_); exact h.1; exact h.2
  obtain ⟨ω,hω⟩ := (E.possible_log hz _).mp (C.possible _ (Bool.rec x y))
  exact ⟨_, fun _ _ => ⟨(E.ordinary.good z hz).local_edge Bool.false_ne_true ω,
    hω _ _ Bool.false_ne_true⟩⟩

def kernel : Kernel D C.G := ⟨fun p q x y => (measure C p q x y).choose⟩

lemma loc {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (x y) :
    LocalOn (allowed p q) ((kernel C).S p q x y) :=
  ((measure C p q x y).choose_spec hp hq).1

lemma score {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {f : D → ℝ} (hf : NTest univ f) (x y) :
    (kernel C).score p q f x y = (fld C p q x y).pairing p q f :=
  ((measure C p q x y).choose_spec hp hq).2 _ hf

lemma eq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {x y u v} :
    (kernel C).S p q x y = (kernel C).S p q u v ↔ fld C p q x y = fld C p q u v := by
  constructor
  · intro e
    apply SliceField.pairing_ext hp hq
    intro f hf
    rw [← score C hp hq hf, ← score C hp hq hf, Kernel.score,e]
    rfl
  · intro e
    apply (loc C hp hq x y).ext (loc C hp hq u v) (isOpen_allowed ..)
    intro f hf
    have h := hf.mono (subset_univ _)
    exact (score C hp hq h x y).trans (by rw [e,← score C hp hq h]; rfl)

lemma kernel_cont {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {f : D → ℝ} (hf : NTest (allowed p q) f) (x y) :
    ContinuousAt
      (fun v : (ℝ × ℝ) × C.G × C.G => (kernel C).score v.1.1 v.1.2 f v.2.1 v.2.2)
      ((p, q), x, y) := by
  have c : Continuous (fun v : (ℝ × ℝ) × SliceField D => v.2.pairing v.1.1 v.1.2 f) :=
    SliceField.continuous_pairing continuous_fst.fst continuous_fst.snd continuous_snd
      hf.hasCompactSupport
  let b := ((p,q),x,y)
  have cp : ContinuousAt (fun v => v.1.1) b := continuous_fst.fst.continuousAt
  have cq : ContinuousAt (fun v => v.1.2) b := continuous_fst.snd.continuousAt
  have c' : ContinuousAt (fun v => (fld C v.1.1 v.1.2 v.2.1 v.2.2).pairing v.1.1 v.1.2 f) b :=
    c.continuousAt.comp (continuous_fst.continuousAt.prodMk (C.continuous.continuousAt.comp
      (((cp.log hp.ne').prodMk (cq.log hq.ne')).prodMk continuous_snd.continuousAt)))
  apply c'.congr_of_eventuallyEq
  filter_upwards [cp.eventually (lt_mem_nhds hp), cq.eventually (lt_mem_nhds hq)]
    with v hp' hq'
  exact score C hp' hq' (hf.mono (subset_univ _)) _ _

include F in
lemma kernel_calls (z : I → ℝ) (hz : ∀ i, 0 < z i) :
    SameCalls (Haar (I → C.G)) (E.atPrice z).mean ((kernel C).read (z := z))
      (E.atPrice z).read := by
  let s i := Real.log (z i)
  let e i j := C.k (s i) (s j) 1 1
  have he : E.arrays.possible s e := C.possible _ (fun _ => 1)
  let q : (I → kerTime D) →ₜ* (I → C.G) := {
    toFun := fun l i => C.q (l i)
    map_mul' := fun _ _ => funext fun _ => map_mul _ _ _
    map_one' := funext fun _ => map_one _
    continuous_toFun := continuous_pi fun i =>
      C.q.continuous.comp (continuous_subtype_val.comp (continuous_apply i)) }
  have hq : Function.Surjective q := by
    intro x
    choose l hl using fun i => C.onto (x i)
    exact ⟨l,funext hl⟩
  have rd (p : Probe D z) (l : I → kerTime D) :
      (kernel C).read p (q l) = read p z e l := by
    have hr := C.rotate (s p.i) (s p.j) 1 1 (l p.i) (l p.j)
    simp only [time_ker,sub_zero,one_mul] at hr
    exact (score C (hz p.i) (hz p.j) (probe_test p) _ _).trans
      (congrArg (fun y : SliceField D => y.pairing _ _ p.f) hr)
  have cr (p : Probe D z) : Continuous ((kernel C).read p) :=
    continuous_iff_continuousAt.mpr fun x =>
      (kernel_cont C (hz p.i) (hz p.j) p.test (x p.i) (x p.j)).comp
        (f := fun x : I → C.G => ((z p.i,z p.j), x p.i, x p.j))
        ((continuous_const.prodMk ((continuous_apply p.i).prodMk (continuous_apply p.j))).continuousAt)
  intro ι _ p c
  rw [← haar_surj q hq]
  swap
  · exact (continuous_const.sub (continuous_finsetSum _ (fun _ _ => cr _))).max continuous_const
  simp only [rd]
  have eq := E.averaged_put F p c he
  rw [show prices s = z from prices_log hz] at eq
  exact eq

include F in
lemma kernel_presents : (kernel C).Presents E.toExperiments where
  loc := loc C
  continuous := kernel_cont C
  calls := kernel_calls F C
  gauge hp hq a x y := (eq C hp hq).mpr (C.gauge ..)
  scale hp hq hc _ hf x y := by
    have hh := hf.mono (subset_univ _)
    rw [score _ (mul_pos hc hp) (mul_pos hc hq) hh, score _ hp hq hh,
      SliceField.pairing_scale _ _ _ hc.le]
    unfold fld
    rw [Real.log_mul hc.ne' hp.ne',Real.log_mul hc.ne' hq.ne',C.translate]
  recovery := by
    intro J z x y hz hfull he
    obtain ⟨g,hg⟩ := C.recovery (fun i => Real.log (z i)) x y
      (by
        intro t u s
        obtain ⟨i,hi,hz,hx⟩ := hfull _ (Real.exp_pos t) u s
        exact ⟨i,hi,by rw [hz,Real.log_exp], hx⟩)
      (fun i j hij => (eq C (hz i) (hz j)).mp (he i j hij).symm)
    exact ⟨g,fun i _ _ _ _ _ => by rw [hg]⟩
  faithful a h := by
    suffices a * 1 = 1 from (mul_one _).symm.trans this
    apply C.sep 0
    intro t y
    have hp := Real.exp_pos 0
    have hq := Real.exp_pos t
    simpa only [fld,Real.log_exp] using (eq C hp hq).mp (h 1 _ _ hp hq y)

lemma kernel_lift : (kernel C).FiniteLift C.q where
  onto := C.onto
  lift := by
    intro a b s t _ _ hp hq hs ht f hf x y
    subst_vars
    have hs : 0 < s := pos_of_mul_pos_left hp (scale_pos _).le
    have ht : 0 < t := pos_of_mul_pos_left hq (scale_pos _).le
    have e := C.rotate (Real.log (s*scale a)) (Real.log (t*scale b)) x y a b
    have m : fld C s t (x*C.q a) (y*C.q b) =
        SliceField.rot a b (fld C (s*scale a) (t*scale b) x y) := by
      have h (s : ℝ) (hs : 0 < s) (a : D) : Real.log (s*scale a) - time a = Real.log s := by
        rw [Real.log_mul hs.ne' (scale_pos _).ne',scale,Real.log_exp,add_sub_cancel_right]
      rw [h s hs,h t ht] at e
      exact e
    have hh := hf.liftTest a b one_ne_zero (one_mul _).symm (one_mul _).symm
    rw [score C hs ht (hh.mono (subset_univ _)),score C hp hq (hf.mono (subset_univ _)), m]
    exact SliceField.pairing_lift _ _ _ _ _ hf.continuous

public theorem finite_state_of (F : FusionResult) (R : CoordinatesResult) (E : FiniteExperiment D) :
    FiniteState E.toExperiments := by
  obtain ⟨C⟩ := R (finiteHyp D) (E.fusion F) (E.closed F)
  exact ⟨{ G := C.G }, kernel C, C.q, kernel_presents F C,kernel_lift C⟩

end FiniteExperiment

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
