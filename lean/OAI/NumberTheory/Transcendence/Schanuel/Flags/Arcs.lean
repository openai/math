module

public import OAI.NumberTheory.Transcendence.Schanuel.Flags.Pivot
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
public import OAI.NumberTheory.Transcendence.Shared.MatOp

/-!
# Induced flags along holomorphic arcs

The valuation ring of holomorphic germs embeds into formal power series via Taylor
expansion. Differentiating the compatible maps shows that transversality passes to
the induced frames. The analytic splittings have bounded pole order.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Flags

open Matrix PowerSeries Filter Specialization
open scoped Matrix.Norms.Operator Topology

variable {n m l : Type*}

@[expose] public section

-- Matrix Taylor series for index types in arbitrary universes.
def taylorMatrix (f : ℂ → Matrix m n ℂ) : Matrix m n ℂ⟦X⟧ :=
  .of fun i j => taylorSeries 0 (fun z => f z i j)

lemma taylorMatrix_apply (f : ℂ → Matrix m n ℂ) (i j) :
    taylorMatrix f i j = taylorSeries 0 (fun z => f z i j) := rfl

lemma taylorMatrix_const (M : Matrix m n ℂ) :
    taylorMatrix (fun _ => M) = M.map C :=
  Matrix.ext fun _ _ => taylorSeries_const ..

lemma taylorMatrix_congr {f g : ℂ → Matrix m n ℂ} (h : f =ᶠ[𝓝 0] g) : taylorMatrix f = taylorMatrix g :=
  Matrix.ext fun i j => taylorSeries_congr
    (h.mono fun _ he => congrArg (· i j) he)

lemma taylorMatrix_one [DecidableEq n] :
    taylorMatrix (fun _ => (1 : Matrix n n ℂ)) = 1 := by
  rw [taylorMatrix_const]; simp

end

variable [Fintype n] [Fintype m] [Fintype l]

@[expose] public section

variable {f : ℂ → Matrix m n ℂ}

lemma taylorMatrix_mul {g : ℂ → Matrix n l ℂ}
    (h : AnalyticAt ℂ f 0) (k : AnalyticAt ℂ g 0) :
    taylorMatrix (fun z => f z * g z) = taylorMatrix f * taylorMatrix g := by
  refine Matrix.ext fun i j => ?_
  simp only [taylorMatrix_apply, Matrix.mul_apply]
  rw [taylorSeries_fun_sum (f := fun a z => f z i a * g z a j)
    (fun a _ => (h.op_apply i a).mul (k.op_apply a j))]
  exact Finset.sum_congr rfl fun a _ => taylorSeries_mul (h.op_apply i a) (k.op_apply a j)

lemma taylorMatrix_smul {s : ℂ → ℂ}
    (hs : AnalyticAt ℂ s 0) (h : AnalyticAt ℂ f 0) :
    taylorMatrix (fun z => s z • f z) = taylorSeries 0 s • taylorMatrix f :=
  Matrix.ext fun i j => taylorSeries_mul hs (h.op_apply i j)

lemma deriv_entry {z : ℂ} (h : DifferentiableAt ℂ f z) (i j) :
    deriv f z i j = deriv (fun z => f z i j) z := by
  let L := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  exact (L.hasFDerivAt.comp_hasDerivAt z h.hasDerivAt).deriv.symm

lemma taylorMatrix_deriv (h : AnalyticAt ℂ f 0) :
    taylorMatrix (deriv f) = (taylorMatrix f).map (PowerSeries.derivative (R := ℂ)) := by
  refine Matrix.ext fun i j => ?_
  rw [taylorMatrix_apply, Matrix.map_apply, taylorMatrix_apply, ← taylorSeries_deriv]
  apply taylorSeries_congr
  filter_upwards [h.eventually_analyticAt] with z hz
  exact deriv_entry hz.differentiableAt i j

lemma eq_of_taylorMatrix {g : ℂ → Matrix m n ℂ}
    (h : AnalyticAt ℂ f 0) (k : AnalyticAt ℂ g 0) (e : taylorMatrix f = taylorMatrix g) :
    f =ᶠ[𝓝 0] g := by
  have : ∀ᶠ z in 𝓝 0, ∀ i j, f z i j = g z i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (taylorSeries_eq_iff (h.op_apply i j) (k.op_apply i j)).mp
        (congrArg (· i j) e)
  exact this.mono fun _ he => Matrix.ext he

lemma shift_taylorMatrix {d : m → ℤ} {e : n → ℤ} {a : ℤ}
    (h : AnalyticAt ℂ f 0) :
    ShiftGE d e a (taylorMatrix f) ↔ ∀ᶠ z in 𝓝 0, ShiftGE d e a (f z) := by
  constructor
  · intro hg
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : d i - e j < a
    · have := (taylorSeries_eq_zero_iff (h.op_apply i j)).mp (hg hij)
      exact this.mono fun _ he _ => he
    exact Eventually.of_forall fun _ h' => (hij h').elim
  · intro hg i j hij
    exact (taylorSeries_eq_zero_iff (h.op_apply i j)).mpr (hg.mono fun _ he => he hij)

variable [DecidableEq n] {A : Arc n}

lemma arc_mat (h : A.Hol) : AnalyticAt ℂ A.mat 0 := h

lemma arc_coor (h : A.Hol) : AnalyticAt ℂ A.coor 0 := by
  change AnalyticAt ℂ (fun z => ((A.basis z)⁻¹).val) 0
  simp only [GeneralLinearGroup.coe_inv]
  exact (arc_mat h).op_inv (A.basis 0).isUnit

/-- Taylor frame. -/
def taylorFrame (h : A.Hol) : Frame n ℂ⟦X⟧ where
  degree := A.degree
  basis := ⟨taylorMatrix A.mat, taylorMatrix A.coor, by
    rw [← taylorMatrix_mul (arc_mat h) (arc_coor h)]
    simp_rw [Arc.mat, Arc.coor, Frame.mat_mul_coor, taylorMatrix_one], by
    rw [← taylorMatrix_mul (arc_coor h) (arc_mat h)]
    simp_rw [Arc.mat, Arc.coor, Frame.coor_mul_mat, taylorMatrix_one]⟩

lemma taylorFrame_mat (h : A.Hol) : (taylorFrame h).mat = taylorMatrix A.mat := rfl
lemma taylorFrame_coor (h : A.Hol) : (taylorFrame h).coor = taylorMatrix A.coor := rfl

lemma taylorFrame_center (h : A.Hol) :
    (taylorFrame h).map constantCoeff = A.atPt 0 :=
  Frame.ext rfl (Units.ext (Matrix.ext fun _ _ => constantCoeff_taylorSeries ..))

/-- Connection matrix for a formal frame expressed in fixed flat coordinates. -/
def connection (F : Frame n ℂ⟦X⟧) :=
  F.coor * F.mat.map (PowerSeries.derivative (R := ℂ))

def trans (F : Frame n ℂ⟦X⟧) : Prop :=
  ShiftGE (fun i => -(F.degree i : ℤ)) (fun i => -(F.degree i : ℤ)) (-1) (connection F)

lemma trans_iff (h : A.Hol) : trans (taylorFrame h) ↔ A.Transverse := by
  rw [trans, connection, taylorFrame_coor, taylorFrame_mat, ← taylorMatrix_deriv (arc_mat h)]
  erw [← taylorMatrix_mul (arc_coor h) (arc_mat h).deriv,
    shift_taylorMatrix ((arc_coor h).op_mul (arc_mat h).deriv),
    Arc.Transverse, and_iff_right h]
  rfl

end

local notation "D" => PowerSeries.derivative (R := ℂ)

omit [Fintype m] [Fintype l] in
public lemma deriv_mul_mat (P : Matrix m n ℂ⟦X⟧) (Q : Matrix n l ℂ⟦X⟧) :
    (P * Q).map D = P * Q.map D + P.map D * Q := by
  refine Matrix.ext fun i j => ?_
  simp [Matrix.mul_apply, Derivation.leibniz, Finset.sum_add_distrib, mul_comm]

omit [Fintype n] [Fintype m] in
public lemma deriv_map_C (M : Matrix m n ℂ) : (M.map C).map D = 0 :=
  Matrix.ext fun _ _ => PowerSeries.derivative_C

section

variable [DecidableEq n] [DecidableEq m]
variable (F : Frame n ℂ⟦X⟧) (G : Frame m ℂ⟦X⟧)

/-- In split coordinates, a constant arrow intertwines connections. -/
lemma intertwine (M : Matrix m n ℂ) :
    (F.Twist G (M.map C)).map D +
      connection G * F.Twist G (M.map C) =
      F.Twist G (M.map C) * connection F := by
  let T := F.Twist G (M.map C)
  have fac : G.mat * T = M.map C * F.mat := by
    dsimp only [T, Frame.Twist]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, G.mat_mul_coor, Matrix.one_mul]
  have der := congrArg (fun P => G.coor * ((P : Matrix m n ℂ⟦X⟧).map D)) fac
  rw [deriv_mul_mat, deriv_mul_mat, deriv_map_C, Matrix.zero_mul, add_zero,
    Matrix.mul_add, ← Matrix.mul_assoc, G.coor_mul_mat, Matrix.one_mul,
    ← Matrix.mul_assoc G.coor] at der
  rw [connection, der, Frame.Twist, connection, Matrix.mul_assoc _ F.mat,
    ← Matrix.mul_assoc F.mat, F.mat_mul_coor, Matrix.one_mul, Matrix.mul_assoc]

variable {F G} {M : Matrix m n ℂ}

lemma trans_cancel {c : ℂ⟦X⟧} (hc : c ≠ 0)
    (h : ShiftGE (fun i => -(F.degree i : ℤ)) (fun i => -(F.degree i : ℤ))
      (-1) (c • connection F)) : trans F := by
  intro i j hij
  have := h hij
  rw [Matrix.smul_apply, smul_eq_mul] at this
  exact (mul_eq_zero.mp this).resolve_left hc

lemma trans_mono (h : Strict true F G (M.map C)) (g : trans G) : trans F := by
  obtain ⟨h, c, hc, P, hP, split⟩ := h
  rw [ite_eq_left rfl] at split
  apply trans_cancel hc
  have der := (h.map' D (map_zero D)).down (show (-1 : ℤ) ≤ 0 by decide)
  have := hP.zero_mul (der.add (ShiftGE.mul_zero g h))
  rw [intertwine, ← Matrix.mul_assoc, ← Frame.twist_mul, split,
    twist_smul, Frame.twist_one, Matrix.smul_mul, Matrix.one_mul] at this
  exact this

lemma trans_epi (h : Strict false F G (M.map C)) (f : trans F) : trans G := by
  obtain ⟨h, c, hc, P, hP, split⟩ := h
  rw [ite_eq_right (by decide)] at split
  apply trans_cancel hc
  have der := (h.map' D (map_zero D)).down (show (-1 : ℤ) ≤ 0 by decide)
  have := ((h.zero_mul f).sub der).mul_zero hP
  rw [← intertwine, add_sub_cancel_left, Matrix.mul_assoc,
    ← Frame.twist_mul, split, twist_smul, Frame.twist_one, Matrix.mul_smul,
    Matrix.mul_one] at this
  exact this

end

namespace Germ

abbrev germs := (taylorSeriesHom 0).range
abbrev val := germs.val.toRingHom
abbrev scalar := algebraMap ℂ (↥germs)

lemma injective_val : Function.Injective val := Subtype.val_injective

omit [Fintype n] [Fintype m] in
lemma scalar_mat (M : Matrix m n ℂ) : (M.map scalar).map val = M.map C :=
  Matrix.ext fun i j => (germs.val.commutes _).trans (by rw [PowerSeries.algebraMap_eq]; rfl)

lemma mem {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) :
    taylorSeries 0 f ∈ germs := ⟨⟨f, h⟩, rfl⟩

lemma rep (x : germs) : ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ taylorSeries 0 f = val x := by
  obtain ⟨⟨f, h⟩, e⟩ := x.property
  exact ⟨f, h, e⟩

lemma divides (x y : germs) (hx : x ≠ 0)
    (le : (val x).order ≤ (val y).order) : x ∣ y := by
  obtain ⟨f, hf, fx⟩ := rep x
  obtain ⟨g, hg, gy⟩ := rep y
  have nz : taylorSeries 0 f ≠ 0 := by rw [fx, ← map_zero val]; exact injective_val.ne hx
  obtain ⟨r, u, hu, un, eu⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr
    (mt (taylorSeries_eq_zero_iff hf).mpr nz)
  rw [← fx, ← gy, order_taylorSeries hf, order_taylorSeries hg,
    hf.analyticOrderAt_eq_natCast.mpr ⟨u, hu, un, eu⟩] at le
  obtain ⟨v, hv, ev⟩ := (natCast_le_analyticOrderAt hg).mp le
  refine ⟨⟨_, mem (hv.div hu un)⟩, injective_val ?_⟩
  rw [map_mul, ← fx, ← gy]
  change _ = _ * taylorSeries 0 (v / u)
  rw [← taylorSeries_mul hf (hv.div hu un)]
  apply taylorSeries_congr
  filter_upwards [eu, ev, hu.continuousAt.eventually_ne un] with z eu ev ne
  rw [ev, Pi.mul_apply, eu, smul_eq_mul, smul_eq_mul, Pi.div_apply,
    mul_assoc, mul_div_cancel₀ _ ne]

lemma total (x y : germs) : x ∣ y ∨ y ∣ x := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  exact (le_total ..).imp (divides _ _ hx) (divides _ _ hy)

lemma germ_mat {f : ℂ → Matrix m n ℂ} (h : AnalyticAt ℂ f 0) :
    ∃ P : Matrix m n germs, P.map val = taylorMatrix f :=
  ⟨.of fun i j => ⟨_, mem (h.op_apply i j)⟩, rfl⟩

lemma rep_mat (P : Matrix m n germs) :
    ∃ f : ℂ → Matrix m n ℂ, AnalyticAt ℂ f 0 ∧ taylorMatrix f = P.map val := by
  choose f hf e using fun i j => rep (P i j)
  exact ⟨fun z => .of fun i j => f i j z, analyticAt_op_iff.mpr hf, Matrix.ext e⟩

variable [DecidableEq n]

lemma germ_frame {A : Arc n} (h : A.Hol) :
    ∃ F : Frame n germs, taylorFrame h = F.map val := by
  obtain ⟨P, hp⟩ := germ_mat (arc_mat h)
  obtain ⟨Q, hq⟩ := germ_mat (arc_coor h)
  rw [← taylorFrame_mat h] at hp
  rw [← taylorFrame_coor h] at hq
  have eq : P * Q = 1 := by
    suffices e : (P * Q).map val = (1 : Matrix n n germs).map val from
      Matrix.map_injective injective_val e
    rw [Matrix.map_mul, hp, hq, Frame.mat_mul_coor,
      Matrix.map_one val (map_zero _) (map_one _)]
  exact ⟨⟨A.degree, ⟨P, Q, eq, _root_.mul_eq_one_comm.mp eq⟩⟩,
    Frame.ext rfl (Units.ext hp.symm)⟩

lemma rep_frame (F : Frame n germs) :
    ∃ (A : Arc n) (h : A.Hol), taylorFrame h = F.map val := by
  classical
  obtain ⟨f, hf, ef⟩ := rep_mat F.mat
  obtain ⟨g, hg, eg⟩ := rep_mat F.coor
  have ev : ∀ᶠ z in 𝓝 0, f z * g z = 1 := by
    apply eq_of_taylorMatrix (hf.op_mul hg) (g := fun _ => 1) analyticAt_const
    rw [taylorMatrix_mul hf hg, ef, eg, ← Matrix.map_mul, F.mat_mul_coor, taylorMatrix_one,
      Matrix.map_one val (map_zero _) (map_one _)]
  let A : Arc n := ⟨F.degree, fun z => if h : f z * g z = 1 then
    ⟨f z, g z, h, _root_.mul_eq_one_comm.mp h⟩ else 1⟩
  have he : A.mat =ᶠ[𝓝 0] f := by
    filter_upwards [ev] with z hz
    change (A.basis z).val = f z
    dsimp only [A]
    rw [dite_eq_left hz]
  have h : A.Hol := hf.congr he.symm
  exact ⟨A, h, Frame.ext rfl (Units.ext ((taylorMatrix_congr he).trans ef))⟩

end Germ

lemma pole_bound {s : ℂ → ℂ} {f : ℂ → Matrix m n ℂ}
    (hs : AnalyticAt ℂ s 0) (nz : taylorSeries 0 s ≠ 0)
    (hf : AnalyticAt ℂ f 0) :
    ∃ N : ℕ, ∀ᶠ z in 𝓝[≠] 0, s z ≠ 0 ∧
      ‖(s z)⁻¹ • f z‖ ≤ (‖z‖ ^ N)⁻¹ := by
  obtain ⟨r, u, hu, un, eu⟩ := hs.exists_eventuallyEq_pow_smul_nonzero_iff.mpr
    (mt (taylorSeries_eq_zero_iff hs).mpr nz)
  have cont : ContinuousAt (fun z => ‖z • (u z)⁻¹ • f z‖) (0 : ℂ) :=
    (continuousAt_id.smul ((hu.continuousAt.inv₀ un).smul hf.continuousAt)).norm
  have ev : ∀ᶠ z : ℂ in 𝓝 0, ‖z • (u z)⁻¹ • f z‖ < 1 :=
    cont.eventually (gt_mem_nhds (by simp))
  refine ⟨r + 1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eu.filter_mono nhdsWithin_le_nhds,
    (hu.continuousAt.eventually_ne un).filter_mono nhdsWithin_le_nhds,
    ev.filter_mono nhdsWithin_le_nhds] with z hz eu uz ev
  change z ≠ 0 at hz
  rw [eu, sub_zero, smul_eq_mul]
  refine ⟨mul_ne_zero (pow_ne_zero _ hz) uz, ?_⟩
  rw [← one_div (‖z‖ ^ _), le_div_iff₀' (pow_pos (norm_pos_iff.mpr hz) _),
    ← norm_pow, ← norm_smul, smul_smul, pow_succ', mul_inv, mul_assoc,
    mul_inv_cancel_left₀ (pow_ne_zero _ hz), ← smul_smul]
  exact ev.le

variable [DecidableEq n] [DecidableEq m]
variable {A : Arc n} {B : Arc m} {M : Matrix m n ℂ}

lemma realize_arrow (a : A.Hol) (b : B.Hol)
    {f : ℂ → Matrix m n ℂ} (hf : AnalyticAt ℂ f 0)
    (h : (taylorFrame a).Arrow (taylorFrame b) (taylorMatrix f)) :
    ∀ᶠ z in 𝓝 0, (A.atPt z).Arrow (B.atPt z) (f z) := by
  rw [Frame.Arrow, Frame.Twist, taylorFrame_mat, taylorFrame_coor,
    ← taylorMatrix_mul (arc_coor b) hf,
    ← taylorMatrix_mul ((arc_coor b).op_mul hf) (arc_mat a),
    PreservesFlag, shift_taylorMatrix (((arc_coor b).op_mul hf).op_mul (arc_mat a))] at h
  exact h

namespace Germ

omit [DecidableEq m] in
lemma realize_split {P : Matrix n m germs} {Q : Matrix m n germs} {c : germs}
    {f : ℂ → Matrix n m ℂ} {g : ℂ → Matrix m n ℂ} {s : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hs : AnalyticAt ℂ s 0)
    (ef : taylorMatrix f = P.map val) (eg : taylorMatrix g = Q.map val)
    (es : taylorSeries 0 s = val c)
    (h : P * Q = c • (1 : Matrix n n germs)) :
    ∀ᶠ z in 𝓝 0, f z * g z = s z • (1 : Matrix n n ℂ) := by
  apply eq_of_taylorMatrix (hf.op_mul hg) (g := fun z => s z • 1) (hs.smul analyticAt_const)
  rw [taylorMatrix_mul hf hg, ef, eg, ← Matrix.map_mul, h,
    Matrix.map_smulₛₗ val val c (map_mul val c),
    Matrix.map_one val (map_zero _) (map_one _),
    taylorMatrix_smul hs analyticAt_const, es, taylorMatrix_one]

lemma realize {F : Frame n germs} {G : Frame m germs} {mono : Bool}
    (a : A.Hol) (b : B.Hol)
    (ea : taylorFrame a = F.map val) (eb : taylorFrame b = G.map val)
    (h : Strict mono F G (M.map scalar)) :
    Strict mono (taylorFrame a) (taylorFrame b) (M.map C) ∧
    if mono then A.Inj B M else A.Surj B M := by
  have formal := h.map val injective_val
  rw [← ea, ← eb, scalar_mat] at formal
  refine ⟨formal, ?_⟩
  obtain ⟨_, c, hc, P, hP, split⟩ := h
  obtain ⟨f, hf, ef⟩ := rep_mat P
  obtain ⟨s, hs, es⟩ := rep c
  obtain ⟨N, bound⟩ := pole_bound hs
    (by rw [es, ← map_zero val]; exact injective_val.ne hc) hf
  have fw := realize_arrow a b (f := fun _ => M) analyticAt_const
    (by rw [taylorMatrix_const]; exact formal.1)
  have bw := realize_arrow b a hf (by rw [ea, eb, ef]; exact arrow_map hP val)
  have ev := ((fw.and bw).filter_mono nhdsWithin_le_nhds).and bound
  have eM : taylorMatrix (fun _ => M) = (M.map scalar).map val := by
    rw [scalar_mat, taylorMatrix_const]
  split_ifs at split ⊢
  · have e := realize_split hf analyticAt_const hs ef eM es split
    refine ⟨N, ?_⟩
    filter_upwards [ev, e.filter_mono nhdsWithin_le_nhds]
      with z ⟨⟨hf, hb⟩, hn, bd⟩ he
    refine ⟨hf, _, arrow_smul hb _, ?_, bd⟩
    rw [Matrix.smul_mul, he, smul_smul, inv_mul_cancel₀ hn, one_smul]
  · have e := realize_split analyticAt_const hf hs eM ef es split
    refine ⟨N, ?_⟩
    filter_upwards [ev, e.filter_mono nhdsWithin_le_nhds]
      with z ⟨⟨hf, hb⟩, hn, bd⟩ he
    refine ⟨hf, _, arrow_smul hb _, ?_, bd⟩
    rw [Matrix.mul_smul, he, smul_smul, inv_mul_cancel₀ hn, one_smul]

end Germ

open Germ

/-- Restriction of an arc flag. -/
public theorem restrict_arc (b : B.Transverse)
    (mono : ∃ Q : Matrix n m ℂ, Q * M = 1) :
    ∃ (A : Arc n) (a : A.Transverse), A.Inj B M ∧
      Strict true (taylorFrame a.1) (taylorFrame b.1) (M.map C) := by
  obtain ⟨G, eb⟩ := germ_frame b.1
  obtain ⟨Q, hQ⟩ := mono
  have hm : Q.map scalar * M.map scalar = 1 := by
    rw [← Matrix.map_mul, hQ, Matrix.map_one scalar (map_zero _) (map_one _)]
  obtain ⟨F, h⟩ := exists_strict_mono total ⟨_, hm⟩ G
  obtain ⟨A, a, ea⟩ := rep_frame F
  obtain ⟨formal, analytic⟩ := realize a b.1 ea eb h
  exact ⟨A, (trans_iff a).mp (trans_mono formal ((trans_iff b.1).mpr b)), analytic, formal⟩

/-- Quotient of an arc flag. -/
public theorem quotient_arc (a : A.Transverse)
    (epi : ∃ Q : Matrix n m ℂ, M * Q = 1) :
    ∃ (B : Arc m) (b : B.Transverse), A.Surj B M ∧
      Strict false (taylorFrame a.1) (taylorFrame b.1) (M.map C) := by
  obtain ⟨F, ea⟩ := germ_frame a.1
  obtain ⟨Q, hQ⟩ := epi
  have he : M.map scalar * Q.map scalar = 1 := by
    rw [← Matrix.map_mul, hQ, Matrix.map_one scalar (map_zero _) (map_one _)]
  obtain ⟨G, h⟩ := exists_strict_epi total ⟨_, he⟩ F
  obtain ⟨B, b, eb⟩ := rep_frame G
  obtain ⟨formal, analytic⟩ := realize a.1 b ea eb h
  exact ⟨B, (trans_iff b).mp (trans_epi formal ((trans_iff a.1).mpr a)), analytic, formal⟩

end OAI.NumberTheory.Transcendence.Schanuel.Flags
