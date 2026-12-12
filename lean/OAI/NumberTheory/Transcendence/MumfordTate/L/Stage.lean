module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Complexity
public import OAI.NumberTheory.Transcendence.Shared.MatOp
public import OAI.NumberTheory.Transcendence.Curves.Localization.CarrierSpec
public import OAI.NumberTheory.Transcendence.Curves.Continuation.Spec

import OAI.NumberTheory.Transcendence.Curves.Continuation.System
import OAI.NumberTheory.Transcendence.Shared.MatrixBlocks
import OAI.NumberTheory.Transcendence.Shared.AnalyticMatrix

/-!
# Stage analysis (paper 1)

An analytic stage has its charts bounded (both directions) along short paths.
This file includes helpers for its monodromy, transport and local analyticity.
For a measurement core we get such a stage, monodromy estimates and
spanning probes attainable using short trajectories (effective bounds via
polygonal carriers).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open Curves Curves.Kernel Matrix Path.Homotopic.Quotient Filter Metric
open scoped Matrix.Norms.Operator Topology

variable {B : Base} {X : Type} [Fintype X] [DecidableEq X] {R R' : ℝ}

variable {Y : Type} [Fintype Y] [DecidableEq Y]

namespace BothLE

variable {g h : GL X ℂ}

lemma nonneg (hg : BothLE R g) : 0 ≤ R :=
  (norm_nonneg _).trans hg.1

lemma mono (hg : BothLE R g) (le : R ≤ R') : BothLE R' g :=
  ⟨hg.1.trans le, hg.2.trans le⟩

lemma one : BothLE 1 (1 : GL X ℂ) :=
  ⟨opNorm_one_le, opNorm_one_le⟩

lemma inv (hg : BothLE R g) : BothLE R g⁻¹ :=
  ⟨hg.2, hg.1⟩

lemma mul (hg : BothLE R g) (hh : BothLE R' h) : BothLE (R * R') (g * h) := by
  constructor
  · exact (linfty_opNorm_mul ..).trans (mul_le_mul hg.1 hh.1 (norm_nonneg _) hg.nonneg)
  · rw [_root_.mul_inv_rev, mul_comm R]
    exact (linfty_opNorm_mul ..).trans (mul_le_mul hh.2 hg.2 (norm_nonneg _) hh.nonneg)

lemma kronecker (hg : BothLE R g) {k : GL Y ℂ} (hk : BothLE R' k) :
    BothLE (R * R') (g.kronecker k) :=
  ⟨(opNorm_kronecker_le ..).trans (mul_le_mul hg.1 hk.1 (norm_nonneg _) hg.nonneg),
    (opNorm_kronecker_le ..).trans (mul_le_mul hg.2 hk.2 (norm_nonneg _) hg.nonneg)⟩

end BothLE

namespace Around

variable {g h : B.plane → GL X ℂ}

lemma mono (hg : Around g R) (hR : 0 < R) (le : R ≤ R') : Around g R' :=
  fun i j => (hg i j).mono (ball_subset_ball (one_div_le_one_div_of_le hR le))

lemma at_anchor (hg : Around g R) (hR : 0 < R) (i j) :
    AnalyticAt ℂ (fun z => (g (toU _ z)).val i j) (B.a : ℂ) :=
  hg i j _ (mem_ball_self (one_div_pos.mpr hR))

lemma const (c : GL X ℂ) : Around (fun _ : B.plane => c) R :=
  fun _ _ _ _ => analyticAt_const

lemma one : Around (1 : B.plane → GL X ℂ) R := const 1

lemma inv (hg : Around g R) : Around g⁻¹ R := by
  intro i j x hx
  exact analyticAt_GL_inv _ (fun i j => hg i j x hx) i j

lemma mul (hg : Around g R) (hh : Around h R) : Around (g * h) R := by
  intro i j x hx
  exact analyticAt_matrix_mul _ _ (fun i j => hg i j x hx) (fun i j => hh i j x hx) i j

lemma kronecker (hg : Around g R) {k : B.plane → GL Y ℂ} (hk : Around k R) :
    Around (fun x => (g x).kronecker (k x)) R :=
  fun i j x hx => (hg i.1 j.1 x hx).mul (hk i.2 j.2 x hx)

end Around

namespace Stage

variable {x y z : B.plane}

/-- Chart reached by a direct path (use near the anchor). -/
def directChart (s : Stage B X) (x : B.plane) :=
  s.chart (direct B.anchor x)

/-- Transport in raw coordinates. -/
def transport (s : Stage B X) (p : πpath x y) :=
  s.chart ((direct B.anchor x).trans p) * (s.directChart x)⁻¹

lemma transport_directChart (s : Stage B X) (p : πpath x y) :
    s.transport p * s.directChart x = s.chart ((direct B.anchor x).trans p) :=
  inv_mul_cancel_right ..

lemma transport_refl (s : Stage B X) (x : B.plane) :
    s.transport (.refl x) = 1 := by
  simp [transport, directChart]

namespace Valid

variable {s : Stage B X} (hs : s.Valid)
include hs

/-! ### Categorical properties -/

lemma mon_refl : s.mon (.refl _) = 1 := by
  apply mul_left_cancel (a := s.chart (.refl _))
  rw [← hs.trans, mul_one, refl_trans]

lemma mon_trans (p q : B.Loop) :
    s.mon (p.trans q) = s.mon q * s.mon p := by
  apply mul_left_cancel (a := s.chart (.refl _))
  rw [← hs.trans, trans_assoc, hs.trans, hs.trans, _root_.mul_assoc]

lemma mon_symm (p : B.Loop) :
    s.mon p.symm = (s.mon p)⁻¹ := by
  apply mul_left_cancel (a := s.mon p)
  rw [← hs.mon_trans, symm_trans, hs.mon_refl, mul_inv_cancel]

lemma chart_ratio (p q : πpath B.anchor x) :
    (s.chart q)⁻¹ * s.chart p = s.mon (p.trans q.symm) := by
  rw [inv_mul_eq_iff_eq_mul, ← hs.trans, trans_assoc, symm_trans, trans_refl]

lemma transport_chart (p : πpath B.anchor x) (q : πpath x y) :
    s.transport q * s.chart p = s.chart (p.trans q) := by
  rw [transport, directChart, _root_.mul_assoc, hs.chart_ratio, ← hs.trans,
    trans_assoc, πpath.symm_trans_trans]

lemma chart_trans (p : πpath B.anchor x) (q : πpath x y) :
    s.chart (p.trans q) = s.transport q * s.chart p :=
  (hs.transport_chart ..).symm

lemma chart_eq (p : πpath B.anchor x) :
    s.chart p = s.transport p * s.chart (.refl _) := by
  rw [hs.transport_chart, refl_trans]

lemma transport_trans (p : πpath x y) (q : πpath y z) :
    s.transport (p.trans q) = s.transport q * s.transport p := by
  apply mul_right_cancel (b := s.chart (direct B.anchor x))
  rw [_root_.mul_assoc, hs.transport_chart, hs.transport_chart,
    hs.transport_chart, trans_assoc]

lemma transport_symm (p : πpath x y) :
    s.transport p.symm = (s.transport p)⁻¹ := by
  apply mul_left_cancel (a := s.transport p)
  rw [← hs.transport_trans, symm_trans, transport_refl, mul_inv_cancel]

/-! ### Analyticity -/

lemma analytic_inv (p : πpath B.anchor x) (i j) :
    AnalyticAt ℂ (fun y => (s.chart (p.trans (direct x (toU _ y))))⁻¹.val i j) (x : ℂ) :=
  analyticAt_GL_inv _ (hs.analytic p) i j

lemma analytic_transport (x : B.plane) (i j) :
    AnalyticAt ℂ (fun y => (s.transport (direct x (toU _ y))).val i j) (x : ℂ) :=
  analyticAt_matrix_mul _ (fun _ => (s.directChart x)⁻¹.val)
    (hs.analytic (direct B.anchor x))
    (fun _ _ => analyticAt_const) i j

lemma analytic_transport_rev (x : B.plane) (i j) :
    AnalyticAt ℂ (fun y => (s.transport (direct (toU _ y) x)).val i j) (x : ℂ) := by
  have he (y : B.plane) : s.transport (direct y x) = (s.transport (direct x y))⁻¹ := by
    rw [← hs.transport_symm, direct_symm]
  simp_rw [he]
  exact analyticAt_GL_inv _ (hs.analytic_transport x) i j

lemma analytic_directChart {x : B.plane} (h : segment ℝ (B.a : ℂ) x ⊆ B.plane) (i j) :
    AnalyticAt ℂ (fun y => (s.directChart (toU _ y)).val i j) (x : ℂ) := by
  refine (hs.analytic (direct B.anchor x) i j).congr ?_
  filter_upwards [(tendsto_toU x).eventually
    (eventually_direct_trans (x := B.anchor) h)] with y hy
  rw [hy]
  rfl

lemma around (h : JetGeometry B R) : Around s.directChart R := by
  intro i j z hz
  have hb := h.anchor.ball_subset
  exact hs.analytic_directChart (x := ⟨z, hb hz⟩)
    (((convex_ball ..).segment_subset (mem_ball_self (one_div_pos.mpr h.pos)) hz).trans hb) i j

lemma around_inv (h : JetGeometry B R) : Around (s.directChart)⁻¹ R :=
  (hs.around h).inv

/-- System attached to a valid stage. -/
def system : Continuation.System B.poles X where
  T p := (s.transport p).val
  refl x := by rw [transport_refl]; rfl
  trans p q := by rw [hs.transport_trans]; rfl
  analytic := hs.analytic_transport
  analytic_rev := hs.analytic_transport_rev

lemma bounded (R : ℝ) (n : ℕ) :
    ∃ C, ∀ x (p : πpath B.anchor x), Short R n p → BothLE C (s.chart p) := by
  by_cases h : 0 < R
  · obtain ⟨b, -, hb⟩ := hs.system.exists_control h
    let g := s.chart (.refl _)
    refine ⟨Real.exp (n * b) * max ‖g.val‖ ‖g⁻¹.val‖, fun x p hp => ?_⟩
    rw [hs.chart_eq]
    refine BothLE.mul ⟨hb.short hp, ?_⟩ ⟨le_max_left .., le_max_right ..⟩
    rw [← hs.transport_symm]
    exact hb.short hp.symm
  exact ⟨1, fun x p hp => (h ((B.pos_real.trans_eq B.norm_a.symm).trans_le
    hp.source.norm_le)).elim⟩

end Valid
end Stage

/-! ## The base measurement as a stage -/

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]

namespace Core
variable (C : Core T F)

/-- Stage of linear coordinates, without the sheets. -/
def stage : Stage C.toBase (F ⊕ T) := ⟨C.MC, C.A⟩

lemma valid : C.stage.Valid := ⟨C.A_mon, C.A_analytic⟩

lemma MC_refl : C.MC (.refl _) = 1 := C.valid.mon_refl
lemma MC_trans (p q : C.Loop) : C.MC (p.trans q) = C.MC q * C.MC p := C.valid.mon_trans ..
lemma MC_symm (p : C.Loop) : C.MC p.symm = (C.MC p)⁻¹ := C.valid.mon_symm ..

lemma Ainv₂₁ {x} (p : πpath C.anchor x) : (C.A p)⁻¹.val.toBlocks₂₁ = 0 :=
  toBlocks₂₁_units_inv (C.A₂₁ p)

lemma Ainv₂₂ {x} (p : πpath C.anchor x) : (C.A p)⁻¹.val.toBlocks₂₂ = C.P⁻¹.val := by
  have h : upperGL₂₂ _ (C.A₂₁ p) = C.P := Units.ext (C.A₂₂ p)
  rw [← h, upperGL₂₂_inv_val]

lemma MC_eq (p : C.Loop) : C.MC p = (C.A (.refl _))⁻¹ * C.A p := by
  simpa [stage] using (C.valid.chart_ratio p (.refl _)).symm

lemma MC₂₁ (p : C.Loop) : (C.MC p).val.toBlocks₂₁ = 0 := by
  rw [C.MC_eq, Units.val_mul]
  exact toBlocks₂₁_mul_zero (C.Ainv₂₁ _) (C.A₂₁ p)

lemma MC₂₂ (p : C.Loop) : (C.MC p).val.toBlocks₂₂ = 1 := by
  rw [C.MC_eq, Units.val_mul, toBlocks₂₂_mul_upper (C.Ainv₂₁ _), C.Ainv₂₂, C.A₂₂, Units.inv_mul]

private lemma inj_MC :
    Function.Injective (GeneralLinearGroup.map (n := F ⊕ T) (algebraMap ℤ ℂ)) :=
  fun _ _ h => Units.ext (Matrix.map_injective (FaithfulSMul.algebraMap_injective ℤ ℂ)
    (congrArg Units.val h))

lemma M_refl : C.M (.refl _) = 1 :=
  inj_MC ((C.MC_refl).trans (map_one _).symm)

lemma M_trans (p q : C.Loop) : C.M (p.trans q) = C.M q * C.M p :=
  inj_MC ((C.MC_trans ..).trans (map_mul ..).symm)

lemma M_symm (p : C.Loop) : C.M p.symm = (C.M p)⁻¹ :=
  inj_MC ((C.MC_symm ..).trans (map_inv ..).symm)

lemma M₂₁ (p : C.Loop) : (C.M p).val.toBlocks₂₁ = 0 := by
  apply Matrix.map_injective (FaithfulSMul.algebraMap_injective ℤ ℂ)
  dsimp only
  rw [Matrix.map_zero _ (map_zero _)]
  exact C.MC₂₁ p

lemma M₂₂ (p : C.Loop) : (C.M p).val.toBlocks₂₂ = 1 := by
  apply Matrix.map_injective (FaithfulSMul.algebraMap_injective ℤ ℂ)
  dsimp only
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  exact C.MC₂₂ p

/-! ### Transported probes -/

lemma writeCol_refl : C.writeCol (.refl _) = C.W := by
  rw [FlatData.writeCol, C.MC_refl, Units.val_one, toBlocks₁₁_one, one_mulVec]

lemma writeCol_trans (p q : C.Loop) :
    C.writeCol (p.trans q) = (C.MC q).val.toBlocks₁₁ *ᵥ C.writeCol p := by
  rw [FlatData.writeCol, C.MC_trans, Units.val_mul, toBlocks₁₁_mul_upper (C.MC₂₁ _),
    ← mulVec_mulVec]
  rfl

lemma readRow_refl : C.readRow (.refl _) = C.R := by
  rw [FlatData.readRow, C.M_refl, inv_one, Units.val_one, vecMul_one]

lemma readRow_trans (p q : C.Loop) :
    C.readRow (p.trans q) = C.readRow p ᵥ* (C.M q)⁻¹.val := by
  rw [FlatData.readRow, C.M_trans, _root_.mul_inv_rev, Units.val_mul, ← vecMul_vecMul]
  rfl

lemma readC_refl : C.readC (.refl _) = fun i => (C.R i : ℂ) := by
  funext i
  simp [FlatData.readC, C.readRow_refl]

lemma readC_trans (p q : C.Loop) :
    C.readC (p.trans q) = C.readC p ᵥ* (C.MC q)⁻¹.val := by
  funext i
  change algebraMap ℤ ℂ (C.readRow (p.trans q) i) = _
  rw [readRow_trans, RingHom.map_vecMul, FlatData.MC, ← map_inv]
  rfl

lemma readC_eq (p : C.Loop) :
    C.readC p = (fun i => (C.R i : ℂ)) ᵥ* (C.MC p)⁻¹.val := by
  simpa only [refl_trans, readC_refl] using C.readC_trans (.refl _) p

end Core

/-! ## Finiteness of measurement complexity -/

namespace FlatData
variable (C : FlatData T F)

/-- Certification of complexity by data on a carrier. The carrier itself can
live at any geometry scale. -/
lemma complexity_of_carrier
    (hmon : ∀ p q : C.Loop, C.M (p.trans q) = C.M q * C.M p)
    (K : Carrier R C.anchor) (A : ℕ) (hg : JetGeometry C.toBase A)
    (hd : Fintype.card F + Fintype.card T ≤ A)
    (hr : ∀ i, ‖C.R i‖ ≤ A)
    (hl : ∀ p ∈ K.letters, ∀ i j, ‖(C.M p).val i j‖ ≤ A) :
    C.Complexity (A ^ 2) := by
  have ha : 0 < A := by exact_mod_cast hg.pos
  have hle : A ≤ A ^ 2 := le_self_pow₀ ha (by decide)
  have hle' := Nat.cast_le (α := ℝ) |>.mpr hle
  refine ⟨hg.mono hle', hd.trans hle, fun i => (hr i).trans hle', ?_⟩
  intro r n p hp i j
  refine ((C.M p).val.entry_le_opNorm i j).trans ?_
  refine words_induction (P := fun n p => ‖(C.M p).val‖ ≤ ((A ^ 2 : ℕ) : ℝ)^n)
    ?_ ?_ (K.loop_short hp)
  · have he : C.M (.refl _) = 1 := by
      apply mul_left_cancel (a := C.M (.refl _))
      rw [← hmon, refl_trans, mul_one]
    rw [he, pow_zero]
    exact opNorm_one_le
  intro n p ih q hq
  rw [hmon, Units.val_mul, pow_succ']
  refine (linfty_opNorm_mul ..).trans (mul_le_mul ?_ ih (norm_nonneg _) (Nat.cast_nonneg _))
  refine (opNorm_le_card (Nat.cast_nonneg _) (hl q hq)).trans ?_
  rw [Fintype.card_sum, Nat.cast_pow, sq]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (Nat.cast_nonneg _)

theorem exists_complexity [CarrierClaim]
    (hmon : ∀ p q : C.Loop, C.M (p.trans q) = C.M q * C.M p) :
    ∃ A, C.Complexity A := by
  obtain ⟨r, hg⟩ := (eventually_jetGeometry C.toBase).exists
  obtain ⟨K⟩ := CarrierClaim.carrier hg.toGeometry hg.anchor
  have hl : ∀ᶠ A : ℕ in atTop, ∀ p ∈ K.letters, ∀ i j, ‖(C.M p).val i j‖ ≤ A :=
    K.letters.eventually_all.mpr fun _ _ => eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have hr : ∀ᶠ A : ℕ in atTop, ∀ i, ‖C.R i‖ ≤ A :=
    eventually_all.mpr fun _ => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨A, hr, hl, hd, hA⟩ := (hr.and (hl.and
    ((eventually_ge_atTop (Fintype.card F + Fintype.card T)).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r))))).exists
  exact ⟨_, C.complexity_of_carrier hmon K A (hg.mono hA) hd hr hl⟩

end FlatData

lemma Core.complexity_of_carrier (C : Core T F)
    (K : Carrier R C.anchor) (A : ℕ) (hg : JetGeometry C.toBase A)
    (hd : Fintype.card F + Fintype.card T ≤ A)
    (hr : ∀ i, ‖C.R i‖ ≤ A)
    (hl : ∀ p ∈ K.letters, ∀ i j, ‖(C.M p).val i j‖ ≤ A) :
    C.Complexity (A ^ 2) :=
  C.toFlatData.complexity_of_carrier C.M_trans K A hg hd hr hl

theorem ComplexityTheorem.assemblyStep [CarrierClaim] : ComplexityTheorem :=
  ⟨fun C => C.toFlatData.exists_complexity C.M_trans⟩

/-! ## Obtaining short trajectories -/

open Module

/-- A cyclic vector generates in few steps with respect to carrier letters. -/
lemma _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.span_short
    {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {a : Finset ℂ} {x : U a} (K : Carrier R x)
    (v : πpath x x → V) (T : πpath x x → V →ₗ[k] V)
    (h : ∀ p q, v (p.trans q) = T q (v p)) :
    Submodule.span k (v '' {p | Short R (finrank k V * ⌈R^30⌉₊) p}) =
      Submodule.span k (Set.range v) := by
  let S (n : ℕ) := (words K.letters n : Set (πpath x x))
  let L (n : ℕ) := Submodule.span k (v '' S n)
  have hm : Monotone L := monotone_nat_of_le_succ fun n => by
    refine Submodule.span_mono (Set.image_mono fun p hp => ?_)
    have hh := words_step hp K.refl_mem
    rw [trans_refl] at hh
    exact hh
  obtain ⟨n, hn, he⟩ : ∃ n ≤ finrank k V, L (n+1) ≤ L n := by
    by_contra! hh
    have hg (i : ℕ) (hi : i ≤ finrank k V + 1) : i ≤ finrank k (L i) := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        exact lt_of_le_of_lt (ih (by omega)) (Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_not_ge (hm (Nat.le_succ i)) (hh i (by omega))))
    exact (Nat.lt_succ_self _).not_ge ((hg _ le_rfl).trans (Submodule.finrank_le _))
  have hf (q) (hq : q ∈ K.letters) : L n ≤ (L n).comap (T q) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, hp, rfl⟩
    change T q (v p) ∈ L n
    rw [← h]
    exact he (Submodule.subset_span ⟨_, words_step hp hq, rfl⟩)
  have hv : Submodule.span k (Set.range v) ≤ L n := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    obtain ⟨m, hp⟩ := K.word_exists p
    refine words_induction (P := fun _ p => v p ∈ L n) ?_ ?_ hp
    · exact hm (Nat.zero_le n) (Submodule.subset_span ⟨_, mem_words_zero.mpr rfl, rfl⟩)
    intro _ p hp q hq
    rw [h]
    exact hf q hq hp
  exact le_antisymm (Submodule.span_mono (Set.image_subset_range ..))
    ((hv.trans (hm hn)).trans (Submodule.span_mono (Set.image_mono fun _ hp => K.word_short hp)))

lemma Quick.mono {p : B.Loop} (hp : Quick R p) (hR : 0 < R) (hle : R ≤ R') :
    Quick R' p :=
  Short.mono hp hR hle (Nat.ceil_mono hle)

private lemma pick_basis {ι : Type} [Fintype ι] (v : B.Loop → ι → ℂ)
    (S : Set B.Loop) (h : Submodule.span ℂ (v '' S) = ⊤) :
    ∃ (u : ι → B.Loop) (b : Basis ι ℂ (ι → ℂ)), (∀ i, u i ∈ S) ∧ (∀ i, v (u i) = b i) := by
  let c := Basis.ofSpan h.ge
  let b := c.reindex (c.indexEquiv (Pi.basisFun ℂ ι))
  have he (i) : b i ∈ v '' S :=
    Basis.ofSpan_subset h.ge ⟨_, (c.reindex_apply _ i).symm⟩
  choose u hu he using he
  exact ⟨u, b, hu, he⟩

namespace Core

/-- Choices of transported probes forming bases at the anchor. -/
structure Scout (C : Core T F) where
  u : F ⊕ T → C.Loop
  v : F → C.Loop
  b : Basis (F ⊕ T) ℂ (F ⊕ T → ℂ)
  c : Basis F ℂ (F → ℂ)
  read (i) : C.readC (u i) = b i
  write (i) : C.writeCol (v i) = c i

def Scout.Fast {C : Core T F} (s : C.Scout) (A : ℕ) :=
  (∀ i, Quick ((A ^ 31 : ℕ) : ℝ) (s.u i)) ∧ (∀ i, Quick ((A ^ 31 : ℕ) : ℝ) (s.v i))

lemma scout [CarrierClaim] (C : Core T F) {A : ℕ} (h : C.Complexity A) :
    ∃ s : C.Scout, s.Fast A := by
  obtain ⟨K⟩ := CarrierClaim.carrier h.toGeometry h.toJetGeometry.anchor
  obtain ⟨u, b, hu, hb⟩ := pick_basis C.readC _
    ((K.span_short C.readC (fun q => vecMulLinear (C.MC q)⁻¹.val) C.readC_trans).trans
      C.reader_span)
  obtain ⟨v, c, hv, hc⟩ := pick_basis C.writeCol _
    ((K.span_short C.writeCol (fun q => mulVecLin (C.MC q).val.toBlocks₁₁)
        C.writeCol_trans).trans C.writer_span)
  have hle : (A : ℝ) ≤ ((A ^ 31 : ℕ) : ℝ) := by
    rw [Nat.cast_pow]; exact le_self_pow₀ h.one_le (by decide)
  refine ⟨⟨u, v, b, c, hb, hc⟩, fun i => Short.mono (hu i) h.pos hle ?_,
    fun i => Short.mono (hv i) h.pos hle ?_⟩
  · rw [finrank_fintype_fun_eq_card, Fintype.card_sum, ← Nat.cast_pow,
      Nat.ceil_natCast, Nat.ceil_natCast, pow_succ' A 30]
    exact Nat.mul_le_mul_right _ h.dim
  · rw [finrank_fintype_fun_eq_card, ← Nat.cast_pow,
      Nat.ceil_natCast, Nat.ceil_natCast, pow_succ' A 30]
    exact Nat.mul_le_mul_right _ h.dimF

end Core

end OAI.NumberTheory.Transcendence.MumfordTate.L
