module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Reeve
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Florid

/-!
# Passing to alignment modulo scalar unary corrections
-/

@[expose] public section

noncomputable section

/-! Swap-adjoint laws. -/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Patina

open TimeGroup CompactlySupported Filter Topology InnerProductSpace _root_.MeasureTheory
open scoped PTensor

attribute [local instance low] InnerProductSpace.complexToReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Harmonic G)

local notation "Fib" => H ⊗π[ℝ] H
local notation "Z" => TimeGroup G
local notation "F" z:max => (ContinuousLinearMap.restrictScalars ℝ (H.pull z))
local notation "π" => crossProj H.quat

local notation "Test" => C_c(Z, ℝ)
variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

def Twin (b c : Test) : Prop := ∀ z, c z = scale z⁻¹ * b z⁻¹

variable {b c : C_c(TimeGroup G, ℝ)}

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma Twin.symm (h : Twin b c) : Twin c b := by
  intro z
  rw [h, inv_inv, scale_inv, inv_mul_cancel_left₀ (scale_pos z).ne']

lemma Twin.mu (h : Twin b c) : graphMu c = graphNu b := by
  rw [graphMu_apply, graphNu_apply, ← integral_inv_eq_self]
  simp [h _, mul_comm]

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma crossTwin (t : Fib) (x y : H) :
    ⟪y, π (PTensor.comm ℝ H H t) x⟫_ℝ = ⟪x, π t y⟫_ℝ := by
  induction t with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ h g => simp [inner_add_right, h, g]
  | tmul a b =>
      simp only [PTensor.comm_tmul, crossProj_tmul, QuatStr.proj_rankOne_sum,
        smul_apply, sum_apply, real_inner_smul_right, inner_sum, rankOne_apply]
      simp only [real_inner_comm, mul_comm]

lemma Twin.op (h : Twin b c) (x y : H) :
    ⟪y, graphOpR H c x⟫_ℝ = ⟪x, graphOpR H b y⟫_ℝ := by
  change innerSL ℝ y _ = innerSL ℝ x _
  rw [graphOpR_apply, graphOpR_apply, ← ContinuousLinearMap.integral_comp_comm
    (innerSL ℝ y) (integrable_graph_weight c (H.continuous_pull x)),
    ← ContinuousLinearMap.integral_comp_comm
      (innerSL ℝ x) (integrable_graph_weight b (H.continuous_pull y)),
    ← integral_inv_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change ⟪y, c z⁻¹ • H.pull z⁻¹ x⟫_ℝ = ⟪x, b z • H.pull z y⟫_ℝ
  rw [h, inv_inv, mul_comm, ← smul_smul, real_inner_smul_right,
    real_inner_comm, inner_left, real_inner_smul_right]

lemma Twin.hit {H : Harmonic G} (h : Twin b c) {t : H ⊗π[ℝ] H} (ht : Hit H t b) :
    Hit H (PTensor.comm ℝ H H t) c := by
  unfold Hit at *
  ext x
  apply ext_inner_left ℝ
  intro y
  rw [crossTwin, ht]
  simp [real_inner_smul_right, h.op H]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Patina

/-! Unary corrections. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering

open Forms CategoryTheory HeckeLFunctions CompactlySupported

attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k] {K : Kit k}
  (d : C_c(K.G.Pt, ℝ) →ₗ[ℝ] ℝ)

open TimeGroup Permission Patina
open scoped PTensor

variable (p : C_c(K.G.Pt, ℝ))
variable {U V : Set K.G.Z} (hU : IsOpen U) (hV : IsOpen V)
variable {P Q R : Permission K.G.Z}

local notation "pc" => pair U hU
local notation "pv" => pair V hV
local notation "bare" => single K.G.Z
local notation "S₂" => Fin 2
local notation "Fib" => K.H ⊗π[ℝ] K.H

variable [Points k] [ContinuousConstSMul K.G.Z K.G.Pt] in
structure Studio (m : Metering K) (d : C_c(K.G.Pt, ℝ) →ₗ[ℝ] ℝ) (p : C_c(K.G.Pt, ℝ)) : Prop
    extends m.Florid d where
  valid : m.Valid
  one : d p = 1
  refCmp {U : Set K.G.Z} (hU : IsOpen U) {f} (hf : f ∉ U)
      (t : Fib) (b : CcOn U) (h : Hit K.H t b.val) :
    m.Lights (pair U hU) (rt K hU hf t) (rp K hU hf p b)

namespace Studio

open Analysis.Langlands

abbrev Spot (K : Kit k) (P : Permission K.G.Z) :=
  Tens P.n K.H × P.Dvs K.G.Pt

variable (K) in
def through (f : P ⟶ Q) : Spot K Q →ₗ[ℝ] Spot K P :=
  (K.H.pullTens f.sub).toLinearMap.prodMap (K.G.divPull f)

lemma through_comp [K.G.DivPull] (f : P ⟶ Q) (g : Q ⟶ R) (x) :
    through K (f ≫ g) x = through K f (through K g x) := by
  unfold through
  rw [comp_sub, Harmonic.pullTens_comp, K.G.divPull_comp]
  rfl

lemma through_sub (f : P ⟶ Q) (x y : Spot K Q) :
    through K f (x-y) = through K f x - through K f y :=
  map_sub (through K f) x y

/-- Pure scalar salary. -/
def salary (P : Permission K.G.Z) (i : Fin P.n) (r : ℝ) : Spot K P :=
  (0, P.unary _ i (r • p))

lemma salary_zero (i : Fin P.n) : salary p P i 0 = 0 := by
  rw [salary, zero_smul, map_zero]; rfl

lemma through_salary [ContinuousConstSMul K.G.Z K.G.Pt] [K.G.DivPull]
    (f : P ⟶ Q) (i : Fin Q.n) (j : Fin P.n)
    (h : f.sub.label i = ⟨j, 1⟩) (r) :
    through K f (salary p Q i r) = salary p P j r := by
  change (K.H.pullTens f.sub 0, K.G.divPull f (Q.unary _ _ _)) = _
  rw [map_zero, K.G.divPull_unary, h, K.G.turn_one]; rfl

variable [Points k] [ContinuousConstSMul K.G.Z K.G.Pt]
variable {m : Metering K} {d p} (S : Studio m d p)

def lit (S : Studio m d p) (P : Permission K.G.Z) : Submodule ℝ (Spot K P) :=
  letI : NeZero P.n := ⟨P.pos.ne'⟩
  letI := S.toFlorid.law P
  letI : IsOrderedModule ℝ (P.Dvs K.G.Pt) := instIsOrderedModuleRealDvs P _
  alignedSubmodule (K.g.powerOrders false K.s true P) (K.g.board false true _)
    (K.full (K.ord P.n)) m S.valid

lemma lit_iff (x : Spot K P) :
    x ∈ S.lit P ↔ m.Lights P x.1 x.2 := Iff.rfl

lemma transfer (f : P ⟶ Q) {x} (h : x ∈ S.lit Q) :
    through K f x ∈ S.lit P :=
  S.pull f h

lemma det {x y : Spot K P} (a : x ∈ S.lit P) (b : y ∈ S.lit P) :
    x-y ∈ S.lit P := by
  rw [sub_eq_add_neg x y, ← neg_one_smul ℝ y]
  exact (S.lit P).add_mem a ((S.lit P).smul_mem _ b)

lemma bare_iff (x : Spot K bare) :
    x ∈ S.lit bare ↔ PSquare.trace x.1 = d (x.2.1 0) :=
  S.single x.1 x.2

/-- Every unary pair is equivalent to a salary. -/
lemma reduce (x : Spot K bare) :
    ∃ r, x - salary p bare 0 r ∈ S.lit bare := by
  refine ⟨d (x.2.1 0) - PSquare.trace x.1, (S.bare_iff _).mpr ?_⟩
  simp [salary, S.one]

variable [K.G.DivPull]

lemma ratio (a b : ℝ)
    (h : salary p pc (0 : S₂) a - salary p pc (1 : S₂) b ∈ S.lit pc)
    {f} (hf : f ∉ U) : scale f * a = b := by
  have hp := S.transfer (peg hU hf) h
  rw [bare_iff, through_sub,
    through_salary p _ _ _ (peg_1 hU hf)] at hp
  simpa [salary, through, K.G.divPull_unary, peg_0, S.turn, S.one, sub_eq_zero, mul_comm] using hp.symm

/-- Removal of unary corrections by comparing at two different times. -/
lemma compare {f g} (hf : f ∉ U) (hg : g ∉ U) (ne : scale f ≠ scale g)
    (x : Spot K pc) (a b : ℝ)
    (ha : x - salary p pc (0 : S₂) a ∈ S.lit pc)
    (hb : x - salary p pc (1 : S₂) b ∈ S.lit pc) :
    x ∈ S.lit pc := by
  have h := S.det hb ha
  rw [sub_sub_sub_cancel_left (c := x)] at h
  have eq := (S.ratio hU a b h hf).trans (S.ratio hU a b h hg).symm
  have e : a = 0 := by
    by_contra he
    exact ne (mul_right_cancel₀ he eq)
  rw [e, salary_zero, sub_zero x] at ha
  exact ha

end Studio

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering
