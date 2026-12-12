module

public import OAI.NumberTheory.Transcendence.Groups.Group.Equations
public import OAI.NumberTheory.Transcendence.MumfordTate.A.Determinant
public import OAI.NumberTheory.Transcendence.Groups.RSys.ChevalleyDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.E.EffectiveDefs
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Growth
public import OAI.NumberTheory.Transcendence.MumfordTate.A.DegreeBound
public import OAI.NumberTheory.Transcendence.Groups.Motion.Power
public import OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker

/-!
# Rounding: application to geometric systems

Assume the comparison results on X. Here we specialize a number of
lemmas for applying the rounding procedure to X.

Via the effective part of E we will have the low-degree equations.
The weight bound (take any bound for indices of the Hodge filtration)
then lets us compute equations as well as a component exponent.
-/

@[expose] public noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate.Round

open Groups

variable {n : Type} [DecidableEq n] [Fintype n]

open MatrixApprox in
lemma projectiveSeparator [Chevalley] {G : Subgroup (GL n ℂ)}
    (hc : ZClosed (SetLike.coe G)) (hr : DefinedOver ℚ (SetLike.coe G)) :
    ProjectiveSeparator G := by
  obtain ⟨ι,d,v,hne,hline⟩ := Chevalley.transpose ℚ G hc hr
  refine projectiveSeparator_of_line v hne
    (fun i g => piKronecker (fun _ : Fin (d i) => g.valᵀ))
    ?_ ?_ ?_ hline
  · intro; simp
  · intros; rw [Units.val_mul, transpose_mul, ← piKronecker_mul]
  · intro i a b
    refine ⟨∏ j, MvPolynomial.X (b j, a j), ?_⟩
    intro g
    simp [ev, piKronecker_apply]

variable {K : IntermediateField ℚ ℂ} {X : Sys K n}
variable {ρ : GK K →* GL n ZHat}

def HodgeBounds (X : Sys K n) (W : ℕ) : Prop :=
  X.F RI.hod (- (W : ℤ)) = ⊤ ∧ X.F RI.hod ((W : ℤ) + 1) = ⊥

structure Prepared [NumberField K] (X : Sys K n) (ρ : GK K →* GL n ZHat)
    (e : n) (W : ℕ) : Prop where
  results : X.ComparisonResults
  realizes (p g) : X.rho p g = realize ρ p g
  tate : Tate X.group e
  weight (s) : tau e (X.T (.hod (s,1))) = (s : ℂ)
  ne : tau e X.P⁻¹ ≠ 0
  bounds : HodgeBounds X W

variable {e : n} {W : ℕ}

theorem natAbs_le_of_bounds {w : n → ℤ} {b : GL n ℂ}
    (hw : X.IsMuBasis RI.hod w b) (hex : X.Exhausts RI.hod)
    (hb : HodgeBounds X W) (i : n) :
    (w i).natAbs ≤ W := by
  have h (j) : X.F RI.hod j = weightedBasisFil w b j := by
    rw [weightedBasisFil_eq_weightFiltration]
    exact hex.f_eq_weightFiltration (fun t => (hw t).symm) _
  have hl : ∀ j, b.val.col i ∈ X.F RI.hod j ↔ j ≤ w i := by
    intro j
    rw [h]
    refine ⟨fun hv => ?_, weightedBasisFil_mem_col _ _ _ _⟩
    rw [weightedBasisFil_mem_iff] at hv
    by_contra! hj
    specialize hv i hj
    change (b⁻¹.val * b.val) i i = 0 at hv
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_apply_eq] at hv
    exact one_ne_zero hv
  have hlo := (hl (- (W : ℤ))).mp (by rw [hb.1]; trivial)
  have hhi : ¬ (W : ℤ) + 1 ≤ w i := by
    rw [← hl, hb.2]
    intro he
    have := (hl (w i + 1)).mp (bot_le (a := X.F _ _) he)
    omega
  omega

namespace Prepared

variable [NumberField K] (h : Prepared X ρ e W)
include h

theorem pi_eq : E.piGroup ρ = X.group := by
  apply le_antisymm
  · refine zSubgroupClosureOver_minimal ?_ X.zClosed_group X.definedOver_group
    exact Set.iUnion_subset fun p => Set.range_subset_iff.mpr fun g =>
      h.realizes p g ▸ X.rho_mem_group p g
  · let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    rw [← h.results.etGroup_eq p]
    exact zSubgroupClosure_minimal (Set.range_subset_iff.mpr fun g =>
      h.realizes p g ▸ E.realize_mem_piGroup ρ p g) (E.piGroup_closed ρ)

theorem dense : TwoDense X.group := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  refine ⟨Arith.Local.stdEmbInt 2, 1, Set.range (X.rho p),
    h.results.components.monodromy_closure p, ?_⟩
  rintro _ ⟨g,rfl⟩
  refine ⟨GeneralLinearGroup.map (ZHat.proj p) (ρ g), ?_⟩
  rw [h.realizes, realize_apply, one_mul, inv_one, mul_one]
  rfl

theorem pow (g) (hg : g ∈ X.group) :
    g ^ A3.componentExp (Fintype.card n) ∈ X.mt RI.hod := by
  rw [h.results.mt_eq]
  exact A3.pow_componentExp_mem h.dense hg

theorem mem_mt_iff (g) :
    g ∈ X.mt RI.hod ↔
      ∃ a ∈ X.group, ∃ b ∈ X.group,
        a ^ A3.componentExp (Fintype.card n) *
          b ^ A3.componentExp (Fintype.card n) = g := by
  constructor
  · have hc := zConnected_zIdentityComponent X.group
    rw [← h.results.mt_eq] at hc
    intro hg
    obtain ⟨a,ha,b,hb,he⟩ := hc.exists_pow_mul_pow (X.zClosed_mt _)
      (A3.componentExp_pos (Fintype.card n)).ne' hg
    exact ⟨a, X.mt_le_group _ ha, b, X.mt_le_group _ hb, he⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact (X.mt _).mul_mem (h.pow a ha) (h.pow b hb)

theorem separators [Chevalley] [RatGenMHS] [RegularMu] :
    ∃ r l, Separates X.group e r l := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (A3.componentExp_pos (Fintype.card n)).ne'
  have hp (g) (hg : g ∈ X.group) : g ^ k.succ ∈ X.mt RI.hod :=
    hk ▸ h.pow g hg
  exact (projectiveSeparator X.zClosed_group X.definedOver_group).exists_separators h.tate
    (characterLaw_of_mt h.results.mhs X.zClosed_group X.definedOver_group
      h.tate h.weight (X.mt_le_group _) hp)

open MvPolynomial in
theorem mem_group_iff [RatGenMHS] [HodgeSumMHS] {d l}
    (hl : E.EquationsCert ρ (A3.degreeBound (Fintype.card n) W) d l)
    (g : GL n ℂ) :
    g ∈ X.group ↔ ∀ p ∈ l, aeval (glEntries g) p = 0 := by
  obtain ⟨w,b,he⟩ := (HodgeSumMHS.exhausts h.results.mhs).exists_basis
  have hb := natAbs_le_of_bounds he (HodgeSumMHS.exhausts h.results.mhs) h.bounds
  have hg : zIdentityComponent X.group =
      zSubgroupClosureOver ℚ (Set.range (weightedBasisHom w b)) := by
    obtain ⟨M,hM⟩ := h.results.mhs
    have eq : M.mu = weightedBasisHom w b :=
      MonoidHom.ext (fun t => (hM.act _).symm.trans (he t))
    rw [← h.results.mt_eq, hM.mt_eq, RatGenMHS.eq, eq]
  rw [A3.mem_iff_degreeBound h.dense hb hg X.definedOver_group]
  have span := hl.span (algebraMap ℚ ℂ).injective
  rw [h.pi_eq] at span
  constructor
  · intro H p hp
    obtain ⟨hdeg,hrel⟩ := (span (MvPolynomial.map (algebraMap ℤ ℚ) p)).mp
      (Submodule.subset_span ⟨p,hp,rfl⟩)
    simpa only [aeval_map_algebraMap] using H _ hrel hdeg
  · intro H p hp hd
    have le : E.spanEquations ℚ l ≤ LinearMap.ker (aeval (glEntries g)).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨q,hq,rfl⟩
      change aeval (glEntries g) (MvPolynomial.map (algebraMap ℤ ℚ) q) = 0
      rw [aeval_map_algebraMap, H q hq]
    exact le ((span p).mpr ⟨hd,hp⟩)

end Prepared

open MvPolynomial

abbrev Tester (n : Type) := MvPolynomial (Bool × n × n) qbar

/-- A polynomial test cuts down to a single MT coset. -/
def IsTester (X : Sys K n) (p : Tester n) : Prop :=
  aeval (glEntries X.P) p ≠ 0 ∧
    ∀ x ∈ zClosureOver K {X.P}, ∀ y ∈ zClosureOver K {X.P},
      aeval (glEntries x) p ≠ 0 → aeval (glEntries y) p ≠ 0 →
      x⁻¹ * y ∈ X.mt RI.hod

theorem IsTester.iff {p : Tester n} (hp : IsTester X p)
    (ht : X.TorsorComparison) (x) :
    x ∈ zClosureOver qbar {X.P} ↔
      ∃ y ∈ zClosureOver K {X.P}, aeval (glEntries y) p ≠ 0 ∧
        y⁻¹ * x ∈ X.mt RI.hod := by
  have hP : X.P ∈ zClosureOver K {X.P} := subset_zClosureOver (Set.mem_singleton _)
  rw [ht.generic_qbar, Set.mem_ofPred]
  refine ⟨fun hx => ⟨_, hP, hp.1, hx⟩, ?_⟩
  rintro ⟨y, hy, he, hx⟩
  simpa [mul_assoc] using (X.mt _).mul_mem (hp.2 _ hP _ hy hp.1 he) hx

theorem exists_tester [NumberField K] (h : X.ComparisonResults) :
    ∃ p, IsTester X p := by
  let S := zClosureOver K {X.P} \ zClosureOver qbar {X.P}
  have hd : DefinedOver qbar S := by
    apply DefinedOver.inter _ definedOver_zClosureOver.compl
    intro σ hσ
    exact definedOver_zClosureOver σ (fun x => hσ ⟨x, nf_le_qbar K x.prop⟩)
  have hc : ZClosed S := by
    obtain ⟨u,hu,he⟩ := zInducing_subtype_val.zOpen_iff.mp
      (zOpen_zIdentityComponent X.group)
    have hq : S = zClosureOver K {X.P} \ (fun x => X.P⁻¹ * x) ⁻¹' u := by
      ext x
      apply and_congr_right
      intro hx
      rw [h.period.generic, Set.mem_ofPred] at hx
      rw [h.period.generic_qbar, Set.mem_ofPred, h.mt_eq]
      exact not_congr ((Set.ext_iff.mp he) ⟨_,hx⟩).symm
    rw [hq]
    exact zClosed_zClosureOver.sdiff (hu.preimage (regular_const.mul regular_id'))
  have hne : X.P ∉ S := fun hx => hx.2 (subset_zClosureOver (Set.mem_singleton _))
  rw [hc.mem_iff_GLRelations hd] at hne
  push Not at hne
  obtain ⟨p,hp,hne⟩ := hne
  have ok (x) (hx : x ∈ zClosureOver K {X.P}) (he : aeval (glEntries x) p ≠ 0) :
      X.P⁻¹ * x ∈ X.mt RI.hod := by
    change x ∈ {x | X.P⁻¹ * x ∈ X.mt RI.hod}
    rw [← h.period.generic_qbar]
    exact of_not_not fun hu => he (hp x ⟨hx,hu⟩)
  refine ⟨p,hne,fun x hx y hy ex ey => ?_⟩
  simpa [mul_assoc] using (X.mt _).mul_mem ((X.mt _).inv_mem (ok x hx ex)) (ok y hy ey)

theorem jump_inv (X : Sys ⊥ n) (σ : GalC) :
    twist σ X.P⁻¹ * X.P⁻¹⁻¹ ∈ X.group := by
  have hf : Fixes σ (⊥ : IntermediateField ℚ ℂ) := by
    rintro ⟨x,hx⟩
    obtain ⟨q,rfl⟩ := IntermediateField.mem_bot.mp hx
    exact Fixes.rat σ q
  simpa [RSys.jump, twist_inv] using X.group.inv_mem (X.jump_mem_group hf)

theorem Separates.member_iff {r l} (h : Separates X.group e r l)
    (ht : X.TorsorComparison) (he : Tate X.group e) (hne : tau e X.P⁻¹ ≠ 0) (x) :
    x ∈ zClosureOver K {X.P} ↔
      tau e x⁻¹ ≠ 0 ∧ ∀ p ∈ l,
        weightRatio e r p x⁻¹ = weightRatio e r p X.P⁻¹ := by
  rw [← h.orbit_iff he _ hne, ht.generic, Set.mem_ofPred, ← X.group.inv_mem_iff, _root_.mul_inv_rev]

end OAI.NumberTheory.Transcendence.MumfordTate.Round
