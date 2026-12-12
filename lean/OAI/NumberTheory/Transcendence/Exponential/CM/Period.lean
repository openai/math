module

public import OAI.NumberTheory.Transcendence.Exponential.CM.Hol
public import OAI.NumberTheory.Transcendence.Exponential.CM.Comparison
public import OAI.NumberTheory.Transcendence.MixedTate.AV.ExtLift

/-!
# Eigenperiods and spectral period classes

Applying vector-extension theory. We establish existence of eigenperiods,
uniqueness of their class for fixed CM data and embedding, and the
interpretation using holomorphic periods when holomorphic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.CMData

open AlgebraicGeometry CategoryTheory Module NumberField AGp MClass

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (D : CMData E)

/-- Field action lifted to a vector extension. -/
def ActsLift (U : D.A.VecExt) (g : U.total.End) (r : E) : Prop :=
  ∃ f : D.A.End, D.Acts f r ∧ g ≫ U.p = U.p ≫ f

lemma eigen_iff (U x ω) :
    D.Eigen x U ω ↔ SplitComparison.Eigen (D.ActsLift U) x ω := by
  constructor
  · rintro h g r ⟨f, hf, hg⟩
    exact h f r hf g hg
  · intro h f r hf g hg
    exact h g r ⟨f, hf, hg⟩

variable [ExpTheory] [UVETheory]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {D} {m : D.A.Mark cmPt n} {b : Basis n ℚ E}
variable {U : D.A.VecExt} {x : E →+* ℂ}

lemma Match.sharp (hb : D.Match m b) (h : U.Universal) :
    SplitComparison b (m.sharp U) (D.ActsLift U) where
  surj := (m.sharp_bijective D.av.semi h).surjective
  denom r := by
    obtain ⟨k, hk, f, hf⟩ := D.denom r
    obtain ⟨g, hg⟩ := (h.existsUnique_lift U f).exists
    exact ⟨k, hk, g, f, hf, hg⟩
  action := by
    rintro g r ⟨f, hf, hg⟩ x
    rw [(hb.rep hf).sharp hg, dualAction_mulVec, map_smul]

omit [DecidableEq n] in
lemma sharp_x_ne (m : D.A.Mark cmPt n) (b : Basis n ℚ E) (h : U.Universal) (x : E →+* ℂ) :
    m.sharp U (x ∘ b) ≠ 0 :=
  (map_ne_zero_iff _ (m.sharp_bijective D.av.semi h).injective).mpr (comp_basis_ne_zero b x)

lemma exists_eigen (h : U.Universal) (x : E →+* ℂ) :
    ∃ ω, D.Eigen x U ω ∧ LieAlgebraic ω ∧ ω ≠ 0 := by
  obtain ⟨m, _⟩ := D.av.exists_mark_dim cmPt
  obtain ⟨b, hb⟩ := D.exists_match m
  obtain ⟨ω, hω, ha, hn⟩ := (hb.sharp h).exists_eigen (sharp_x_ne m b h x)
  exact ⟨ω, (eigen_iff ..).mpr hω, ha, fun he => hn (by rw [he]; rfl)⟩

lemma Eigen.proportional (h : U.Universal)
    {ω ω'} (he : D.Eigen x U ω) (ha : LieAlgebraic ω) (hne : ω ≠ 0)
    (he' : D.Eigen x U ω') (ha' : LieAlgebraic ω') :
    ∃ c : qbar, (c : ℂ) • ω = ω' := by
  obtain ⟨m, _⟩ := D.av.exists_mark_dim cmPt
  obtain ⟨_, hb⟩ := D.exists_match m
  exact (hb.sharp h).eigen_proportional_alg
    ((eigen_iff ..).mp he) ha hne ((eigen_iff ..).mp he') ha'

lemma Eigen.eigenperiod (h : U.Universal)
    {ω} (he : D.Eigen x U ω) (ha : LieAlgebraic ω) (hne : ω ≠ 0)
    {v} (hv : v ∈ U.total.latticeQ cmPt) (ne : v ≠ 0) :
    D.Eigenperiod x (ω v) := by
  refine ⟨?_, U, h, ω, ha, he, v, hv, rfl⟩
  obtain ⟨m, _⟩ := D.av.exists_mark_dim cmPt
  obtain ⟨_, hb⟩ := D.exists_match m
  obtain ⟨z, rfl⟩ := (m.sharp_mem_iff U v).mp hv
  have hz : z ≠ 0 := by rintro rfl; exact ne (by simp; exact map_zero _)
  have he := (eigen_iff ..).mp he
  exact (hb.sharp h).ne_eigen_apply he ((hb.sharp h).eigen_apply_ne_of_ne he hne) hz

omit [UVETheory] in
lemma exists_lattice_ne (D : CMData E) : ∃ v ∈ D.A.lattice cmPt, v ≠ 0 := by
  have hr : 0 < finrank ℤ (D.A.lattice cmPt) := by
    rw [D.av.finrank_lattice_dim, ← D.degree]
    exact finrank_pos
  have := nontrivial_of_finrank_pos hr
  obtain ⟨v, hv⟩ := exists_ne (0 : D.A.lattice cmPt)
  exact ⟨_, v.property, fun e => hv (Subtype.ext e)⟩

lemma exists_eigenperiod (D : CMData E) (x : E →+* ℂ) : ∃ p, D.Eigenperiod x p := by
  obtain ⟨U, h⟩ := D.av.exists_universal cmPt
  obtain ⟨ω, he, ha, hne⟩ := exists_eigen h x
  obtain ⟨v, hv, hn⟩ := D.exists_lattice_ne
  let w := U.liftZ cmPt ⟨v, hv⟩
  refine ⟨_, he.eigenperiod h ha hne (lattice_le_latticeQ w.property) ?_⟩
  intro e
  have hw : w = 0 := Subtype.ext e
  exact hn (congrArg Subtype.val ((U.liftZ cmPt).map_eq_zero_iff.mp hw))

lemma Eigenperiod.ray {p} (hp : D.Eigenperiod x p)
    (hb : D.Match m b) (U : D.A.VecExt) :
    Ray (m.sharp U (x ∘ b)) (mclass p) := by
  obtain ⟨hne, V, hV, ω, ha, he, v, hv, rfl⟩ := hp
  obtain ⟨z, rfl⟩ := (m.sharp_mem_iff V v).mp hv
  obtain ⟨g, hg⟩ := (hV U).exists
  rw [← Mark.sharp_map hg]
  exact ((hb.sharp hV).ray_of_eigen_apply ((eigen_iff ..).mp he) ha z hne).map_d g

/-- Class of an eigenperiod. -/
def value (D : CMData E) (x : E →+* ℂ) : MClass :=
  mclass (D.exists_eigenperiod x).choose

lemma Match.ray_sharp (hb : D.Match m b) (U : D.A.VecExt) (x : E →+* ℂ) :
    Ray (m.sharp U (x ∘ b)) (D.value x) :=
  (D.exists_eigenperiod x).choose_spec.ray hb U

lemma Match.ray_period (hb : D.Match m b) (x : E →+* ℂ) :
    Ray (m.period (x ∘ b)) (D.value x) := by
  obtain ⟨U, _⟩ := D.av.exists_universal cmPt
  rw [← m.sharp_p U]
  exact (hb.ray_sharp U x).map_d _

lemma Eigenperiod.mclass {p} (hp : D.Eigenperiod x p) : mclass p = D.value x := by
  obtain ⟨m, _⟩ := D.av.exists_mark_dim cmPt
  obtain ⟨b, hb⟩ := D.exists_match m
  obtain ⟨U, h⟩ := D.av.exists_universal cmPt
  exact (hp.ray hb U).unique (hb.ray_sharp U x) (sharp_x_ne m b h x)

lemma eigenperiod_iff_value {p} :
    D.Eigenperiod x p ↔ p ≠ 0 ∧ mclass p = D.value x :=
  ⟨fun hp => ⟨hp.ne, hp.mclass⟩,
    fun ⟨hne, he⟩ => (D.exists_eigenperiod x).choose_spec.of_mclass_eq hne he⟩

lemma HolEigen.has {ω} (he : D.HolEigen x ω) (ha : LieAlgebraic ω)
    {v} (hv : v ∈ D.A.latticeQ cmPt) :
    Has (ω v) (D.value x) := by
  obtain ⟨m, _⟩ := D.av.exists_mark_dim cmPt
  obtain ⟨b, hb⟩ := D.exists_match m
  obtain ⟨z, hz⟩ := m.rat.surjective ⟨v, hv⟩
  rw [← show (m.rat z).val = v from congrArg Subtype.val hz, ← m.period_rat]
  exact hb.split.has_eigen_apply (hb.ray_period x) he ha z

lemma HolEigen.eigenperiod {ω} (he : D.HolEigen x ω) (ha : LieAlgebraic ω)
    {v} (hv : v ∈ D.A.latticeQ cmPt) (ne : ω v ≠ 0) :
    D.Eigenperiod x (ω v) :=
  eigenperiod_iff_value.mpr ⟨ne, he.has ha hv ne⟩

lemma Match.has_sharp (hb : D.Match m b) (U : D.A.VecExt) (x : E →+* ℂ)
    {ι : Type*} (d : Basis ι qbar U.total.ratLie) (i : ι) :
    Has ((extendBasis cmPt d).repr (m.sharp U (x ∘ b)) i) (D.value x) :=
  hb.ray_sharp _ _ _ (LieAlgebraic.coord d i)

lemma exists_period_vector (hx : D.Hol x) (hd : D.A.dim = 1) :
    ∃ p, D.Eigenperiod x p ∧ ∃ v : D.A.ratLie, v ≠ 0 ∧
      p • D.A.extend cmPt v ∈ D.A.lattice cmPt := by
  obtain ⟨ω, he, ha, hne⟩ := D.hol_alg hx
  obtain ⟨u, hu⟩ : ∃ u, ω (D.A.extend cmPt u) ≠ 0 :=
    not_forall.mp (fun h => hne (LinearMap.ext_on_range (D.A.span_extend _) h))
  have hn : D.A.extend cmPt u ≠ 0 := fun h => hu (by rw [h, map_zero])
  have ht : finrank ℂ (D.A.Lie cmPt) = 1 := (D.A.finrank_lie_eq _).trans hd
  obtain ⟨w, hw, ne⟩ := D.exists_lattice_ne
  obtain ⟨c, rfl⟩ : ∃ c : ℂ, c • _ = w :=
    Submodule.mem_span_singleton.mp (((finrank_eq_one_iff_of_nonzero _ hn).mp ht).ge
      Submodule.mem_top)
  have hc : c ≠ 0 := fun e => ne (by rw [e, zero_smul])
  have has := (he.has ha (lattice_le_latticeQ hw)).mul_right (qbar.inv_mem (ha u))
  rw [map_smul, smul_eq_mul, mul_assoc, mul_inv_cancel₀ hu, mul_one] at has
  exact ⟨_, eigenperiod_iff_value.mpr ⟨hc, has hc⟩, _, fun e => hn (by rw [e, map_zero]), hw⟩

end OAI.NumberTheory.Transcendence.Exponential.CMData
