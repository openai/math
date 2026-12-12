module

public import OAI.NumberTheory.Transcendence.Exponential.CM.End
public import OAI.NumberTheory.Transcendence.Exponential.CM.Spectral

/-!
# The CM type on homology

For any CM datum in marked coordinates, one can choose a matching
field-action basis. This gives pure vectors and Lie eigenvectors,
detecting the holomorphic type.

Conversely, a pure basis on a marked abelian variety determines a CM
action.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.CMData
open AlgebraicGeometry Module Matrix AGp NumberField

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (D : CMData E)

/-- Field element integrally represented after clearing denominators. -/
lemma denom (r : E) : ∃ k : ℕ, 0 < k ∧ ∃ f, D.Acts f (k • r) := by
  obtain ⟨k, hk, f, e⟩ := EndQ.denom (D.action r)
  exact ⟨k, hk, f, by rw [Acts, map_nsmul, e]; rfl⟩

variable [ExpTheory]

variable {n : Type*} [Fintype n] [DecidableEq n] (m : D.A.Mark cmPt n)

/-- A matching field-action basis in marked coordinates. -/
def Match (b : Basis n ℚ E) : Prop :=
  ∀ r, m.endoQ (D.action r) = dualAction b r

lemma exists_match : ∃ b, D.Match m b := by
  have hc : Fintype.card n = finrank ℚ E := by
    rw [← finrank_eq_card_basis m.basisRat, D.av.finrank_latticeQ_dim, D.degree]
  obtain ⟨b, hb⟩ := exists_dualAction ((m.endoQ).toRingHom.comp D.action) hc
  exact ⟨b, fun r => DFunLike.congr_fun hb.symm r⟩

namespace Match

variable {D m} {b : Basis n ℚ E} (h : D.Match m b)
include h

lemma rep {f r} (hf : D.Acts f r) :
    m.Rep m (f.d cmPt) (dualAction b r) := by
  rw [← h, hf]
  exact m.rep_ratEnd f

lemma split : SplitComparison b m.period D.Acts where
  surj v := by
    obtain ⟨z, rfl⟩ := m.real.surjective v
    exact ⟨_, m.period_real z⟩
  denom := D.denom
  action hf x := by rw [(h.rep hf).period, dualAction_mulVec, map_smul]

lemma hol_iff (x : E →+* ℂ) : D.Hol x ↔ m.period (x ∘ b) ≠ 0 := by
  constructor
  · rintro ⟨_, hω, hne⟩
    exact h.split.ne_of_eigen hω hne
  · intro hne
    obtain ⟨ω, hω, _, he⟩ := h.split.exists_eigen hne
    exact ⟨ω, hω, fun h => he (by rw [h]; rfl)⟩

lemma exists_pure : ∃ p : CMType E, p.Pure m.J b :=
  CMType.exists_basis_pure b (fun r => by rw [← h]; exact m.comm_endoQ _) m.J_sq

lemma hasType_of_pure {p : CMType E} (hp : p.Pure m.J b) :
    D.HasType p := by
  intro x
  rw [h.hol_iff]
  by_cases hx : x ∈ p
  · exact iff_of_true (m.period_ne (comp_basis_ne_zero b x)
      (by simpa [CMType.weight, hx] using hp x)) hx
  · exact iff_of_false (not_not.mpr (m.period_eq_zero_iff.mpr
      (by simpa [CMType.weight, hx] using hp x))) hx

lemma pure {p : CMType E} (hp : D.HasType p) :
    p.Pure m.J b := by
  obtain ⟨p', hp'⟩ := h.exists_pure
  have e : p = p' := SetLike.ext (fun x => (hp x).symm.trans (h.hasType_of_pure hp' x))
  exact e.symm ▸ hp'

end Match

lemma exists_hasType : ∃ p, D.HasType p := by
  obtain ⟨m, _⟩ := D.av.exists_mark_dim cmPt
  obtain ⟨b, hb⟩ := D.exists_match m
  obtain ⟨p, hp⟩ := hb.exists_pure
  exact ⟨p, hb.hasType_of_pure hp⟩

lemma hol_star (x : E →+* ℂ) : D.Hol (star x) ↔ ¬D.Hol x := by
  obtain ⟨p, hp⟩ := D.exists_hasType
  rw [hp _, hp _]
  simp

lemma hol_alg {x} (hx : D.Hol x) :
    ∃ ω, D.HolEigen x ω ∧ LieAlgebraic ω ∧ ω ≠ 0 := by
  obtain ⟨m, _⟩ := D.av.exists_mark_dim cmPt
  obtain ⟨b, hb⟩ := D.exists_match m
  obtain ⟨ω, hω, ha, he⟩ := hb.split.exists_eigen ((hb.hol_iff x).mp hx)
  exact ⟨ω, hω, ha, fun h => he (by rw [h]; rfl)⟩

lemma holEigen_proportional {x ω} (hω : D.HolEigen x ω) (ne : ω ≠ 0)
    {ω'} (hω' : D.HolEigen x ω') : ∃ c : ℂ, c • ω = ω' := by
  obtain ⟨m, _⟩ := D.av.exists_mark_dim cmPt
  obtain ⟨_, h⟩ := D.exists_match m
  exact h.split.eigen_proportional hω ne hω'

omit [ExpTheory] in
lemma dim_pos : 0 < D.A.dim := by
  have := finrank_pos (R := ℚ) (M := E)
  rw [D.degree] at this
  omega

lemma not_nonCM : ¬(∀ f : D.A.End, ∃ n : ℤ, f = n) := by
  obtain ⟨m, _⟩ := D.av.exists_mark_dim cmPt
  obtain ⟨b, hb⟩ := D.exists_match m
  let x : E →+* ℂ := Classical.choice inferInstance
  intro h
  have e : star x = x := by
    ext r
    obtain ⟨k, hk, f, hf⟩ := D.denom r
    obtain ⟨z, rfl⟩ := h f
    have zact : dualAction b (k • r) = z := by
      rw [← hb, show D.action _ = D.A.ratEnd (z : D.A.End) from hf, map_intCast, map_intCast]
    have key (y : E →+* ℂ) : y (k • r) = z := by
      apply smul_left_injective ℂ (comp_basis_ne_zero b y)
      dsimp only
      rw [← dualAction_mulVec, zact]
      change Matrix.mulVec ((Rat.castHom ℂ).mapMatrix _) _ = _
      rw [map_intCast, intCast_mulVec]
    simpa [map_nsmul, hk.ne'] using (key (star x)).trans (key x).symm
  have := D.hol_star x
  rw [e] at this
  exact iff_not_self this

section OfBasis
variable [HomTheory]
variable {A : AGp (Sp qbar)} (hA : A.AbVar) (mA : A.Mark cmPt n) (b : Basis n ℚ E)
  {p : CMType E} (hp : p.Pure mA.J b)

/-- CM datum determined by a pure basis in marked coordinates. -/
def ofPure : CMData E where
  A := A
  av := hA
  degree := by
    rw [finrank_eq_card_basis b, ← finrank_eq_card_basis mA.basisRat, hA.finrank_latticeQ_dim]
  action := (mA.exists_action hA (dualAction b) (CMType.commute_of_basis_pure b hp)).choose

lemma ofPure_match : (ofPure hA mA b hp).Match mA b :=
  (mA.exists_action hA _ (CMType.commute_of_basis_pure b hp)).choose_spec

lemma ofPure_hasType : (ofPure hA mA b hp).HasType p :=
  (ofPure_match hA mA b hp).hasType_of_pure hp

end OfBasis

end OAI.NumberTheory.Transcendence.Exponential.CMData
