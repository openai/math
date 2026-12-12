module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Integral
public import OAI.NumberTheory.Transcendence.Geo.Betti.DegreeOne
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XCellBetti

/-!
# Generation of abelian-variety cohomology

Transfer from the torus; in particular integer multiplications act via powers.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open Cell Betti

/-- Generation in degree one for real tori over field coefficients. -/
class AVDegreeOneTheory : Prop where
  torus (K : Type) [Field K] (n : ℕ) :
    DegreeOneGenerated K (Mark.Torus (Fin n))

namespace AbVar

variable [ExpTheory] [AVDegreeOneTheory] {S : Scheme.{0}} {A : AGp S}
  (h : A.AbVar) (s : S.pt ℂ) (K : Type) [Field K]
include h

lemma degreeOneGeneratedPt : DegreeOneGenerated K (A.pt s) := by
  obtain ⟨m,hm⟩ := h.exists_mark s
  exact (AVDegreeOneTheory.torus K _).homeomorph
    { toEquiv := (m.torus h.toGood hm).toEquiv
      continuous_toFun := m.continuous_torus h.toGood hm
      continuous_invFun := m.continuous_torus_symm h.toGood hm }

lemma degreeOneGenerated : DegreeOneGenerated K (A.alg.pt s) :=
  h.degreeOneGeneratedPt s K

lemma pull_alg_smul (m i : ℤ) (x) :
    pullH K ((m • 𝟙 A).alg.an s) i x = (m ^ i.toNat) • x := by
  have := h.toGood.pathConnected s
  let f : C(A.pt s,A.pt s) := (m • 𝟙 A).alg.an s
  have e : f = m • ContinuousMap.id _ := by
    refine ContinuousMap.ext fun a => ?_
    change (m • 𝟙 A).alg.pt (A.rawEquiv s a) = A.rawEquiv s (m • a)
    rw [alg_pt]
    simp
  change pullH K f i x = _
  rw [e, (h.degreeOneGeneratedPt s K).pull_zsmul, pullH_id]
  rfl

lemma pullB_smul (m i : ℤ) (x) :
    pullB s K i (singleMap (m • 𝟙 A).alg) x = (m ^ i.toNat) • x := by
  apply (singleB s K i A.alg).injective
  rw [singleB_pullB, h.pull_alg_smul, map_zsmul]

end AbVar

end OAI.NumberTheory.Transcendence.AGp
