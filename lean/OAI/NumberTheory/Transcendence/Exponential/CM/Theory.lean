module

public import OAI.NumberTheory.Transcendence.Exponential.CharObstruction
public import OAI.NumberTheory.Transcendence.Exponential.CM.Data

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential
open NumberField AlgebraicGeometry Matrix Groups

class CMFacts : Prop where
  hol_star {E : Type} [Field E] [NumberField E] [IsCMField E]
    (D : CMData E) (x : E →+* ℂ) : D.Hol (star x) ↔ ¬D.Hol x
  exists_eigenperiod {E : Type} [Field E] [NumberField E] [IsCMField E]
    (D : CMData E) (x : E →+* ℂ) : ∃ p, D.Eigenperiod x p
  hol_eigenperiod {E : Type} [Field E] [NumberField E] [IsCMField E]
    {D : CMData E} {x ω v} :
    D.HolEigen x ω → LieAlgebraic ω →
    v ∈ D.A.latticeQ cmPt → ω v ≠ 0 → D.Eigenperiod x (ω v)
  exists_period_vector {E : Type} [Field E] [NumberField E] [IsCMField E]
    (D : CMData E) {x} : D.Hol x → D.A.dim = 1 →
    ∃ p, D.Eigenperiod x p ∧ ∃ v : D.A.ratLie, v ≠ 0 ∧
      p • D.A.extend cmPt v ∈ D.A.lattice cmPt
  not_nonCM {E : Type} [Field E] [NumberField E] [IsCMField E]
    (D : CMData E) : ¬(∀ f : D.A.End, ∃ n : ℤ, f = n)
  exists_data {E : Type} [Field E] [NumberField E] [IsCMField E]
    (p : CMType E) : ∃ D : CMData E, D.HasType p

class CMTheory : Prop where
  exists_label : ∃ L, IsLabel L ∧ Set.InjOn L cmSpace
  conj_eq {x : MClass} : x ∈ cmSpace → MClass.conj x = x
  capture (s : Finset MClass) (hs : ∀ x ∈ s, x ∈ cmSpace) :
    ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (G : Subgroup (GL n ℂ)) (p : G),
      ZClosed (SetLike.coe G) ∧ ZConnected (SetLike.coe G) ∧ DefinedOver ℚ (SetLike.coe G) ∧
      CharObstruction G p ∧ ∀ x ∈ s,
        ∃ m : ℕ, 0 < m ∧ ∃ χ : G →* ℂˣ, Regular χ ∧ RationalOn qbar χ ∧ mclass (χ p) = m • x

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

def CMData.cmType [CMFacts] (D : CMData E) : CMType E where
  carrier := {x | D.Hol x}
  star_mem_iff_carrier := CMFacts.hol_star D

@[simp] lemma CMData.mem_cmType [CMFacts] (D : CMData E) (x) :
    x ∈ D.cmType ↔ D.Hol x := Iff.rfl

lemma CMData.hasType_cmType [CMFacts] (D : CMData E) : D.HasType D.cmType := fun _ => Iff.rfl

lemma IsLabel.injOn [CMTheory] {L} (h : IsLabel L) : Set.InjOn L cmSpace := by
  obtain ⟨L', h', hι⟩ := CMTheory.exists_label
  exact hι.congr (h'.eqOn h)

namespace CMData

variable {D : CMData E} {x : E →+* ℂ} {p q : ℂ}

lemma label_eq [CMFacts] (D : CMData E) (x) :
    D.label x = D.cmType.label x :=
  D.hasType_cmType.label_eq x

lemma Eigenperiod.mclass_eq [CMTheory] (hp : D.Eigenperiod x p) (hq : D.Eigenperiod x q) :
    mclass p = mclass q := by
  obtain ⟨_, h, hi⟩ := CMTheory.exists_label
  exact hi hp.mem_cmSpace hq.mem_cmSpace
    ((h.eigenperiod hp).trans (h.eigenperiod hq).symm)

lemma Eigenperiod.add_star [CMFacts] [CMTheory] (hp : D.Eigenperiod x p)
    (hq : D.Eigenperiod (star x) q) : mclass p + mclass q = mclass tatePeriod := by
  obtain ⟨_, h, hi⟩ := CMTheory.exists_label
  apply hi (cmSpace.add_mem hp.mem_cmSpace hq.mem_cmSpace) tate_mem_cmSpace
  rw [map_add, h.eigenperiod hp, h.eigenperiod hq, h.tate, label_eq, label_eq, CMType.label_star]
  abel

end CMData

end OAI.NumberTheory.Transcendence.Exponential
