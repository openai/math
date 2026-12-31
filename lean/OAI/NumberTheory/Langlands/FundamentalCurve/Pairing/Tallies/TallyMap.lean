module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Tally
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.RunsMap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.Carries

/-! # Substitution on tallies -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]

variable (U : Setup D P) (X : D.Test) (F : Panel K b X.base.unop) (m : Metering K)
variable {U X F m}

namespace Tallies

variable [NeZero n] [Points.HeightAPI k]
variable {t : K.T n} {p : P} {δ : (U.dec X).DSym}

section

variable {n' : ℕ} {K' : Kit k} {b' : Bunch K'.G.Z n'}
variable {D' : Display k} {P' : Type} [AddCommGroup P'] [Module ℝ P'] [Lattice P']
variable [NeZero n'] [IsOrderedAddMonoid P'] [IsOrderedModule ℝ P']
variable {U' : Setup D' P'} [U'.Good] {X' : D'.Test} {F' : Panel K' b' X'.base.unop}
  {m' : Metering K'}
variable {u : Route K K' n n'} {φ : P →ₗ[ℝ] P'}

theorem map {g} (h : Tallies U X F m t p δ) (v : m.Valid) (v' : m'.Valid)
    (c : F.Carries F' m m' u g) (a : ∀ s, ∃ s', TestMap U.ord X U'.ord X' g φ s s')
    (hφ : Monotone φ) (f : (U.dec X).Hom (U'.dec X') g) :
    Tallies U' X' F' m' (u.pullT t) (φ p) (f.dmap δ) := by
  obtain ⟨_,hr,hm,rfl⟩ := c
  obtain ⟨_,z,hz,w,o,rfl⟩ := h
  exact ⟨setupReach _ _,f.dSeq z,hz.map _ v v' hr hm a hφ f,w.map f hr,o.map f,
    (f.dmap_dsym o).symm⟩

theorem transport [U.Good] {H : DisplayMap D' D}
    (h : Tallies U X F m t p δ) (v : m.Valid) (v' : m'.Valid)
    (a : U.Compare U' H φ) (f : H.obj X' ⟶ X)
    (c : F.Carries F' m m' u (baseMap f).unop) :
    Tallies U' X' F' m' (u.pullT t) (φ p)
      ((a.mapping X').dmap ((U.family.hom f).dmap δ)) := by
  rw [← Deco.Hom.dmap_comp]
  refine h.map v v' c (fun s => ?_) a.ord.mono ((U.family.hom f).comp (a.mapping X'))
  obtain ⟨_,ha⟩ := a.ord.transports s
  exact ⟨_,TestMap.transport ha f⟩

end

variable [U.Good] [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]
variable {X' : D.Test} {b' : Bunch K.G.Z n} {F' : Panel K b' X'.base.unop}

theorem pull (h : Tallies U X F m t p δ) (v : m.Valid) (f : X' ⟶ X)
    (c : F.Carries F' m m (K.route (𝟙 _)) (baseMap f).unop) :
    Tallies U X' F' m t p ((U.family.hom f).dmap δ) := by
  rw [← K.id_pullT t]
  exact h.map v v c (fun s => ⟨_,TestMap.pull _ f s⟩) monotone_id (U.family.hom f)

end Tallies
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
