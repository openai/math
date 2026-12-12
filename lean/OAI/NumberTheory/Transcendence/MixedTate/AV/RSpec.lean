module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Realizes

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix Groups

variable {n n' : Type} [DecidableEq n] [Fintype n] [DecidableEq n'] [Fintype n']

namespace OneMotive

variable (M : OneMotive qbar)

variable {M} in
def Frame.change (f : M.Frame n) (f' : M.Frame n') : Matrix n' n ℂ :=
  (LinearMap.toMatrix' (f.B.symm.trans f'.B).toLinearMap).map Rat.cast

structure RealizationGood : Prop where
  exists_frame (n : Type) [Fintype n] (hn : Fintype.card n = Module.finrank ℚ M.Betti) :
    Nonempty (M.Frame n)
  complete {n : Type} [Fintype n] (B : M.Betti ≃ₗ[ℚ] (n → ℚ))
    {E : M.VecExt} (he : E.Universal) :
    Nonempty (Module.Basis n qbar E.total.ratLie)
  model {n : Type} [DecidableEq n] [Fintype n] (f : M.Frame n) : ∃! X, f.Model X
  mhs {n : Type} [DecidableEq n] [Fintype n]
    {f : M.Frame n} {X : HSys n} (h : f.Model X) :
    X.IsMHS id ∧ X.W id = f.W ∧ X.F id = f.F
  iso {n n' : Type} [DecidableEq n] [Fintype n] [DecidableEq n'] [Fintype n']
    {f : M.Frame n} {X : HSys n} (h : f.Model X)
    {f' : M.Frame n'} {X' : HSys n'} (h' : f'.Model X') :
    X.IsHom X' (f.change f')

end OneMotive

namespace AGp

open AlgebraicGeometry

variable (A : AGp (Sp qbar))

variable {A} in
def Frame.change (f : A.Frame n) (f' : A.Frame n') : Matrix n' n ℂ :=
  (LinearMap.toMatrix' (f.mark.rat.trans f'.mark.rat.symm).toLinearMap).map Rat.cast

structure RealizationGood : Prop where
  exists_frame (n : Type) [Fintype n] (hn : Fintype.card n = 2 * A.dim) :
    Nonempty (A.Frame n)
  complete {n : Type} [Fintype n] (m : A.Mark qbarPt n)
    {E : A.VecExt} (he : E.Universal) :
    Nonempty (Module.Basis n qbar E.total.ratLie)
  model {n : Type} [DecidableEq n] [Fintype n] (f : A.Frame n) : ∃! X, f.Model X
  mhs {n : Type} [DecidableEq n] [Fintype n]
    {f : A.Frame n} {X : HSys n} (h : f.Model X) :
    X.IsMHS id ∧ X.W id = f.W ∧ X.F id = f.F
  iso {n n' : Type} [DecidableEq n] [Fintype n] [DecidableEq n'] [Fintype n']
    {f : A.Frame n} {X : HSys n} (h : f.Model X)
    {f' : A.Frame n'} {X' : HSys n'} (h' : f'.Model X') :
    X.IsHom X' (f.change f')
  one {n : Type} [DecidableEq n] [Fintype n] {X : HSys n} :
    A.Realizes X → MixedTate.IsOneMotivic X
  rotation {n : Type} [DecidableEq n] [Fintype n] {f : A.Frame n} {X : HSys n}
    (h : f.Model X) (t : HT) :
    (X.T t).val =
      (((t.1 : ℂ)⁻¹ + (t.2 : ℂ)⁻¹) / 2) • 1 +
      (((t.1 : ℂ)⁻¹ - (t.2 : ℂ)⁻¹) / (2 * Complex.I)) • f.mark.J.map Complex.ofReal

end AGp

open AlgebraicGeometry

class RealizationTheory : Prop where
  oneMotive (M : OneMotive qbar) : M.RealizationGood
  abelian {A : AGp (Sp qbar)} : A.AbVar → A.RealizationGood

end OAI.NumberTheory.Transcendence
