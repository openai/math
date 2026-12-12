module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Basic
public import OAI.NumberTheory.Transcendence.Groups.RSys.Restrict
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs

/-! # Base extension functor -/

public noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open MumfordTate

variable {K L : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : Sys K n} {Y : Sys K m}

lemma IsHom.base {f : Matrix m n ℂ} (h : X.IsHom Y f) (hKL : K ≤ L) :
    (X.base hKL).IsHom (Y.base hKL) f :=
  h.restrict hKL _

lemma IsSub.base {S : Submodule ℂ (n → ℂ)} (h : X.IsSub S) (hKL : K ≤ L) :
    (X.base hKL).IsSub S :=
  h.restrict hKL _

lemma Subquotient.base (h : X.Subquotient Y) (hKL : K ≤ L) :
    (X.base hKL).Subquotient (Y.base hKL) :=
  h.restrict hKL _

lemma GeneratedBy.base (h : X.GeneratedBy Y) (hKL : K ≤ L) :
    (X.base hKL).GeneratedBy (Y.base hKL) :=
  h.restrict hKL _

lemma HasMHS.base {M : MHS n} (h : X.HasMHS RI.hod M) (hKL : K ≤ L) :
    (X.base hKL).HasMHS RI.hod M where
  act := h.act
  defined p := (h.defined p).weaken hKL

lemma IsMHS.base (h : X.IsMHS RI.hod) (hKL : K ≤ L) :
    (X.base hKL).IsMHS RI.hod := by
  obtain ⟨M, h⟩ := h
  exact (h.base hKL).isMHS

lemma Pred.Generate.base
    {p : Pred K (RI K)} {q : Pred L (RI L)} (h : p.Generate X) (hKL : K ≤ L)
    (hp : ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃A : Sys K n⦄,
      p A → q.Generate (A.base hKL)) :
    q.Generate (X.base hKL) :=
  h.restrict hKL _ hp

variable (X Y) (hKL : K ≤ L)

lemma group_base_le : (X.base hKL).group ≤ X.group :=
  X.group_restrict_le hKL _

lemma torsor_base_subset : (X.base hKL).torsor ⊆ X.torsor :=
  X.torsor_restrict_subset hKL _

@[simp]
lemma base_dR :
    (X.base hKL).dR (Y.base hKL) = X.dR Y := rfl

@[simp]
lemma base_dRSub :
    (X.base hKL).dRSub = X.dRSub := rfl

@[simp]
lemma base_jump :
    (X.base hKL).jump = X.jump := rfl

@[simp]
lemma base_W :
    (X.base hKL).W RI.hod = X.W RI.hod := rfl

@[simp]
lemma base_F :
    (X.base hKL).F RI.hod = X.F RI.hod := rfl

@[simp]
lemma base_FdR :
    (X.base hKL).FdR RI.hod = X.FdR RI.hod := rfl

@[simp]
lemma base_hodgePiece :
    (X.base hKL).hodgePiece RI.hod = X.hodgePiece RI.hod := rfl

@[simp]
lemma base_mt :
    (X.base hKL).mt RI.hod = X.mt RI.hod := rfl

end OAI.NumberTheory.Transcendence.Groups.RSys
