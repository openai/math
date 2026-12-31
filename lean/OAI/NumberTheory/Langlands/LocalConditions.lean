module

public import OAI.NumberTheory.Langlands.FRep.Trivialized
public import OAI.ArithmeticGeometry.Langlands.Be
public import OAI.NumberTheory.Langlands.FRep.SelmerMap

/-!
# Local conditions (generic group)

These specialize to `localCondition` for the absolute Galois group of a
nonarchimedean local field of characteristic zero.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

/-- Labels for the Bloch–Kato local conditions. Also strict = zero, relaxed = everything. -/
inductive BK | strict | e | f | g | relaxed
  deriving DecidableEq, Inhabited

def BK.dual : BK → BK
  | .e => .g
  | .f => .f
  | .g => .e
  | .strict => .relaxed
  | .relaxed => .strict

@[simp] lemma BK.dual_e : e.dual = g := rfl
@[simp] lemma BK.dual_f : f.dual = f := rfl
@[simp] lemma BK.dual_g : g.dual = e := rfl
@[simp] lemma BK.dual_strict : strict.dual = relaxed := rfl
@[simp] lemma BK.dual_relaxed : relaxed.dual = strict := rfl
@[simp] lemma BK.dual_dual (b : BK) : b.dual.dual = b := by cases b <;> rfl

namespace FRep

open ArithmeticGeometry.Langlands

variable {E G : Type} [Field E] [Group G]
    [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalRing E]
    (X : FRep E G)

def unramH1 (I : Subgroup G) : Submodule E X.H1 :=
  LinearMap.ker (X.resH1 I.subtype continuous_subtype_val)

def awayCondition (I : Subgroup G) : BK → Submodule E X.H1
  | .e => ⊥
  | .f => X.unramH1 I
  | .g => ⊤
  | .strict => ⊥
  | .relaxed => ⊤

lemma awayCondition_strict (I) : X.awayCondition I .strict = ⊥ := rfl
lemma awayCondition_relaxed (I) : X.awayCondition I .relaxed = ⊤ := rfl
lemma awayCondition_e (I) : X.awayCondition I .e = ⊥ := rfl
lemma awayCondition_f (I) : X.awayCondition I .f = X.unramH1 I := rfl
lemma awayCondition_g (I) : X.awayCondition I .g = ⊤ := rfl

lemma mkH1_mem_unramH1 (I : Subgroup G) (c : X.Z1) :
    X.mkH1 c ∈ X.unramH1 I ↔ ∃ x, ∀ g ∈ I, c g = X.ρ g x - x := by
  erw [unramH1, LinearMap.mem_ker, resH1_mkH1, mkH1_eq_zero]
  exact exists_congr fun x => Subtype.forall

variable [PeriodRings] {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] E] (i : G →* Gp p)

def pCondition : BK → Submodule E X.H1
  | .e => X.trivialized (Be.rep i) 1
  | .f => X.trivialized (BCris.rep i) 1
  | .g => X.trivialized (BdR.rep i) 1
  | .strict => ⊥
  | .relaxed => ⊤

lemma pCondition_strict : X.pCondition i .strict = ⊥ := rfl
lemma pCondition_relaxed : X.pCondition i .relaxed = ⊤ := rfl

lemma pCondition_e :
    X.pCondition i .e = X.trivialized (Be.rep i) 1 := rfl

lemma pCondition_f :
    X.pCondition i .f = X.trivialized (BCris.rep i) 1 := rfl

lemma pCondition_g :
    X.pCondition i .g = X.trivialized (BdR.rep i) 1 := rfl

lemma mkH1_mem_pCondition_e (c : X.Z1) :
    X.mkH1 c ∈ X.pCondition i .e ↔
      ∃ x, ∀ g, PT.tmul ℚ_[p] E (c g) 1 = X.diag (Be.rep i) g x - x :=
  mkH1_mem_trivialized _ _ (fun g => smul_one (i g)) _

lemma mkH1_mem_pCondition_f (c : X.Z1) :
    X.mkH1 c ∈ X.pCondition i .f ↔
      ∃ x, ∀ g, PT.tmul ℚ_[p] E (c g) 1 = X.diag (BCris.rep i) g x - x :=
  mkH1_mem_trivialized _ _ (fun g => smul_one (i g)) _

lemma mkH1_mem_pCondition_g (c : X.Z1) :
    X.mkH1 c ∈ X.pCondition i .g ↔
      ∃ x, ∀ g, PT.tmul ℚ_[p] E (c g) 1 = X.diag (BdR.rep i) g x - x :=
  mkH1_mem_trivialized _ _ (fun g => smul_one (i g)) _

end FRep
end OAI.NumberTheory.Langlands
