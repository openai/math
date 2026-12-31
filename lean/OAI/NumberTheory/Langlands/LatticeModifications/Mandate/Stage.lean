module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quake
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Setting
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

/-!
# Fixed unary shape stage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open FieldSetup Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}

@[ext] structure Stage (l : S.Scope p) where
  q : S.QuakeShape
  ordinary : q.Ordinary
  balance : Neutral l.perm (q.profile false).word

-- specializations compatible by reduction with Airspace

variable (s : Stage l)

abbrev Stage.arr := s.q.arr false

abbrev Stage.shape : Shape (l.roster Unit) where
  profile _ := s.arr.profile
  neutral _ := s.balance

def Stage.panel : s.shape.Panel ≃ S.clock.Panel where
  toFun j := s.arr.panelEquiv j.2
  invFun i := ⟨(), s.arr.panelEquiv.symm i⟩
  left_inv := by
    rintro ⟨⟨⟩,j⟩
    exact congrArg (Sigma.mk ()) (s.arr.panelEquiv.left_inv j)
  right_inv := s.arr.panelEquiv.right_inv

def Stage.arrange : (S.clock.Panel → ℝ) →ₗ[ℝ] (s.shape.Panel → ℝ) :=
  LinearMap.pi fun j => LinearMap.proj (s.panel j)

end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
