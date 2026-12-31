module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Inlay
public import OAI.NumberTheory.Langlands.LatticeModifications.Silver
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Glove
import OAI.NumberTheory.Langlands.LatticeModifications.RepIntegral

/-! Silver shutter data lead to splitter exposure magazines. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Silver

open ArithmeticGeometry.Langlands

open Matrix
local notation "mg" => GeneralLinearGroup.map

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {A : Type} [CommRing A] (b : S.Silver A) (e : A →+* S.E)

def viol : S.Viol S.Main where
  Λ := b.Λ
  lo := b.lo
  hi := b.hi
  power := b.power
  basis u := S.B⁻¹ * mg e (S.splitW (b.basis u))

variable {b}

theorem Step.viol (h : b.Step) : (b.viol e).Step :=
  ⟨h.1.map (fun x => S.B⁻¹ * mg e (S.splitW x)), h.2⟩

variable {e} {p : Nat.Primes} {l : S.Scope p} {f : A →+* AinfC p}

private theorem glass {κ} (hκ : l.Compatible κ) :
    mg (Viol.coeffMap κ) S.B = l.Bf := by
  have h : ∃ κ, l.Compatible κ := ⟨_,hκ⟩
  have : h.choose = κ := by
    ext x
    apply (CpUnram.theta p).injective
    exact (h.choose_spec x).trans (hκ x).symm
  rw [Scope.Bf, dite_eq_left h, this]
  rfl

theorem Reads.viol {x}
    (h : b.Reads l ((algebraMap _ _).comp f) x) (i : S.Inlay l e f) :
    (b.viol e).Reads l x := by
  refine ⟨h.span, h.integral, ?_, ?_⟩
  · intro u _
    simp only [Silver.viol, map_mul, map_inv]
    apply ((i.velvet.same _).mul_left _).trans
    rw [mul_one]
    have d := (S.same_Bv l.v l.discF).symm.mul_left (S.Bv l.v)⁻¹
    rw [mul_one, inv_mul_cancel] at d
    exact d
  · obtain ⟨κ,hκ,eq⟩ := i.square
    have : (b.viol e).frame κ = b.frame l ((algebraMap _ _).comp f) := by
      have cast (g : GL S.Main A) :
          mg (Viol.coeffMap κ) (mg e g) = mg ((algebraMap _ _).comp f) g := by
        ext
        exact (eq _).symm
      funext u
      simp only [frame, Viol.frame, Silver.viol, map_mul, map_inv, glass hκ, cast]
    refine ⟨κ,hκ,?_⟩
    unfold Viol.traj
    rw [this]
    exact h.full

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Silver
