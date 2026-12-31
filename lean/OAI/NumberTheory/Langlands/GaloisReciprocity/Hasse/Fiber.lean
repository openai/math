module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Finite
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.SemiPair

/-!
# Twisted fiber laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
open _root_.CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory AG Space


open Special

variable {k : Type} [Field k]
  (Ω : Type) [Field Ω] [Algebra k Ω]


namespace Datum
variable (P : Datum k ℂ) {Ω}

abbrev fiber (Ω : Type) [Field Ω] [Algebra k Ω] : Var Ω :=
  P.total.change (algebraMap k Ω)

local notation "X" => fiber P Ω

def shear (g : P.G) (σ : Ω ≃ₐ[k] Ω) :
    (X).obj.left ⟶ (X).obj.left :=
  Var.fiberMap Ω (P.right g) ≫ P.total.galMap σ

lemma shear_over (g : P.G) (σ : Ω ≃ₐ[k] Ω) :
    P.shear g σ ≫ (X).obj.hom = (X).obj.hom ≫ sp σ := rfl

lemma shear_comp (g h : P.G) (σ τ : Ω ≃ₐ[k] Ω) :
    P.shear g σ ≫ P.shear h τ = P.shear (g*h) (σ*τ) := by
  unfold shear
  rw [P.right_mul]
  rfl

lemma shear_one : P.shear 1 (1 : Ω ≃ₐ[k] Ω) = 𝟙 _ := by
  unfold shear
  rw [P.right_one]
  rfl

variable [Finite k] [Algebra.IsAlgebraic k Ω] (n : ℕ)
local notation "σ" => phiPow k Ω n

def shearFix (g : P.G) :
    P.Twisted Ω n g ≃ (X).Semifixed σ (P.shear g σ) := by
  let u : (X).obj.left ⟶ P.total.obj.left := pb.fst ..
  have sq : IsPullback u (X).obj.hom _ _ := pb.isPullback ..
  let lift (x : Point Ω P.total) : spec Ω ⟶ (X).obj.left :=
    pb.lift x.left (𝟙 _) (Over.w x)
  let drop (y : (X).Semifixed σ (P.shear g σ)) : Point Ω P.total :=
    Over.homMk (y.val ≫ u) (by erw [Category.assoc,sq.w,← Category.assoc,y.2.1]; rfl)

  have a (x : P.Twisted Ω n g) :
      lift x.val ≫ P.shear g σ = sp σ ≫ lift x.val := by
    have h := x.2
    rw [Special.iterate] at h
    exact sq.hom_ext (congrArg (fun f => f.left) h.symm) rfl
  have b (y : (X).Semifixed σ (P.shear g σ)) :
      frob^[n] (drop y) = drop y ≫ P.right g := by
    rw [Special.iterate]
    exact Over.OverMorphism.ext (congrArg (· ≫ u) y.2.2.symm)
  exact {
    toFun := fun x => ⟨lift x.val,rfl,a x⟩
    invFun := fun y => ⟨drop y,b y⟩
    left_inv := fun _ => rfl
    right_inv := fun y => Subtype.ext (sq.hom_ext rfl y.2.1.symm)
  }


variable [Cohomology] [FiniteDimensionality] [Var.SemilinearLefschetz]
  (ℓ : ℕ) [Fact ℓ.Prime] [IsAlgClosed Ω] [NeZero (ℓ : Ω)]

lemma fiberFormula (h : SemiPair) (d : ℕ) (hd : PureDim P.total.obj.left d)
    (hn : 0 < n) : FiberFormula ℓ Ω P d n := by
  have hx := Dim.base (algebraMap k Ω) _ ((Dim.rel P.total).mpr hd)
  let p := ringChar k
  let := Fintype.ofFinite k
  obtain ⟨b,hp,hb⟩ := FiniteField.card k p
  have : Fact p.Prime := ⟨hp⟩
  have := CharP.of_ringHom_of_ne_zero (algebraMap k Ω) p hp.ne_zero
  have eq : p^(b.val*n) = Nat.card k^n := by rw [pow_mul,Nat.card_eq_fintype_card,hb]
  have hpw (x : Ω) : (σ x) ^ (p^(b.val*n)) = x := by
    rw [eq, ← finiteFrob_pow_apply]
    unfold phiPow
    rw [inv_pow, ← AlgEquiv.mul_apply, mul_inv_cancel]
    rfl
  have pos : 0 < b.val * n := Nat.mul_pos b.property hn
  have r (g) := Var.SemilinearLefschetz.formula ℓ p _ pos σ hpw X _ (P.shear_over g σ)
  have e (g) := h ℓ p _ pos σ hpw X d hx (P.shear g σ) (P.shear g⁻¹ σ⁻¹)
    (P.shear_over g σ)
    (by rw [shear_comp,mul_inv_cancel,mul_inv_cancel,shear_one])
    (by rw [shear_comp,inv_mul_cancel,inv_mul_cancel,shear_one])
  let j := algebraMap ℚ_[ℓ] (QpBar ℓ)

  have tw (g : P.G) (τ : Ω ≃ₐ[k] Ω) (m) :
      twistedTrace ℓ Ω m τ P.total (P.right g) =
        j (LinearMap.trace _ _ (Cohomology.act ℓ m (P.shear g τ))) :=
    P.total.twistTrace_eq ℓ m Ω (P.right g) τ
  constructor
  · intro g
    have := (r g).finite
    exact Finite.of_equiv _ (P.shearFix n g).symm
  · intro g
    simp only [tw]
    rw [Nat.card_congr (P.shearFix n g)]
    have t := congrArg j ((r g).trace _ (e g).1)
    simp only [map_sum,map_mul,map_pow,map_neg,map_one,map_natCast] at t
    exact t
  · intro i l eqn g
    rw [tw,tw,(e g).2 i l eqn, eq,map_mul,map_pow,map_natCast,Nat.cast_pow]

end Datum

theorem fiberLaws [Cohomology] [FiniteDimensionality] [Var.SemilinearLefschetz]
    (h : SemiPair) : FiberLaws := by
  intro k _ _ ℓ _ Ω _ _ _ _ _ P d hd n hn
  exact P.fiberFormula n ℓ h d hd hn

end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
