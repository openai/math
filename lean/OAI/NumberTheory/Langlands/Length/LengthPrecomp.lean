module

public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Precompose length by exact functor -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Length

variable {C : Ac} [Abel C] {D : Ac} [Abel D] {F : AF C D}
variable {G : Type*} [AddCommMonoid G] [PartialOrder G]
variable (ℓ : Length D G) (h : F.Exact) {X Y : C}

/-- Pull back a length. -/
def precomp (h : F.Exact) : Length C G where
  toFun X := ℓ (F X)
  zero := by
    exact ℓ.isZero (F.map_isZero (IsZeroA.zero _))
  add k := ℓ.add (h k)
  nonneg X := ℓ.nonneg (F X)

@[simp] theorem precomp_apply (X : C) :
    ℓ.precomp h X = ℓ (F X) := rfl

@[simp] theorem precomp_sb (S : Sb X) :
    (ℓ.precomp h).sb S = ℓ.sb (F.sub S) :=
  ℓ.isIso (h.leftExact.objComp_isIso S)

@[simp] theorem precomp_rk (f : Mor X Y) :
    (ℓ.precomp h).rk f = ℓ.rk (F.map f) := by
  rw [rk, precomp_sb, h.sub_range]
  rfl

@[simp] theorem precomp_sbDist (ℓ : Length D ℝ) (S T : Sb X) :
    (ℓ.precomp h).sbDist S T = ℓ.sbDist (F.sub S) (F.sub T) := by
  simp only [sbDist, precomp_sb, h.sub_sup, h.sub_inf]

open scoped Ac

theorem precomp_rk_incl_proj (S T : Sb X) :
    (ℓ.precomp h).rk (S.incl ≫ₐ T.proj) =
      ℓ.rk ((F.sub S).incl ≫ₐ (F.sub T).proj) := by
  rw [precomp_rk, AF.map_seq, ← AF.objComp_incl, ← AF.proj_quotComp, Mor.seq_assoc,
    rk_epic_seq _ (F.objComp_epic S), ← Mor.seq_assoc,
    rk_seq_monic _ _ (h.leftExact.quotComp_monic T)]

end OAI.NumberTheory.Langlands.Length
