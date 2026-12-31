module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Sections
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireSys
public import OAI.NumberTheory.Langlands.AF.Generates
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Based

/-! # Vertical arithmetic with generic interpretation in a product -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {I J : Type} [Finite I] [Finite J] {x : I} {y : J}

/-- Interpreted arithmetic, vertical coordinate y. -/
structure Screen (T : Tower B) (y : J) where
  R : Arith
  F : TFun B.R.N R.B
  emb : (R.wireOver F).Emb (T.prod J)

namespace Screen

variable (U : T.Screen y) {X : B.R.N}

abbrev bundle (X : B.R.N) : U.R.Bundle := U.F.bundle X

/-- Reading generic cuts on wires as products. -/
def see (u : (U.bundle X).Cut) : (T.prod J).pred X := U.emb u

/-- Wire degree identification. -/
def Degree : Prop :=
  ∀ ⦃X : B.R.N⦄ (u : (U.bundle X).Cut), (U.bundle X).d u = T.d y (U.see u)

/-- Generic description at a common level. -/
def Shows (L : T.Level) : Prop :=
  ∀ ⦃X : B.R.N⦄ (v : (T.prod J).pred X),
    (∃ u, U.see u = v) ↔ (T.stages (fun _ => L)).mem v

def Full : Prop :=
  ∀ ⦃X : B.R.N⦄, Function.Surjective (U.see (X := X))

/-- A full-level untwisted category in the sense of Theorem 31.1.2. -/
structure Plain : Prop where
  degree : U.Degree
  full : U.Full
  generates : U.F.FormGenerates false

/-- Agrees on generic cuts with a given embedding. -/
def Across (V : T.Screen x) (f : (T.prod J).Emb (T.prod I)) (m : BasedTMap U.F V.F) : Prop :=
  ∀ ⦃X : B.R.N⦄ (u : (U.bundle X).Cut), V.see (m.cut u) = f (U.see u)

theorem see_injective : Function.Injective (U.see (X := X)) := U.emb.injective

theorem shows_full : U.Shows .full ↔ U.Full := by
  simp only [Shows, mem_stages, stage_full]
  exact ⟨fun h _ v => (h v).mpr (fun _ => trivial), fun h _ v => ⟨fun _ _ => trivial,
    fun _ => h v⟩⟩

end Screen
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
