module

public import OAI.NumberTheory.Langlands.PPLength
public import OAI.NumberTheory.Langlands.PPHom
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Rank quotients

A monotone length on a PP gives rise to a strict rank by identifying predicates at distance
zero. This is characterized by `RankQuot`, which is useful for statements about arbitrary such
quotients without committing to any particular construction. `RankQuotients` is a Prop interface
for existence, i.e. to isolate dependence on the deeper theorem (existence of models).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

universe u

variable {C : Ac.{u}} {S : RawPP C} {G : Type} [AddCommGroup G] [PartialOrder G]

/-- Exhibit a ranking as the quotient by a monotone length. -/
structure RankQuot (L : S.Length G) (T : RankPP C G) extends S.Hom T where
  surj {X} : Function.Surjective (@app X)
  len_app {X} (p : S.pred X) : T.len (app p) = L p

namespace RankQuot

variable {L : S.Length G} {T : RankPP C G} {X : C}

instance : CoeFun (RankQuot L T) (fun _ => {X : C} → S.pred X → T.pred X) :=
  ⟨fun h => @h.app⟩

variable (f : RankQuot L T)

attribute [simp] len_app

@[simp] theorem gap_app (p q : S.pred X) : T.len.gap (f p) (f q) = L.gap p q := by
  rw [RawPP.Length.gap, ← RawPP.Hom.app_inf, len_app, len_app]; rfl

@[simp] theorem dist_app (p q : S.pred X) : T.len.dist (f p) (f q) = L.dist p q := by
  rw [RawPP.Length.dist, ← RawPP.Hom.app_sup, ← RawPP.Hom.app_inf, len_app, len_app]; rfl

variable [IsOrderedAddMonoid G]

theorem eq_iff {p q : S.pred X} : f p = f q ↔ L.dist p q = 0 := by
  rw [← T.strict.dist_eq_zero, dist_app]

theorem le_iff {p q : S.pred X} : f p ≤ f q ↔ L.gap p q = 0 := by
  rw [← T.strict.gap_eq_zero, gap_app]

end RankQuot

/-- Existence of rank quotients (theorem). -/
class RankQuotients : Prop where
  exists_quot {C : Ac.{u}} {S : PP C} {G : Type} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] {L : S.Length G} (h : L.Mono) :
    ∃ T, Nonempty (RankQuot L T)

/-- Existence of a rank quotient for a monotone length. -/
theorem RawPP.Length.Mono.exists_quot [RankQuotients.{u}] {S : PP C}
    [IsOrderedAddMonoid G] {L : S.Length G} (h : L.Mono) : ∃ T, Nonempty (RankQuot L T) :=
  RankQuotients.exists_quot h

end OAI.NumberTheory.Langlands
