module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.ChartBasic
import OAI.NumberTheory.Langlands.Tracks

/-!
# Column comparison as a morphism of books
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Guilloche
open scoped Ac
open Supply Dust

variable {K N : Ac.{0}} [Tensor K] [Tensor N]
  {α : Type} [DecidableEq α]

/-- Hom on books comparing across a TFun. -/
structure MatchesBook (F : TFun K N) (D : Finset α)
    (b : Book K α) (b' : Book N α) (p : ∀ A, Mor (F (b.v A)) (b'.v A)) : Prop where
  unit : F.Matches F.unit.inv (p ∅) b.unit b'.unit
  mul {A B C} : CatWords A B C → C ⊆ D →
    F.Matches (F.pairWire (p A) (p B)) (p C) (b.mul A B C) (b'.mul A B C)

namespace MatchesBook

variable {F : TFun K N} {D : Finset α}
  {b c : Book K α} {b' c' : Book N α}
  {p : ∀ A, Mor (F (b.v A)) (b'.v A)} {q : ∀ A, Mor (F (c.v A)) (c'.v A)}

lemma pull {β : Type} [DecidableEq β] {E : Finset β} {u : Finset β → Finset α}
    (hp : MatchesBook F D b b' p) (hu : Book.Takes E D u) (he : u ∅ = ∅) :
    MatchesBook F E (b.pull u he) (b'.pull u he) (fun A => p (u A)) := by
  refine ⟨?_, fun h h' => hp.mul (hu.cat h h') (hu.sub h')⟩
  suffices ∀ A (h : A = ∅), F.Matches F.unit.inv (p A)
      (castArrow rfl (congrArg b.v h.symm) b.unit)
      (castArrow rfl (congrArg b'.v h.symm) b'.unit) from this _ he
  rintro _ rfl
  exact hp.unit

lemma tensor (hp : MatchesBook F D b b' p) (hq : MatchesBook F D c c' q) :
    MatchesBook F D (b.tensor c) (b'.tensor c') (fun A => F.pairWire (p A) (q A)) where
  unit := (TFun.Matches.lunit ..).inv.seq (hp.unit.tensor hq.unit)
  mul h h' := (TFun.Matches.interchange ..).seq ((hp.mul h h').tensor (hq.mul h h'))

lemma copies {β : Type} [DecidableEq β]
    (hp : MatchesBook F D b b' p) (g : Finset α → Finset β) :
    MatchesBook F D (b.copies g) (b'.copies g)
      (fun A => F.sumWire fun _ : Bits (g A) => p A) where
  unit := .sumLift fun _ => hp.unit
  mul h h' := .sumLift fun _ =>
    ((TFun.Matches.proj ..).tensor (.proj ..)).seq (hp.mul h h')

lemma map (F : TFun K N) (D : Finset α) (b : Book K α) :
    MatchesBook F D b (b.map F) (fun _ => aid _) where
  unit := by simp [TFun.Matches, Book.map]
  mul _ _ := by simp [TFun.Matches, TFun.pairWire, Book.map]

end MatchesBook

/-- Economics on a tray, in terms of the bare mill. -/
abbrev columns (T : Tray) (m : Mill K Badge) := T.colBook m.b m.r.book

variable {T : Tray} {F : TFun K N} {m : Mill K Badge} {g : Chart m F}

/-- Column projection of an ordinary quotient chart is a homomorphism on books. -/
lemma down (n : T.Names) (h : g.Quotient T.badges) :
    MatchesBook F T.kit.tokens (columns T m) (columns T g.mill)
      (fun A => (g.col (T.cell A)).down) := by
  have base : MatchesBook F T.badges m.b g.book g.π := by
    refine ⟨?_, fun h₁ h₂ => h.mul_link h₁ h₂⟩
    change _ = _ ≫ₐ (F.unit.hom ≫ₐ F.map m.b.unit) ≫ₐ g.π ∅
    simp; rfl
  exact ((base.pull n.takes_base T.base_empty).tensor
    ((MatchesBook.map F _ m.r.book).pull n.takes_dust T.dust_empty)).copies T.dust

end OAI.NumberTheory.Langlands.LatticeModifications.Guilloche
