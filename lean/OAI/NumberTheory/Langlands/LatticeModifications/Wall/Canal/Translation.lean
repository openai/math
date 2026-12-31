module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Tow

/-!
# # Running a current from full-frame transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S S' : Shape R} {T : Trait S} {T' : Trait S'}
  {O : Layer S} {O' : Layer S'} {M : Model O T} {N : Model O' T'}
  {U : Space R.k} {src : U ⟶ M.space}

lemma translate [ClearSky R]
    {w : Tow S S'} {P : Portico M N src}
    (e : w.Even)
    (lift : ∀ {A} (u : U A) (x : S.atlas ⊤ A), projects M (src.app u) x →
      ∃ y, w.rel (M.flexBase.app (src.app u)) x y ∧ projects N (P.tgt.app u) y) :
    Runs w.current P := by
  apply Tow.Carries.runs _ e
  constructor
  · intro K _ _ _ _ z x h
    obtain ⟨y,r,s⟩ := lift z.val.2 x (by
      rw [← z.2]
      exact (congrArg O.base.app z.val.1.2).trans h)
    rw [← z.2,M.foyer_zero] at r
    exact ⟨y,r,s⟩
  · intro b u x time h
    rw [← time]
    exact lift u x h
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
