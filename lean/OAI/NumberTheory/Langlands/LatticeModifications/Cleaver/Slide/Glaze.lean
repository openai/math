module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide.Flash
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide.Splice
import OAI.NumberTheory.Langlands.Cuts.TExact
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fat

/-! # Gilt after a packed price -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide
open _root_.CategoryTheory Cache DG

variable {Z : Type} [GeneralizedBooleanAlgebra Z] {Ω : Z} {H : Heart}
variable [LengthComplete H.C] {r : Row Z H.C}
variable {A : Mint H}

theorem gilt_post (m : A.Good 1) (a : r.Assembled Ω)
    {R : Metal} (good : R.Good)
    {f : A.metal.C ⟶ R.C} (s : f.Shows A.metal.price R.price 1) :
    Gilt Ω R ((r.map A.up).map f.h) := by
  have t : A.metal.price.toCuts.TExact (-1/2) R.price.toCuts (-1/2) f.h :=
    ⟨f.exact, fun _ h => ⟨s.high h.1, s.low h.2⟩⟩
  have n : (Mint.mk R (A.lift.seq t.heart)).Good 1 :=
    ⟨good, m.exact.seq t.heart_exact, zero_lt_one, fun X => by
      exact (s.mass _).trans ((one_mul _).trans (m.mass X))⟩
  intro q e
  have d : Rich Ω R q := ⟨_,_,_,_,n,inferInstance,a,⟨e.symm⟩⟩
  exact ⟨d,d.pure⟩

theorem gilt [BUP.Law] (m : A.Good 1) (a : r.Assembled Ω) :
    Gilt Ω _ ((r.map A.up).map (surge A.metal).h) :=
  gilt_post m a (Metal.pack_good fun _ => m.metal) m.metal.shows_pack

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide
