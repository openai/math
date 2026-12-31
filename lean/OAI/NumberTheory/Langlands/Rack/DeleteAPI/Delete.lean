module

public import OAI.NumberTheory.Langlands.Rack.Defs
public import OAI.NumberTheory.Langlands.LMS.SolarDefs

/-!
# Removing a spectator from joint tests

Compare Paper 1, realization (elimination), and Paper 7,
period-analytics (dilution). For a maximal system of joint tests,
a family belongs as soon as its tensor with another bounded,
centered family does. No assumption about tests on that family
or equality of energies is needed.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Rack

universe u v

class DeleteAPI : Prop where
  left {C : Ac.{u}} [Tensor C] [Rows C] {Ω : Type v} {J : JensenTest Ω}
      {S : LMS C} {g : Gens S Ω} (hg : Maximal (Joint J S) g)
      {A B} {x : Ω → S A} {y : Ω → S B}
      (hxy : (fun s ↦ S.mul (x s) (y s)) ∈ g (A * B))
      (by' : HasBound y) (hy : ∀ s, S.Centered (y s)) :
    x ∈ g A

end OAI.NumberTheory.Langlands.Rack
