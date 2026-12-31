module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.Test
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.Pack

/-!
# Test action by a compatible packet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open _root_.CategoryTheory DG Cube

namespace Program
variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {U : UFrame I}
variable {P : Program M U D ι} {n : ℕ}
variable {x : P.Packet}

theorem Runs.cube_wl {X : Board M D n} (a : P.Runs X)
    (d : ∀ v, Compatible x (a.cube.obj v)) :
    (a.wl x.ok d).cube = acted a.cube d := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro v w f
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (whisk_arrow (d v) (d w) (a.go (le f))).symm

/-- Compatibility with every packet gives a tester endomorphism. -/
@[instance_reducible]
def action (d : ∀ p, Compatible x p) : P.test.Morphism P.test where
  f := acted (𝟭 P.Packet) d
  add := inferInstanceAs (acted (𝟭 P.Packet) d).Additive
  preserves := by
    rintro _ ⟨n,X,a,tile,rfl⟩
    rw [map_tot]
    let d' := fun v => d (a.cube.obj v)
    refine ⟨n,X.wl x.val,a.wl x.ok d',tile.wl a x.ok,?_⟩
    rw [a.cube_wl d']
    rfl

end Program

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
