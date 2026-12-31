module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Alto

/-! # The sweep chart -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open Wall _root_.CategoryTheory

namespace Nozzle

variable {G : Ground} {ι : Type} [Finite ι] {A : G.Alg} {f : ι → A} (n : Nozzle f)

lemma lean : Algebra.FiniteType G.k n.box := by
  rw [←RingHom.finiteType_algebraMap,←n.g.comp_algebraMap]
  exact n.finite.finiteType.comp (RingHom.finiteType_algebraMap.mpr inferInstance)

include n in
lemma generate :
    ∃ s : Finset A, ∀ a : A, ∃ k : ℕ, a ^ (G.p ^ k) ∈ Algebra.adjoin G.k (s : Set A) := by
  classical
  obtain ⟨⟨s,h⟩⟩ := n.lean
  let v := n.unit.unit⁻¹.val
  let t := insert v (s.image n.map)
  let S := Algebra.adjoin G.k (t : Set A)
  have e : (⊤ : Subalgebra G.k n.box) ≤ S.comap n.map := by
    rw [←h,Algebra.adjoin_le_iff]
    exact fun _ hx => Algebra.subset_adjoin
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
  have hv : v ∈ S := Algebra.subset_adjoin (Finset.mem_insert_self ..)
  refine ⟨t,fun a => ?_⟩
  obtain ⟨k,j,c,p⟩ := n.powers a
  refine ⟨k,?_⟩
  rw [←mul_one (a ^ _),←one_pow j (M := A),← n.unit.mul_val_inv, mul_pow,←mul_assoc,p]
  exact S.mul_mem (e (Algebra.mem_top : c ∈ _)) (S.pow_mem hv _)

end Nozzle

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type} {Y : Deck O σ}
    {s : Y.special.gd.Pixel} {d : ℕ} {H : Hasse s d} {B : Set (Face H)} {i : Fin d}

def Alto.chart (c : Alto B i) : Y.Chart c.b where
  algebra := c.a.A
  gens := c.a.spray.generate.choose
  span := c.a.spray.generate.choose_spec
  render := c.a.x
  bg := c.g
  lift := c.renders

abbrev Alto.gens (c : Alto B i) : Finset c.a.A := c.chart.gens

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
