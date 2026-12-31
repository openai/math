module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Annual
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Select
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I J : Type} {M : Machine I} {p : Lamps M} {i : I} {n : ℕ}


@[instance_reducible]
private def lone {J : Type} {j : J} (h : ∀ j', j' = j) : Unit ≃ J where
  toFun _ := j
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := (h _).symm

private lemma stripe {a b : Batch M.N} {g : Tape M a b} (r : Row a i Unit) (t : Row b i Unit) :
    Stripe g r t := fun _ _ e => (e rfl).elim

open scoped Topology

private lemma sparse {s : Station I} {X : Battery M} {m} {C : ∀ i, (p i).C}
    (z : MassBound s m X) (c : Small s p m C) {T : I → ℝ}
    (h : ∀ᶠ i in s.U.f, T i = ∑ _j : Unit, (M.bench i).rank (X i) * (p i).ν (C i)) :
    Tendsto T s.U.f (𝓝 0) :=
  Tendsto.congr' (h.mono fun i e => by rw [e]; simp)
    (paid (s.unit_pos m) (fun _ => Bench.rank_nonneg ..) z c)

theorem single (A : ∀ {I : Type} {M : Machine I} (p : Lamps M), Annual p) : SingleLaw where
  singleEdge := by
    intro I M s m p a b g Y E X f P Q L B r t R T light z c u
    refine sparse z c ?_
    filter_upwards [u] with i hi
    obtain ⟨j,k,l,h,rj,tk,e⟩ := hi
    apply (A p).edge (light i) (stripe (lone l) (lone h))
    exact fun _ => ⟨Y,E,f,X i,L i,B i,e,rfl,by rw [← rj, ← tk]; rfl⟩

  singleCube := by
    intro I M s m p n a g Y E X f P Q L r R k light z c u
    refine sparse z c ?_
    filter_upwards [u] with i hi
    obtain ⟨j,h,rj,e⟩ := hi
    apply (A p).cube (s := fun v => lone (h v)) (light i) (fun _ _ _ => stripe _ _)
    exact fun _ => ⟨Y,E,f,X i,L i,e,rfl,by rw [← funext rj]; rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
