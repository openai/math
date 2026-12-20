module

public import OAI.NumberTheory.RankCircuits.LT.Outer.Rays
public import OAI.NumberTheory.RankCircuits.LT.CFT.Seam
import OAI.NumberTheory.RankCircuits.LT.CFT.Scout

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {L : Type} [Field L] [NumberField L]

variable [CFT.Global]

lemma supply (ac : AllComplex K)
    (χ : (Ade K)ˣ →* ℂ) (cont : Continuous χ) (fin : (Set.range χ).Finite)
    (prin : ∀ a, χ (Ade.diagU a) = 1) {x} (bad : χ x = -1) :
    Fan x (fun _ w => χ w.P = -1) := by
  intro U hU
  have near := CFT.cold χ cont fin
  apply (CFT.Global.dirichlet ac x _ (inter_mem hU near)).mono
  rintro p ⟨w,d,a,z,u,⟨hu,e⟩,r⟩
  refine ⟨w,?_,d,a,z,u,hu,r⟩
  have eq := prin a
  rw [r,map_mul,map_mul,map_mul,CFT.arch_one ac χ near,e,mul_one,mul_one,bad] at eq
  linear_combination -eq

lemma escape (t : Flight K L) {S : Set Primes} (cof : S ∈ cofinite) :
    ∃ p ∈ S, ∃ v : Spot K (some p), ¬ t.Split v := by
  obtain ⟨χ,c,pr,n,r,x,nx⟩ := CFT.Global.normCharacter t
  have fin : (Set.range χ).Finite := by
    apply (Polynomial.nthRootsFinset t.d (1 : ℂ)).finite_toSet.subset
    rintro _ ⟨y,rfl⟩; exact (Polynomial.mem_nthRootsFinset t.prime.pos _).mpr (r y)
  by_contra! all
  refine nx (CFT.Global.trivial χ c fin pr ?_ x)
  filter_upwards [cof] with p hp v
  obtain ⟨w,h⟩ := Spot.under_surjective t.i v
  have eq := n w.P
  rwa [t.NAU_P h,Flight.stretch,ite_eq_left (all p hp v),pow_one] at eq

end OAI.NumberTheory.RankCircuits.LT.Outer
