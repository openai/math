module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.AccessCut

/-! # Burning through a tour: criterion ensuring nonconstant place map -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open AG Space Wall _root_.CategoryTheory

section

variable {k : Type} [Field k] [IsAlgClosed k] (K : CFF.FunctionField k) (w : K.Places)

lemma loc_pow (x y : K.localRing w) (hx : x ≠ 0) (hy : ¬ IsUnit y) : ∃ n : ℕ, x ∣ y ^ n := by
  by_cases hz : y = 0
  · exact ⟨1,by simp [hz]⟩
  rw [K.isUnit_iff] at hy
  have pos : 0 < K.ord w y :=
    lt_of_le_of_ne ((K.mem_localRing w).mp y.property) (fun e => hy ⟨hz,e.symm⟩)
  obtain ⟨n,h⟩ := exists_nat_gt (K.ord w x / K.ord w y)
  have a : (x : K.Generic) ≠ 0 := fun h => hx (Subtype.ext h)
  have b : (y : K.Generic) ≠ 0 := fun h => hz (Subtype.ext h)
  have z : (x : K.Generic)⁻¹ * (y : K.Generic)^n ∈ K.localRing w := by
    rw [K.mem_localRing,K.ord_mul _ (inv_ne_zero a) (pow_ne_zero _ b),K.ord_inv,K.ord_pow]
    linarith [(div_lt_iff₀ pos).mp h]
  exact ⟨n,⟨_,z⟩,Subtype.ext (mul_inv_cancel_left₀ a _).symm⟩


lemma loc_spec {A : CommAlgCat k} [IsDomain A] (p : K.Loc w ⟶ A) (P)
    (ne : primeMap p ⊥ ≠ primeMap p P) : Function.Injective p := by
  refine (injective_iff_map_eq_zero p.hom).mpr fun x hx => ?_
  by_contra nz
  refine ne (le_antisymm (fun y e => (show ⊥ ≤ P from bot_le) e) ?_)
  intro y m
  obtain ⟨n,h⟩ := loc_pow K w x y nz fun u =>
    (primeMap p P).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ m u)
  have e : x ∈ (primeMap p ⊥).asIdeal := hx
  exact (primeMap p ⊥).isPrime.mem_of_pow_mem n (Ideal.mem_of_dvd _ h e)

end

variable {R : Roster} {S : Shape R} {O : Layer S} {Y : Special O}
         {s : Y.gd.Pixel}

def Burns (s : Y.gd.Pixel) {A : R.Alg} [IsDomain A] (x : RootPt Y A) : Prop :=
  point x.pt ⊥ ∉ s.set ∧ ∃ P, point x.pt P ∈ s.set

lemma Burns.injective {A : R.Alg} [IsDomain A] {x : RootPt Y A} (hy : Burns s x)
    {K : CFF.FunctionField R.k} {w} (p : K.Loc w ⟶ A)
    {a h} {z : RootPt Y (K.Loc w)} (e : x.act a h = z.map p) : Function.Injective p := by
  obtain ⟨u,P,t⟩ := hy
  rw [root_act _ x _ a h,e] at u t
  refine loc_spec K w p P fun eq => u ?_
  change point (Y.space.map p _) _ ∈ _ at t ⊢
  rwa [point_map,eq,←point_map p _ P]

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
