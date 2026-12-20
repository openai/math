module
public import OAI.NumberTheory.RankCircuits.XL.DL.Melt
public import OAI.NumberTheory.RankCircuits.XL.Gal.Inertia

/-!
# Testing local geometry on a packet column
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset Sys North Fiber Gal


open scoped Matrix

variable {p q : Primes} {X : Type} [AddCommGroup X] [Module ℤ_[p] X]
    [DistribMulAction GA X] [SMulCommClass GA ℤ_[p] X]
    [DistribMulAction GQ X] [SMulCommClass GQ ℤ_[p] X]

/-- A copy of the column representation in the tides. -/
structure Column (X : Type) [AddCommGroup X] [Module ℤ_[p] X]
    [DistribMulAction GQ X] [SMulCommClass GQ ℤ_[p] X]
    {a : Anchor p} (V : Packet a) where
  f : (Fin 2 → QL p) →ₗ[QL p] Tide p X
  inj : Function.Injective f
  intertwine (g v) : f (V.rho g *ᵥ v) = g • f v

namespace Column

variable {a : Anchor p} {V : Packet a}
variable (C : Column X V)

omit [DistribMulAction GA X] [SMulCommClass GA ℤ_[p] X] in
theorem inert {v} : Inert q (C.f v) ↔ ∀ g ∈ inertia q, (V.here q).rho g *ᵥ v = v := by
  unfold Inert
  simp_rw [V.toLifting.here_rho,← C.intertwine,C.inj.eq_iff]


theorem ur (s : Snow q X) (h : ∀ v, Sph q (C.f v)) : V.Ur q := by
  intro g hg
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [Matrix.one_mulVec]
  exact C.inert.mp (s.sph_inert (h _)) g hg

theorem high (s : Snow q X) {n} (hn : 2 ≤ n)
    (h : ∀ v, New q n (C.f v)) : ¬ V.HasInv q := by
  rintro ⟨v,nv,hv⟩
  exact nv (C.inj ((s.high hn (C.inert.mpr hv) (h v)).trans (map_zero C.f).symm))

theorem tame [Inertia] (qp : q ≠ p) (s : Snow q X)
    (h : ∀ v, Stable q (ball q 1) (C.f v)) : V.Tame q := by
  intro g hg
  refine (Inertia.laws a.three_le qp _).wild_rigid _ hg (k := 2)
    (Matrix.ext_of_mulVec_single (fun i => C.inj ?_))
  have e v : C.f (((V.here q).rho g - 1) *ᵥ v) = spill q g (C.f v) := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,map_sub,V.toLifting.here_rho,C.intertwine]; rfl
  rw [pow_two,← Matrix.mulVec_mulVec,e,e,Matrix.zero_mulVec,map_zero,
    s.wild hg (h _)]


theorem scalar [SMulCommClass GQ GA X]
    (s : Snow q X) (h : ∀ v, Stable q GL2.det.ker (C.f v)) :
    a.bar.ScalarI q := by
  intro t ht
  let g := loc q t
  let j := hereK q (mirror q t)
  have e v : C.f (V.rho g *ᵥ v) = j⁻¹ • C.f v := by
    rw [C.intertwine]
    exact (inv_smul_eq_iff.mpr (s.unram ht (h v)).symm).symm
  have global (u) : V.rho u * V.rho g = V.rho g * V.rho u := by
    refine Matrix.ext_of_mulVec_single (fun i => C.inj ?_)
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,e,C.intertwine,e,C.intertwine,smul_comm]
  have central (m : Mat (ZMod p)) : Commute m (a.bar.rho g) := by
    have mm : m ∈ Submodule.span (ZMod p) (Set.range a.bar.rho) := by
      rw [a.irred]; exact Submodule.mem_top
    induction mm using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨u,rfl⟩ := h
      apply ((V.reduction u).mul (V.reduction g)).unique
      rw [global u]
      exact (V.reduction g).mul (V.reduction u)
    | zero => exact Commute.zero_left _
    | add _ _ _ _ i j => exact i.add_left j
    | smul _ _ _ i => exact i.smul_left _
  obtain ⟨z,eq⟩ := Matrix.mem_range_scalar_of_commute_single (fun _ _ _ => central _)
  refine ⟨z,eq.symm.trans ?_⟩
  ext i j
  by_cases d : i = j <;> simp [Matrix.scalar_apply,d]


/-- At an Iwahori-new column of sign s, once the tau trace is 2
(obtained by the compatibility theorem), we get `StSign`. -/
theorem stSign [Inertia] (qp : q ≠ p) (snow : Snow q X)
    (s : ℤˣ)
    (h : ∀ v, New q 1 (C.f v))
    (up : ∀ v, Up q (C.f v) = ((s : ℤ) : QL p) • C.f v)
    (two : (V.here q).tr (tau q) = 2)
    (tr : ∀ v, loc q (frob q) • C.f v + q.val • (loc q (frob q))⁻¹ • C.f v =
      (V.here q).tr (frob q) • C.f v) :
    V.StSign q s := by
  obtain ⟨profile,v,nv,hv⟩ := (Inertia.laws a.three_le qp _).tame_two (V.here q)
    (C.tame qp snow fun v => (h v).stable.mono (ball_le_flag ..)) two
  refine ⟨profile,?_⟩
  let g := loc q (frob q)
  let t : QL p := (s : ℤ)
  have t2 : t*t = 1 := by
    dsimp [t]
    rcases Int.units_eq_one_or s with e|e <;> simp [e]
  let y := V.rho g *ᵥ v - t • v
  have e : g • C.f v - t • C.f v = C.f y := by
    rw [← C.intertwine,← map_smul,← map_sub]
  have k : g • C.f y = (q.val : QL p) • t • C.f y := by
    have k := snow.quadratic (C.inert.mpr hv) (h v)
    dsimp only at k
    rw [up,e,up] at k
    rw [Nat.cast_smul_eq_nsmul]; exact k
  have nx : C.f v ≠ 0 := fun k => nv (C.inj (k.trans (map_zero _).symm))
  have d := congrArg (g⁻¹ • ·) k
  rw [inv_smul_smul,← e,smul_comm g⁻¹,smul_comm g⁻¹ t,smul_sub g⁻¹,
    inv_smul_smul,smul_comm g⁻¹ t,smul_sub t,smul_smul t t,t2,one_smul,smul_sub,
    Nat.cast_smul_eq_nsmul _ _ (g⁻¹ • C.f v)] at d
  refine smul_left_injective _ nx ?_
  dsimp only
  rw [← tr,mul_add,mul_one,add_smul,mul_comm,mul_smul]
  exact sub_eq_sub_iff_add_eq_add.mp d

end Column
end OAI.NumberTheory.RankCircuits.XL.DL
