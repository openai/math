module
public import OAI.NumberTheory.RankCircuits.XL.DL.Melt
public import OAI.NumberTheory.RankCircuits.XL.DL.Principal
public import OAI.NumberTheory.RankCircuits.XL.Sys.Diamond

/-!
# The principal compatibility lemma
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset Sys North Fiber


variable {p q : Primes} {X : Type} [AddCommGroup X] [Module ℤ_[p] X]
    [DistribMulAction GA X] [SMulCommClass GA ℤ_[p] X]
    [DistribMulAction GQ X] [SMulCommClass GQ ℤ_[p] X]

theorem red_diamond (q : Primes) : red q (diamond q) = diagA (gem q) := by
  rw [red,diamond,map_diagA]
  exact congrArg _ (Units.ext (cycl₁_val q _).symm)

/-- Geometry fixes a nonsplit generator, hence a pair of strings at q.
This choice works throughout the various spaces. -/
structure Keyed (p : Primes) (X : Type) [AddCommGroup X] [Module ℤ_[p] X]
    [DistribMulAction GA X] [SMulCommClass GA ℤ_[p] X]
    [DistribMulAction GQ X] [SMulCommClass GQ ℤ_[p] X]
    (S : Strings q) : Prop extends Snow q X where
  inertia' : tau q ∈ inertia q
  diamond' : red q (diamond q) = S.D
  constraint : ∃ t : Kq q, red q t = S.B ∧
    ∀ x : Tide p X, Stable q (ball q 1) x →
      (∀ k, downstream q (hereK q k • x) = 0) →
      echoTame q t (q.val + 1) x = 0

theorem Snow.keyed (s : Snow q X)
    (i : tau q ∈ inertia q) (gen : orderOf (gem q) = q.val - 1) :
    ∃ S : Strings q, Keyed p X S := by
  obtain ⟨t,e,h⟩ := s.dl (p := p)
  rw [period] at e
  exact ⟨⟨gem q,red q t,gen,e⟩,s,i,red_diamond _,t,rfl,h⟩


namespace Keyed

variable {S : Strings q} {N : Noble (QL p) q}

private theorem simple_eigen (key : Keyed p X S) {θ : QL p}
    (root : θ ^ (q.val ^ 2 - 1) = 1)
    (f : N.V →ₗ[QL p] Tide p X) (ne : f ≠ 0)
    (eqv : ∀ k x, hereK q k • f x = f (N.r (red q k) x))
    (eig : ∀ x, loc q (tau q) • f x = θ • f x) :
    N.point S = θ + θ⁻¹ := by
  have inj : Function.Injective f := by
    let Z : Subrepresentation N.r :=
      ⟨LinearMap.ker f, fun g x (hx : f x = 0) => by
        obtain ⟨k,rfl⟩ := red_surj _ g
        rw [LinearMap.mem_ker,← eqv,hx,smul_zero]⟩
    rcases eq_bot_or_eq_top Z with h|h
    · exact LinearMap.ker_eq_bot.mp (congrArg Subrepresentation.toSubmodule h)
    · exfalso
      apply ne
      ext x : 1
      change x ∈ Z
      rw [h]; trivial
  have powers (i : ℕ) (x) : loc q (tau q) ^ i • f x = f (θ ^ i • x) := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',mul_smul,ih,eig,← map_smul,pow_succ',mul_smul]
  have echo (a n x) :
      echoTame q a n (f x) = f (ringSum (N.r (red q a)) n θ x) := by
    simp_rw [echoTame,powers,eqv]
    simp only [map_pow,map_smul,ringSum,LinearMap.sum_apply,
      LinearMap.smul_apply,map_sum]
  have rise (x) : swell q (f x) = f (upSum N.r x) := by
    simp [swell,upSum,eqv,red,map_upper,LinearMap.sum_apply]
  have comm : Commute (upSum N.r) (ringSum (N.r S.D) (n q * m q) θ) :=
    Commute.sum_right _ _ _ fun _ _ => ((diag_upSum ..).symm.pow_right _).smul_right _
  rw [period] at root
  refine N.test_point S (fun x hx => inj ?_) root
  obtain ⟨t,e,h⟩ := key.constraint
  rw [Strings.hide,← e,← echo,map_zero]
  apply h
  · intro k hk
    rw [eqv,(red_eq_one k).mpr hk,map_one]
    rfl
  · intro k
    rw [eqv,downstream,rise,echo,show mirror q (tau q) = diamond q from rfl,key.diamond',
      period,← End.mul_apply,← comm.eq,← Strings.scan,hx,map_zero]


variable [SMulCommClass GQ GA X]

private theorem simple_trace (key : Keyed p X S) {θ : QL p}
    (root : θ ^ (q.val ^ 2 - 1) = 1)
    (f : N.V →ₗ[QL p] Tide p X) (ne : f ≠ 0)
    (eqv : ∀ k x, hereK q k • f x = f (N.r (red q k) x))
    (tr : ∀ x, loc q (tau q) • f x + (loc q (tau q))⁻¹ • f x =
      (θ + θ⁻¹) • f x) :
    N.point S = θ + θ⁻¹ := by
  let a := loc q (tau q)
  let d := f - θ • ((DistribSMul.toLinearMap (QL p) (Tide p X) a⁻¹) ∘ₗ f)
  have e x : a • d x = a • f x - θ • f x := by
    change a • (f x - θ • a⁻¹ • f x) = _
    rw [smul_sub,smul_comm a θ,smul_inv_smul]
  by_cases z : d = 0
  · apply key.simple_eigen root f ne eqv
    intro x
    rw [← sub_eq_zero,show loc q (tau q) = a from rfl,← e,z]
    simp
  · have nz : θ ≠ 0 := by rw [period] at root; exact circle_ne (mem_circle.mpr root)
    suffices N.point S = θ⁻¹ + θ⁻¹⁻¹ by simpa [add_comm]
    refine key.simple_eigen (by rw [inv_pow,root,inv_one]) d z (fun k x => ?_) (fun x => ?_)
    · change _ • (f x - θ • a⁻¹ • f x) = _
      rw [smul_sub,smul_comm (hereK _ _) θ,smul_comm _ a⁻¹,eqv]
      rfl
    · rw [show loc q (tau q) = a from rfl,e]
      change _ = _ • (f x - θ • a⁻¹ • f x)
      rw [smul_sub,inv_smul_smul₀ nz,eq_sub_iff_add_eq,sub_add_eq_add_sub,
        sub_eq_iff_eq_add,← add_smul,add_comm θ⁻¹,tr]


/-- At principal level, knowing just the tau trace relation (with
a possible eigenvalue) suffices for the full compatibility here. -/
theorem accord (key : Keyed p X S) {M : Submodule (QL p) (Tide p X)}
    (h : Principal q M) {θ t : QL p}
    (root : θ ^ (q.val ^ 2 - 1) = 1) (pair : t = θ + θ⁻¹)
    (tr : ∀ x ∈ M, loc q (tau q) • x + (loc q (tau q))⁻¹ • x = t • x) :
    S.Accord h.rep t where
  plain := h.plain
  point N i inj := by
    subst t
    let f := M.subtype ∘ₗ i.toLinearMap
    refine key.simple_trace root f ?_ (fun k x => ?_) (fun x => tr _ (i x).prop)
    · obtain ⟨x,ne⟩ := exists_ne (0 : N.V)
      intro z
      exact ne (inj (Subtype.ext (show f x = f 0 by rw [z]; rfl)))
    · change _ = (i _).val
      rw [i.isIntertwining,h.at_rep]
      rfl
  flat x hx := by
    have e := key.unram key.inertia'
      (((h.flat x).mp hx).mono (fun _ hk => det_one_evenPool hk))
    change hereK q (diamond q) • _ = _ at e
    apply Subtype.ext
    rw [← key.diamond',← map_inv,Submodule.coe_add,h.at_rep,h.at_rep,
      Submodule.coe_smul_of_tower,map_inv,← tr _ x.prop]
    have d : hereK q (diamond q) • x.val = (loc q (tau q))⁻¹ • x.val :=
      (inv_smul_eq_iff.mpr (by rw [smul_comm,e])).symm
    rw [d,inv_smul_eq_iff.mpr e.symm,add_comm]


theorem upper_rule (key : Keyed p X S) {θ t : QL p}
    (root : θ ^ (q.val ^ 2 - 1) = 1) (pair : t = θ + θ⁻¹)
    {x : Tide p X} (level : Stable q (pool q 1) x)
    (up : hereK q (upper 1) • x = x)
    (tr : loc q (tau q) • x + (loc q (tau q))⁻¹ • x = t • x) :
    jewel q • x + (jewel q)⁻¹ • x = t • x := by
  let a := loc q (tau q)
  let M : Submodule (QL p) (Tide p X) :=
    stableSpace _ _ q (pool q 1) ⊓
    { carrier := {x | a • x + a⁻¹ • x = t • x}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at *
        rw [smul_add,smul_add,add_add_add_comm,hx,hy,smul_add]
      smul_mem' := by
        intro c x hx
        simp only [Set.mem_ofPred_eq] at *
        rw [smul_comm a c, smul_comm a⁻¹ c, ← smul_add,hx, smul_comm] }
  have h : Principal q M := by
    refine ⟨fun _ hx => hx.1,fun k y hy => ⟨pool_move hy.1 _,?_⟩⟩
    have d : a • y + a⁻¹ • y = t • y := hy.2
    change a • _ + a⁻¹ • _ = t • _
    rw [smul_comm a,smul_comm a⁻¹,← smul_add,d,smul_comm]

  let y : M := ⟨x,level,tr⟩
  have e := congrArg Subtype.val ((key.accord h root pair (fun _ hy => hy.2)).upper_rule
    (x := y) (h.upper_of_one up))
  rw [← key.diamond',← map_inv,Submodule.coe_add,h.at_rep,h.at_rep,map_inv] at e
  exact e

end Keyed
end OAI.NumberTheory.RankCircuits.XL.DL
