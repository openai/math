module
public import OAI.NumberTheory.RankCircuits.XL.Sys.Stock
public import OAI.NumberTheory.RankCircuits.XL.DL.Modulation

/-!
# Finite action at a principal level
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset Sys


variable {q p : Primes} {L : Level}

/-- Reduction mod q. -/
abbrev red (q : Primes) : Kq q →* G q := GL2.map PadicInt.toZMod

theorem red_surj (q : Primes) : Function.Surjective (red q) := by
  intro g
  obtain ⟨a,e⟩ := KA.res_surjective q.val g
  exact ⟨_,(KA.res_prime q a).symm.trans e⟩

theorem red_eq_one (a : Kq q) : red q a = 1 ↔ a ∈ ball q 1 := by
  let g := KA.single q a
  have h : g q = a := by simp [g]
  rw [← h,mem_ball,red,← KA.res_prime,← KA.res_prime_power]
  have e (N : ℕ) [NeZero N] (hn : N = q.val) :
      KA.res q.val g = 1 ↔ KA.res N g = 1 := by subst N; rfl
  exact e _ (pow_one _)

def rises (g : G q) : Kq q := (red_surj q g).choose
def loud (g : G q) : GA := hereK q (rises g)
@[simp] theorem red_rises (g : G q) : red q (rises g) = g := (red_surj q g).choose_spec

theorem pool_normal (q : Primes) : (pool q 1).Normal := by
  unfold pool; infer_instance

theorem red_pool {a : Kq q} (h : a ∈ pool q 1) :
    ∃ t, scalar t = red q a := by
  have le : pool q 1 ≤ (Subgroup.center (G q)).comap (red q) := by
    refine sup_le (fun g hg => ?_) (fun g hg => ?_)
    · rw [Subgroup.mem_comap,(red_eq_one _).mpr hg]
      exact Subgroup.one_mem _
    · obtain ⟨s,rfl⟩ := (GL2.mem_center _).mp hg
      rw [Subgroup.mem_comap,GL2.mem_center]
      exact ⟨_,(map_scalar ..).symm⟩
  exact (GL2.mem_center _).mp (le h)

theorem scalar_lift (s : (k q)ˣ) : ∃ u, red q (scalar u) = scalar s := by
  obtain ⟨x,h⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := q.val)) s.val
  obtain ⟨u,rfl⟩ := (padic_isUnit _ _).mpr (h.symm ▸ s.ne_zero)
  exact ⟨u,(map_scalar ..).trans (congrArg _ (Units.ext h))⟩


theorem pool_move {X : Type} [MulAction GA X] {x : X}
    (h : Stable q (pool q 1) x) (k : Kq q) :
    Stable q (pool q 1) (hereK q k • x) := by
  intro a ha
  rw [← inv_smul_eq_iff,← mul_smul,← mul_smul,← map_inv,← map_mul,← map_mul]
  exact h _ ((pool_normal q).conj_mem' a ha k)

variable {R : Type} [CommRing R] {X : Type} [AddCommGroup X] [Module R X]
    [DistribMulAction GA X] [SMulCommClass GA R X]

/-- Supports the finite matrix action. -/
structure Principal (q : Primes) (M : Submodule R X) : Prop where
  poolFix : ∀ ⦃x⦄, x ∈ M → Stable q (pool q 1) x
  here (k) : ∀ ⦃x⦄, x ∈ M → hereK q k • x ∈ M

namespace Principal

variable {M : Submodule R X}

theorem principal_pool (q : Primes) :
    Principal q (stableSpace R X q (pool q 1)) :=
  ⟨fun _ h => h,fun k _ h => pool_move h k⟩

theorem quarter (h : L q = pool q 1) :
    Principal q (fixedSpace R X L) := by
  have f {x : X} (hx : Fixed L x) : Stable q (pool q 1) x := h ▸ hx q
  refine ⟨fun _ hx => f hx,fun k x hx => ?_⟩
  change Fixed L x at hx
  intro l
  rcases eq_or_ne l q with rfl|d
  · rw [h]
    exact pool_move (f hx) k
  exact (hx l).away d (kin q k)


variable (h : Principal q M)
include h

omit [SMulCommClass GA R X] in
theorem same {g₁ g₂} (e : red q g₁ = red q g₂) {x} (hx : x ∈ M) :
    hereK q g₁ • x = hereK q g₂ • x := by
  rw [← inv_smul_eq_iff,← mul_smul,← map_inv,← map_mul]
  exact h.poolFix hx _ (ball_le_pool _ _ ((red_eq_one _).mp (by rw [map_mul,map_inv,e,
    inv_mul_cancel])))

def rep : Representation R (G q) M where
  toFun g := (DistribSMul.toLinearMap R X (loud g)).restrict (h.here _)
  map_one' := by
    ext x
    exact (h.same (g₁ := rises 1) (g₂ := 1) (by simp) x.prop).trans (by simp)
  map_mul' g k := by
    ext x
    change _ = hereK q _ • hereK q _ • x.val
    rw [← mul_smul,← map_mul]
    exact h.same (g₁ := rises (g * k)) (by simp) x.prop

theorem val_rep (g x) : (h.rep g x).val = loud g • x.val := rfl

theorem at_rep (g x) : (h.rep (red q g) x).val = hereK q g • x.val :=
  h.same (red_rises _) x.prop

theorem plain : Plain h.rep := by
  intro s
  obtain ⟨u,e⟩ := scalar_lift s
  ext x
  rw [← e,h.at_rep]
  exact h.poolFix x.prop _
    (center_le_pool _ _ ((GL2.mem_center _).mpr ⟨_,rfl⟩))


theorem pair (h' : Principal p M) (d : q ≠ p) (a b) :
    Commute (h.rep a) (h'.rep b) := by
  have c : Commute (loud a) (loud b) := commute_hereG_ne d (kin q _) (kin p _)
  unfold Commute SemiconjBy
  ext
  simp only [End.mul_apply,val_rep,← mul_smul,c.eq]

end Principal

/-- The subgroup imposing flatness at principal level. -/
def evenPool (q : Primes) : Subgroup (Kq q) :=
  pool q 1 ⊔ (det.comp (red q)).ker

theorem pool_le_evenPool : pool q 1 ≤ evenPool q := le_sup_left

theorem calm_evenPool (h : Calm p L) (d : q ≠ p) :
    Calm p (L.set q (evenPool q)) :=
  h.set d (Subgroup.isOpen_mono pool_le_evenPool (open_pool ..))
    ((center_le_pool ..).trans pool_le_evenPool)

theorem mem_evenPool {g : Kq q} (e : det (red q g) = 1) : g ∈ evenPool q :=
  (le_sup_right : (det.comp (red q)).ker ≤ evenPool q) e

theorem Principal.flat {M : Submodule R X} (h : Principal q M) (x : M) :
    Flat h.rep x ↔ Stable q (evenPool q) x.val := by
  constructor
  · intro f
    refine (h.poolFix x.prop).sup (fun g e => ?_)
    rw [← h.at_rep,f _ e]
  · intro t g e
    apply Subtype.ext
    exact t _ (mem_evenPool (g := rises g) (by rw [red_rises,e]))


theorem det_one_evenPool {g : Kq q} (e : det g = 1) : g ∈ evenPool q :=
  mem_evenPool (by rw [red,det_map,e,map_one])

theorem Principal.upper_of_one {M : Submodule R X} (h : Principal q M) {x : M}
    (f : hereK q (upper 1) • x.val = x.val) (t) :
    h.rep (upper t) x = x := by
  have e : h.rep (u q) x = x := by
    apply Subtype.ext
    rw [show u q = red q (upper 1) by rw [red,map_upper,map_one],h.at_rep,f]
  obtain ⟨i,hi⟩ := u_power t
  rw [← hi,map_pow]
  clear hi
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,End.mul_apply,e,ih]

/-- Whittaker equations in the ambient module. -/
def tuned (X : Type) [AddCommGroup X] [Module R X] [DistribMulAction GA X]
    [SMulCommClass GA R X] (L : G q → R) : Submodule R X where
  carrier := {x | ∀ g, bite (fun a => loud (a * g) • x) = L g • x}
  zero_mem' _ := by simp [bite]
  add_mem' a b g := by
    rw [smul_add,← a g,← b g]
    simp [bite,add_sub_add_comm, sum_add_distrib]
  smul_mem' t _ a g := by
    rw [smul_comm,← a g]
    simp only [bite, smul_sum,smul_sub,smul_comm (loud _) t]


variable {c : G q → R} {x : X}

theorem mem_tuned :
    x ∈ tuned X c ↔ ∀ g, bite (fun a => loud (a * g) • x) = c g • x := .rfl

theorem Principal.tuned_iff {M : Submodule R X} (h : Principal q M) (x : M) :
    x.val ∈ tuned X c ↔ x ∈ choir h.rep c := by
  rw [mem_tuned,mem_choir]
  refine forall_congr' fun g => ?_
  rw [← M.subtype_injective.eq_iff,whistle_apply]
  simp_rw [← End.mul_apply,← map_mul]
  rw [map_bite]
  rfl

theorem tuned_map (f : End R X) (e : ∀ (g : GA) x, f (g • x) = g • f x)
    (hx : x ∈ tuned X c) :
    f x ∈ tuned X c := by
  intro g
  simp_rw [← e]
  rw [← map_bite,mem_tuned.mp hx,map_smul]

end OAI.NumberTheory.RankCircuits.XL.DL
