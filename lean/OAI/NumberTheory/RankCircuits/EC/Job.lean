module
public import OAI.NumberTheory.RankCircuits.EC.Model
public import OAI.NumberTheory.RankCircuits.EC.Extend
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Jobs, basics

Level membership, field membership, Galois action by extending
field automorphisms to the complex numbers.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.EC

variable {n m : ℕ} {P : Pt}

lemma torsion_of_grid [NeZero n] (hp : P ∈ grid n) : IsOfFinAddOrder P :=
  isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,NeZero.pos _,hp⟩

lemma Model.auto_grid (E : Model) (g) :
    E.auto g P ∈ grid n ↔ P ∈ grid n := by simp [mem_grid,←map_nsmul]

namespace Base

variable (E : Base)

lemma mem_level : P ∈ E.level n ↔ n • P ∈ E.seed := Iff.rfl

lemma seed_le_level (n) : E.seed ≤ E.level n :=
  fun _ h => E.seed.nsmul_mem h _

lemma grid_level (n) : grid n ≤ E.level n := by
  intro P hp
  rw [mem_level, mem_grid.mp hp]
  exact E.seed.zero_mem

lemma nsmul_level : n • P ∈ E.level m ↔ P ∈ E.level (m*n) := by
  rw [mem_level,mem_level,mul_smul]

lemma level_mono (h : n ∣ m) : E.level n ≤ E.level m := by
  obtain ⟨k,rfl⟩ := h
  intro P hp
  rw [←nsmul_level]
  exact (E.level _).nsmul_mem hp k

lemma grid_of_level (hp : P ∈ E.level n) (ht : IsOfFinAddOrder P) :
    P ∈ grid n :=
  E.seed_torsion (n • P) hp ht.nsmul

lemma frac_level [NeZero n] {z} (hz : pr z ∈ E.level m) :
    pr (Z.frac n z) ∈ E.level (m*n) := by rwa [←nsmul_level,←map_nsmul,Z.nsmul_frac]

lemma auto_seed (g) : E.auto g P ∈ E.seed ↔ P ∈ E.seed := by
  constructor
  · intro h
    rwa [show E.auto g P = P by
      exact (E.auto g).injective (E.seed_fixed g _ h)] at h
  · intro h; rwa [E.seed_fixed g _ h]

lemma auto_level (g) : E.auto g P ∈ E.level n ↔ P ∈ E.level n := by
  rw [mem_level,←map_nsmul,auto_seed,mem_level]

lemma drift_grid (g) (hp : P ∈ E.level n) :
    E.auto g P - P ∈ grid n := by
  rw [mem_grid,smul_sub,←map_nsmul,E.seed_fixed g (n • P) hp, sub_self]

lemma vec_grid [NeZero n] (hp : P ∈ grid n) : E.vec P = 0 := by
  have h := E.vec.map_nsmul n P
  rw [mem_grid.mp hp,map_zero,←Nat.cast_smul_eq_nsmul ℝ] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast NeZero.ne n)

lemma vec_auto [NeZero n] (g) (hp : P ∈ E.level n) :
    E.vec (E.auto g P) = E.vec P := by
  rw [←sub_eq_zero,←map_sub]
  exact E.vec_grid (E.drift_grid g hp)

lemma ell_le_C : E.ℓ ≤ E.C := E.bad_le _ E.ell_bad

lemma r_le_C : E.r ≤ E.C := by have := E.C_dom; omega
lemma Cgeo_le_C : E.Cgeo ≤ E.C := by have := E.C_dom; omega
lemma C_pos : 0 < E.C := E.r_pos.trans_le E.r_le_C

lemma ell_odd : Odd E.ℓ := E.ell.prop.odd_of_ne_two (by have := E.ell_large; omega)

lemma clean_ne {p} (hp : p ∉ E.bad) : p.val ≠ E.ℓ :=
  fun e => hp ((Subtype.ext e : p = E.ell).symm ▸ E.ell_bad)

lemma clean_coprime {p} (hp : p ∉ E.bad) : Nat.Coprime p.val E.ℓ :=
  (Nat.coprime_primes p.prop E.ell.prop).mpr (E.clean_ne hp)

end Base

namespace Job

variable {E : Env} (J : Job E)

lemma k_large : 100 ≤ J.k := E.C_large.trans J.large
lemma k_pos : 0 < J.k := NeZero.pos _
lemma ell_le_k : E.ℓ ≤ J.k := E.ell_le_C.trans J.large
lemma d_odd : Odd J.d := E.ell_odd.pow
lemma k_lt_d : J.k < J.d := (Nat.lt_two_pow_self).trans_le
  (Nat.pow_le_pow_left E.ell.prop.two_le _)
lemma d_large : 100 ≤ J.d := J.k_large.trans J.k_lt_d.le
lemma ell_dvd : E.ℓ ∣ J.d := dvd_pow_self E.ℓ J.k_pos.ne'
lemma d_dvd : J.d ∣ J.mainN := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
lemma main_dvd : J.mainN ∣ J.fullN := mul_dvd_mul_left _ (pow_dvd_pow _ (by decide))

lemma main_full : J.main ≤ J.full := E.level_mono J.main_dvd

lemma auto_full (g) : E.auto g P ∈ J.full ↔ P ∈ J.full := E.auto_level g
lemma auto_main (g) : E.auto g P ∈ J.main ↔ P ∈ J.main := E.auto_level g

lemma full_coprime {p} (hp : p ∉ E.bad) : Nat.Coprime p.val J.fullN := by
  refine Nat.Coprime.mul_right ?_ ((E.clean_coprime hp).pow_right J.k |>.pow_right 32)
  have ne : p.val ≠ 2 := by have := E.clean_large p hp; omega
  exact ((Nat.coprime_primes p.prop Nat.prime_two).mpr ne).pow_right 5

lemma b_grid : J.b ∈ grid (J.d ^ 8) := by
  rw [mem_grid, ←J.b_order]
  exact addOrderOf_nsmul_eq_zero _

lemma b_tors : IsOfFinAddOrder J.b := torsion_of_grid J.b_grid
lemma b_full_grid : J.b ∈ grid J.fullN :=
  grid_mono (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _) J.b_grid

lemma b_full : J.b ∈ J.full := E.grid_level _ J.b_full_grid

lemma b_not_divides {n} (hn : 0 < n) (hn' : n ≤ J.d^3) :
    ¬addOrderOf J.b ∣ J.mainN * n := by
  have := J.d_pos
  apply Nat.not_dvd_of_pos_of_lt (mul_pos (NeZero.pos _) hn)
  rw [J.b_order, mainN]
  calc
    _ < J.d * J.d^4 * n := by gcongr; exact (by decide : 32 < 100).trans_le J.d_large
    _ ≤ J.d * J.d^4 * J.d^3 := by gcongr
    _ = _ := by ring

lemma b_nsmul {n} (hn : 0 < n) (hn' : n ≤ J.d^3) :
    n • J.b ∉ J.main := by
  intro h
  apply J.b_not_divides hn hn'

  rw [addOrderOf_dvd_iff_nsmul_eq_zero, mul_smul, ←mem_grid]
  exact E.grid_of_level h J.b_tors.nsmul

lemma b_not_main : J.b ∉ J.main := by
  simpa using J.b_nsmul Nat.one_pos (Nat.one_le_pow _ _ J.d_pos)

lemma b_ne : J.b ≠ 0 := fun e => J.b_not_main (e.symm ▸ J.main.zero_mem)

lemma b_zsmul {n : ℤ} (hn : n ≠ 0) (hn' : n.natAbs ≤ J.d^3) :
    n • J.b ∉ J.main := by
  have h := J.b_nsmul (Int.natAbs_pos.mpr hn) hn'
  rcases n with n | n
  · simpa using h
  · simpa [negSucc_zsmul] using h

abbrev S : Subfield ℂ := E.sub J.k

lemma adequate : Adequate E.toBase J.k J.S := E.adequate _ J.large

lemma unr {p} (hp : p ∉ E.bad) : UnramifiedAt J.K p :=
  J.adequate.unr p hp
lemma degree : Module.finrank ℚ J.K ∣ E.C * E.ℓ ^ (J.k * E.C) :=
  J.adequate.degree

lemma x_mem (h : P ∈ J.full) : E.T.x P ∈ J.S := J.adequate.x _ h

lemma y_mem (h : P ∈ J.full) : E.T.y P ∈ J.S := J.adequate.y _ h

lemma root_mem : E.root ∈ J.S := J.adequate.root

variable {z w : Z}

lemma sigma_mem (h : pr z ∈ J.full) : E.T.sigma z ∈ J.S :=
  J.adequate.sigma _ h
lemma phase_mem (h : pr z ∈ J.full) (h' : pr w ∈ J.full) : phase z w ∈ J.S :=
  J.adequate.phase _ _ h h'

lemma psi_mem (h : pr z ∈ J.full) (h' : pr w ∈ J.full) : E.T.psi z w ∈ J.S :=
  J.S.mul_mem (J.sigma_mem (by rw [map_add]; exact J.full.add_mem h' h)) (J.phase_mem h h')

lemma incl_mem (x : J.K) : J.incl x ∈ J.S := x.2

lemma incl_read {x} (hx : x ∈ J.S) : J.incl (J.read x) = x := by
  rw [read,dite_eq_left hx]
  rfl

lemma read_incl (x : J.K) : J.read (J.incl x) = x :=
  J.incl.injective (J.incl_read (J.incl_mem x))

instance : Countable J.K :=
  Cardinal.mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))

def arch (e : Arch J.K) : ℂ ≃+* ℂ :=
  (extend_pair J.incl e).choose

lemma arch_incl (e : Arch J.K) (x : J.K) : J.arch e (J.incl x) = e x :=
  (extend_pair J.incl e).choose_spec x

def fin {p} (e : FinEmb J.K p) : ℂ ≃+* Cp p :=
  (extend_pair_Cp J.incl e).choose

lemma fin_incl {p} (e : FinEmb J.K p) (x : J.K) : J.fin e (J.incl x) = e x :=
  (extend_pair_Cp J.incl e).choose_spec x

def act (g : J.Gal) : ℂ ≃+* ℂ := J.arch (J.incl.comp g.toRingHom)

lemma act_incl (g : J.Gal) (x : J.K) : J.act g (J.incl x) = J.incl (g x) :=
  J.arch_incl _ x

lemma arch_read (e : Arch J.K) {x} (h : x ∈ J.S) : e (J.read x) = J.arch e x := by
  rw [←arch_incl, incl_read J h]
lemma fin_read {p} (e : FinEmb J.K p) {x} (h : x ∈ J.S) : e (J.read x) = J.fin e x := by
  rw [←fin_incl, incl_read J h]
lemma act_read (g : J.Gal) {x} (h : x ∈ J.S) :
    J.incl (g (J.read x)) = J.act g x := by
  rw [←act_incl, incl_read J h]

lemma mem_of_fixed {x} (h : ∀ g : ℂ ≃+* ℂ, (∀ y ∈ J.S, g y = y) → g x = x) :
    x ∈ J.S := by
  obtain ⟨y,rfl⟩ := exists_of_fixed J.incl (fun g hg =>
    h g (fun y hy => by rw [←J.incl_read hy,hg]))
  exact J.incl_mem _

lemma auto_fixed {g : ℂ ≃+* ℂ} (hg : ∀ y ∈ J.S, g y = y)
    (hp : P ∈ J.full) : E.auto g P = P := Eq.trans
  (E.auto_congr (h:=1) (hg _ (J.x_mem hp)) (hg _ (J.y_mem hp))) (E.auto_one P)

lemma zeta_mem (hp : P ∈ J.full) (ht : IsOfFinAddOrder P) : E.T.zeta P ∈ J.S :=
  J.mem_of_fixed fun g hg => by rw [←E.auto_zeta g ht,J.auto_fixed hg hp]

lemma slope_mem {Q} (hp : P ∈ J.full) (hq : Q ∈ J.full) : E.T.slope P Q ∈ J.S :=
  J.mem_of_fixed fun _ hg => by rw [←E.auto_slope,J.auto_fixed hg hp,J.auto_fixed hg hq]

lemma exists_gal (e : Arch J.K) : ∃ g : J.Gal, ∀ x, e x = J.incl (g x) := by
  let := J.incl.toAlgebra
  obtain ⟨g,hg⟩ := (Normal.algHomEquivAut ℚ ℂ J.K).symm.surjective e.toRatAlgHom
  exact ⟨g, fun x => DFunLike.congr_fun hg.symm x⟩

lemma auto_mem (σ : ℂ ≃+* ℂ) {x} (hx : x ∈ J.S) : σ x ∈ J.S := by
  obtain ⟨g,hg⟩ := J.exists_gal (σ.toRingHom.comp J.incl)
  have e : σ x = J.incl (g (J.read x)) :=
    (congrArg σ (J.incl_read hx).symm).trans (hg _)
  exact e.symm ▸ J.incl_mem _

lemma act_one {x} (h : x ∈ J.S) : J.act 1 x = x := by rw [←J.act_read _ h]; exact J.incl_read h

lemma act_mul (a b) {x} (h : x ∈ J.S) :
    J.act (a*b) x = J.act a (J.act b x) := by
  rw [←J.incl_read h,act_incl,act_incl,act_incl]; rfl

lemma auto_act_one (h : P ∈ J.full) : E.auto (J.act 1) P = P :=
  J.auto_fixed (fun _ => J.act_one) h

lemma auto_act_mul (a b) (h : P ∈ J.full) :
    E.auto (J.act (a*b)) P = E.auto (J.act a) (E.auto (J.act b) P) := by
  rw [←E.auto_mul]
  exact E.auto_congr (J.act_mul a b (J.x_mem h)) (J.act_mul a b (J.y_mem h))

lemma chi_mem (hd : n ∣ J.fullN) (x y : Grid n) : Grid.chi n x y ∈ J.S :=
  J.S.pow_mem (J.phase_mem (E.grid_level _ (grid_mono hd y.up_mem))
    (E.grid_level _ (grid_mono hd x.up_mem))) _

open NumberField

lemma exists_i : ∃ x : J.K, x^2 = -1 := by
  let z := Z.mk 1 0
  let w := Z.mk 0 1
  have hz : pr z = 0 := by simpa [z] using period 1 0
  have hw : pr w = 0 := by simpa [w] using period 0 1
  have hw' : pr (Z.frac 2 w) ∈ J.full :=
    E.grid_level _ (grid_mono (n:=2) (dvd_mul_of_dvd_left (by decide) _) (by
      rw [mem_grid,←map_nsmul,Z.nsmul_frac,hw]))

  refine ⟨J.read (phase z (Z.frac 2 w)), J.incl.injective ?_⟩
  rw [map_pow,map_neg,map_one,J.incl_read (J.phase_mem (by rw [hz]; exact J.full.zero_mem) hw'),
    ←phase.nsmul_right,Z.nsmul_frac,phase_def,bar_period hz,bar_period hw]
  simp [Z.area,z,w,turn_one]

instance : IsTotallyComplex J.K where
  isComplex w := by
    rw [←InfinitePlace.not_isReal_iff_isComplex]
    intro h
    let g := w.embedding_of_isReal h
    obtain ⟨x,e⟩ := J.exists_i
    have : g x ^ 2 = -1 := by rw [←map_pow,e,map_neg,map_one]
    nlinarith

end Job
end OAI.NumberTheory.RankCircuits.EC
