module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.GAd
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import OAI.NumberTheory.Transcendence.Arith.Adele.Defs
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# The finite adeles of ℚ

* Density of ℚ in Af; intersection with ZHat is ℤ.
* The standard additive character ψ of Af (sign convention on rational
  adeles: `e(-x)`) and its local components. The description via additive
  representatives is exactly the usual one: approximate any finite adele
  modulo integral adeles by a rational r, well defined modulo ℤ.
* Unit group of Af, idelic positive splitting and Dirichlet characters.
  `Ifd.unit` normalizes by a positive rational to lie in the compact subgroup.
* Some more properties of GLAd and the intersection of K with GLQr.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Modularity

noncomputable section

open Filter Topology Matrix
open scoped RestrictedProduct

namespace Af

instance : LocallyCompactSpace Af :=
  RestrictedProduct.locallyCompactSpace_of_addGroup _ (.of_forall fun q => by
    rw [GLq.set_O]; exact isCompact_closedBall ..)

instance : SecondCountableTopology Af :=
  Arith.RProd.secondCountable GLq.isOpen_O

def eval (q : Nat.Primes) : Af →+* ℚ_[q] := RestrictedProduct.evalRingHom _ q
@[simp] theorem eval_apply (q x) : eval q x = x q := by rfl
@[fun_prop] theorem continuous_eval (q) : Continuous (eval q) :=
  RestrictedProduct.continuous_eval q

instance : TotallyDisconnectedSpace Af :=
  ⟨isTotallyDisconnected_of_image
    (continuous_pi continuous_eval).continuousOn DFunLike.coe_injective
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

theorem tendsto_iff {X : Type*} {v : Filter X} {f : X → Af} {x} :
    Tendsto f v (𝓝 x) ↔ (∀ q, Tendsto (fun y => f y q) v (𝓝 (x q))) ∧
      ∃ S ∈ (cofinite : Filter Nat.Primes), ∀ᶠ y in v, ∀ q ∈ S, f y q ∈ GLq.O q :=
  Arith.RProd.tendsto_iff GLq.isOpen_O

open scoped Classical in
def single (q : Nat.Primes) : ℚ_[q] →+ Af where
  toFun := RestrictedProduct.single GLq.O q
  map_zero' := RestrictedProduct.single_zero _ _
  map_add' := RestrictedProduct.single_add GLq.O q

@[simp] theorem single_same (q x) : single q x q = x :=
  RestrictedProduct.single_eq_same (G := fun q : Nat.Primes => ℚ_[q]) GLq.O q x

@[simp] theorem single_ne {q p} (h : p ≠ q) (x) : single q x p = 0 :=
  RestrictedProduct.single_eq_of_ne (G := fun q : Nat.Primes => ℚ_[q]) GLq.O x h

@[fun_prop] theorem continuous_single (q) : Continuous (single q) := by
  refine continuous_iff_continuousAt.mpr fun x =>
    tendsto_iff.mpr ⟨fun p => ?_,_,eventually_cofinite_ne q,
      .of_forall fun _ _ hp => by rw [single_ne hp]; exact zero_mem _⟩
  rcases eq_or_ne p q with rfl|h
  · simp; exact tendsto_id
  · simpa only [single_ne h] using tendsto_const_nhds

def incl : ZHat →+* Af where
  toFun x := ⟨fun q => x q, .of_forall fun q => (GLq.mem_O ..).mpr (x q).property⟩
  map_one' := RestrictedProduct.ext _ _ (fun _ => rfl)
  map_zero' := RestrictedProduct.ext _ _ (fun _ => rfl)
  map_add' _ _ := RestrictedProduct.ext _ _ (fun _ => rfl)
  map_mul' _ _ := RestrictedProduct.ext _ _ (fun _ => rfl)

@[simp] theorem incl_apply (x q) : incl x q = x q := by rfl

theorem injective_incl : Function.Injective incl :=
  fun _ _ h => funext fun q => Subtype.ext (DFunLike.congr_fun h q)

def O : Subring Af := incl.range

theorem mem_O (x) : x ∈ O ↔ ∀ q, ‖x q‖ ≤ 1 := by
  constructor
  · rintro ⟨y,rfl⟩ q
    exact (y q).property
  · exact fun h => ⟨fun q => ⟨x q,h q⟩, rfl⟩

theorem isOpen_O : IsOpen (O : Set Af) := by
  have : (O : Set Af) = {x | ∀ q, True → x q ∈ GLq.O q} := by
    ext; simp [mem_O,GLq.mem_O]
  rw [this]
  exact RestrictedProduct.isOpen_forall_imp_mem GLq.isOpen_O

@[fun_prop] theorem continuous_incl : Continuous incl := by
  refine continuous_iff_continuousAt.mpr fun x =>
    tendsto_iff.mpr ⟨fun q => (continuous_subtype_val.comp (continuous_apply q)).tendsto x,
      Set.univ,univ_mem,.of_forall fun y q _ => (GLq.mem_O ..).mpr (y q).property⟩

theorem isCompact_O : IsCompact (O : Set Af) := isCompact_range continuous_incl

theorem openEmbedding_incl : IsOpenEmbedding incl :=
  ⟨(continuous_incl.isClosedEmbedding injective_incl).isEmbedding,isOpen_O⟩

@[simp] theorem single_mem_O (q x) : single q x ∈ O ↔ ‖x‖ ≤ 1 := by
  rw [mem_O]
  refine ⟨fun h => by simpa using h q,fun h p => ?_⟩
  rcases eq_or_ne p q with rfl|hp
  · simpa
  · simp [hp]

theorem rat_mem_O (x) : rat x ∈ O ↔ ∃ z : ℤ, (z : ℚ) = x := by
  constructor
  · intro h
    refine ⟨_,Rat.coe_int_num_of_den_eq_one ?_⟩
    by_contra he
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
    have : Fact p.Prime := ⟨hp⟩
    let q : Nat.Primes := ⟨p,hp⟩
    have := PadicInt.isUnit_den x (p := q.val)
      (by simpa using (mem_O _).mp h q)
    exact (hp.coprime_iff_not_dvd.mp
      (PadicInt.norm_natCast_eq_one_iff.mp (PadicInt.isUnit_iff.mp this))) hd
  · rintro ⟨z,rfl⟩
    rw [map_intCast]
    exact intCast_mem _ _

theorem exists_denom (x : Af) : ∃ d : ℚ, d ≠ 0 ∧ rat d * x ∈ O := by
  classical
  let y (q : Nat.Primes) : ℚ_[q]ˣ :=
    if h : 1 < ‖x q‖ then Units.mk0 (x q) (norm_pos_iff.mp (zero_lt_one.trans h)) else 1
  let u : Ifd := ⟨y,x.2.mono fun q h => by
    have he : ‖x q‖ ≤ 1 := (GLq.mem_O ..).mp h
    simp [y,he.not_gt]⟩
  refine ⟨_,(Ifd.abs u).ne_zero,(mem_O _).mpr fun q => ?_⟩
  rw [RestrictedProduct.mul_apply,rat_apply,norm_mul,Ifd.norm_abs]
  change ‖(y q).val‖⁻¹ * _ ≤ _
  by_cases h : 1 < ‖x q‖
  · simpa [y,h] using (inv_mul_cancel₀ (zero_lt_one.trans h).ne').le
  · simpa [y,h] using le_of_not_gt h

theorem dense_rat : DenseRange rat := by
  intro x
  obtain ⟨d,hd,y,hy⟩ := exists_denom x
  have e : rat d⁻¹ * incl y = x := by rw [hy,← mul_assoc,← map_mul,inv_mul_cancel₀ hd,map_one,one_mul]
  rw [← e]
  refine ZHat.denseRange_intCast.induction_on y (p := fun z =>
    rat d⁻¹ * incl z ∈ closure (Set.range rat))
    (isClosed_closure.preimage (continuous_const.mul continuous_incl))
    fun i => subset_closure ⟨d⁻¹ * i,?_⟩
  rw [map_mul,map_intCast,map_intCast]

theorem exists_rat (x : Af) : ∃ r, x - rat r ∈ O :=
  dense_rat.exists_mem_open (isOpen_O.preimage (continuous_const.sub continuous_id))
    ⟨x,show x - x ∈ O by simp⟩

private noncomputable def e (r : ℚ) : ℂ :=
  Complex.exp (-(2*Real.pi*Complex.I) * r)

private theorem e_add (r s) : e (r+s) = e r * e s := by
  simp only [e,Rat.cast_add,mul_add,Complex.exp_add]

private theorem e_one (r) : e r = 1 ↔ rat r ∈ O := by
  rw [e, Complex.exp_eq_one_iff,rat_mem_O]
  have h : (2:ℂ)*Real.pi*Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨-z,?_⟩
    have e' : ((-z : ℤ) : ℂ) = r := by
      apply mul_left_cancel₀ h
      push_cast
      linear_combination hz
    exact_mod_cast e'
  · rintro ⟨z,rfl⟩
    exact ⟨-z, by push_cast; ring⟩

private noncomputable def aux (x : Af) : ℂ := e (exists_rat x).choose

private theorem aux_eq (x r) (h : x - rat r ∈ O) : aux x = e r := by
  let s := (exists_rat x).choose
  have h' := O.sub_mem h (exists_rat x).choose_spec
  rw [sub_sub_sub_cancel_left, ← map_sub] at h'
  change e s = _
  conv_lhs => rw [← sub_add_cancel s r]
  rw [e_add,(e_one _).mpr h',one_mul]

/-- The standard additive character on finite adeles (negative sign). -/
def ψ : AddChar Af ℂ where
  toFun := aux
  map_zero_eq_one' := (aux_eq 0 0 (by simp)).trans ((e_one _).mpr (by simp))
  map_add_eq_mul' x y := by
    obtain ⟨r,hr⟩ := exists_rat x
    obtain ⟨s,hs⟩ := exists_rat y
    rw [aux_eq _ _ hr, aux_eq _ _ hs, ← e_add]
    exact aux_eq _ _ (by rw [map_add, add_sub_add_comm]; exact add_mem hr hs)

theorem ψ_rat (r) : ψ (rat r) = Complex.exp (-(2 * Real.pi * Complex.I) * r) :=
  aux_eq _ _ (by simp)

@[simp] theorem ψ_one (x) : ψ x = 1 ↔ x ∈ O := by
  obtain ⟨r,hr⟩ := exists_rat x
  change aux x = _ ↔ _
  rw [aux_eq _ _ hr,e_one]
  exact ⟨fun h => sub_add_cancel x (rat r) ▸ add_mem hr h,
    fun h => sub_sub_cancel x (rat r) ▸ sub_mem h hr⟩

theorem lc_ψ : IsLocallyConstant ψ := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  filter_upwards [(isOpen_O.preimage (continuous_id.sub continuous_const)).mem_nhds
    (show x - x ∈ O by simp)] with y hy
  rw [← sub_add_cancel y x,AddChar.map_add_eq_mul,(ψ_one (y-x)).mpr hy,one_mul]

@[simp] theorem norm_ψ (x) : ‖ψ x‖ = 1 := by
  obtain ⟨r,hr⟩ := exists_rat x
  change ‖aux x‖ = _
  rw [aux_eq _ _ hr]
  simp [e, Complex.norm_exp, Complex.mul_re]

end Af

namespace GLq

variable (q : Nat.Primes)

def ψ : AddChar ℚ_[q] ℂ := Af.ψ.compAddMonoidHom (Af.single q)

@[simp] theorem ψ_single (x) : Af.ψ (Af.single q x) = ψ q x := by rfl

@[simp] theorem ψ_one (x) : ψ q x = 1 ↔ ‖x‖ ≤ 1 := by
  rw [← ψ_single, Af.ψ_one, Af.single_mem_O]

theorem lc_ψ : IsLocallyConstant (ψ q) :=
  Af.lc_ψ.comp_continuous (Af.continuous_single q)

@[simp] theorem norm_ψ (x) : ‖ψ q x‖ = 1 := Af.norm_ψ _

theorem ψ_eq (x y) : ψ q x = ψ q y ↔ ‖x-y‖ ≤ 1 := by
  rw [← ψ_one, AddChar.map_sub_eq_div, div_eq_one_iff_eq (norm_ne_zero_iff.mp (by simp))]

end GLq

namespace Ifd

theorem injective_val : Function.Injective val := by
  intro x y h
  ext q
  exact (val_apply ..).symm.trans ((DFunLike.congr_fun h q).trans (val_apply ..))

/-- The finite ideles are precisely the units in Af. -/
def units : Ifd →* Afˣ := val.toHomUnits
@[simp] theorem val_units (x) : (units x).val = val x := by rfl

private def ev (q : Nat.Primes) : Afˣ →* ℚ_[q]ˣ := Units.map (Af.eval q).toMonoidHom

private theorem ev_mem {q} {x : Afˣ} (h : x.val q ∈ GLq.O q)
    (h' : x⁻¹.val q ∈ GLq.O q) : ev q x ∈ GLq.Ostar q := by
  rw [GLq.mem_Ostar,le_antisymm_iff]
  have e (u : Afˣ) : (ev q u).val = u.val q := by
    change Af.eval q _ = _
    rw [Af.eval_apply]
  rw [GLq.mem_O, ← e] at h h'
  exact ⟨h, by
    rwa [map_inv, Units.val_inv_eq_inv_val,norm_inv,
      inv_le_one₀ (norm_pos_iff.mpr (Units.ne_zero _))] at h'⟩

def ofUnit : Afˣ →* Ifd where
  toFun x := ⟨fun q => ev q x, (x.val.2.and x⁻¹.val.2).mono fun _ h => ev_mem h.1 h.2⟩
  map_one' := RestrictedProduct.ext _ _ (fun q => map_one (ev q))
  map_mul' x y := RestrictedProduct.ext _ _ (fun q => map_mul (ev q) x y)

@[simp] theorem val_ofUnit (x) : val (ofUnit x) = x.val := by
  ext q; rw [val_apply]
  exact Af.eval_apply ..

@[simp] theorem ofUnit_units (x) : ofUnit (units x) = x := injective_val (by simp)
@[simp] theorem units_ofUnit (x) : units (ofUnit x) = x := Units.ext (by simp)

@[fun_prop] theorem continuous_val : Continuous val := by
  refine continuous_iff_continuousAt.mpr fun x => Af.tendsto_iff.mpr ?_
  obtain ⟨hc,S,hs,he⟩ := (R.tendsto_iff _).mp (tendsto_id (x := 𝓝 x))
  simp only [val_apply]
  exact ⟨fun q => (Units.continuous_val.tendsto _).comp (hc q), S,hs,
    he.mono fun y hy q hq => (GLq.mem_O ..).mpr ((GLq.mem_Ostar ..).mp (hy q hq)).le⟩

@[fun_prop] theorem continuous_units : Continuous units := by
  simp only [Units.continuous_iff, ← map_inv,val_units]
  exact ⟨continuous_val,continuous_val.comp continuous_inv⟩

@[fun_prop] theorem continuous_ofUnit : Continuous ofUnit := by
  refine continuous_iff_continuousAt.mpr fun x => (R.tendsto_iff _).mpr ?_
  obtain ⟨-,S,hs,he⟩ := Af.tendsto_iff.mp (Units.continuous_val.tendsto x)
  obtain ⟨-,T,ht,he'⟩ := Af.tendsto_iff.mp ((Units.continuous_val.comp continuous_inv).tendsto x)
  exact ⟨fun q => ((Af.continuous_eval q).units_map).tendsto x, S ∩ T, inter_mem hs ht,
    (he.and he').mono fun y hy q h => ev_mem (hy.1 q h.1) (hy.2 q h.2)⟩

def incl : ZHatˣ →* Ifd := ofUnit.comp (Units.map Af.incl.toMonoidHom)

@[simp] theorem val_incl (x) : val (incl x) = Af.incl x.val :=
  val_ofUnit _

@[simp] theorem val_incl_apply (x q) :
    (incl x q).val = x.val q := by rw [← val_apply,val_incl,Af.incl_apply]

theorem injective_incl : Function.Injective incl := fun x y h =>
  Units.ext (Af.injective_incl (by rw [← val_incl,← val_incl,h]))

@[fun_prop] theorem continuous_incl : Continuous incl :=
  continuous_ofUnit.comp Af.continuous_incl.units_map


def coord (q : Nat.Primes) : ZHatˣ →* ℤ_[q]ˣ := Units.map (ZHat.proj q).toMonoidHom

@[simp] theorem val_coord (q x) : (coord q x).val = x.val q := by rfl

@[fun_prop] theorem continuous_coord (q) : Continuous (coord q) :=
  (ZHat.continuous_proj q).units_map

theorem incl_apply (x q) : incl x q = GLq.uq q (coord q x) :=
  Units.ext (by rw [val_incl_apply,GLq.val_uq,val_coord])

theorem incl_mem (x) : incl x ∈ U := (mem_U _).mpr fun q => by rw [incl_apply,GLq.norm_uq]

theorem val_mem {x} (hx : x ∈ U) : val x ∈ Af.O :=
  (Af.mem_O _).mpr fun q => by rw [val_apply, (mem_U _).mp hx]

theorem incl_range (x) : x ∈ Set.range incl ↔ x ∈ U := by
  constructor
  · rintro ⟨y,rfl⟩; exact incl_mem y
  · intro h
    obtain ⟨a,ha⟩ := val_mem h
    obtain ⟨b,hb⟩ := val_mem (inv_mem h)
    have e : a * b = 1 := Af.injective_incl (by
      rw [map_mul, ha, hb, ← map_mul,mul_inv_cancel,map_one,map_one])
    exact ⟨⟨a,b,e,by rw [mul_comm,e]⟩,injective_val ((val_incl _).trans ha)⟩

theorem openEmbedding_incl : IsOpenEmbedding incl := by
  refine ⟨(continuous_incl.isClosedEmbedding injective_incl).isEmbedding,?_⟩
  rw [show Set.range incl = U from Set.ext incl_range]
  exact co_U.isOpen

theorem normalize_mem (x) : x * rat (abs x) ∈ U := by
  rw [mem_U]
  intro q
  rw [RestrictedProduct.mul_apply, Units.val_mul,norm_mul,val_rat,norm_abs,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (Units.ne_zero _))]

theorem lc_abs : IsLocallyConstant abs := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  have h : ∀ᶠ y in 𝓝 x, y / x ∈ U :=
    (co_U.isOpen.preimage (continuous_id.div' continuous_const)).mem_nhds (show x / x ∈ U by simp)
  simpa only [← abs_eq_one,map_div,div_eq_one] using h

private theorem unit_ex (x) : ∃ u, incl u = x * rat (abs x) :=
  (incl_range _).mpr (normalize_mem x)

/-- Unit component with positive rational splitting. -/
def unit : Ifd →* ZHatˣ where
  toFun x := (unit_ex x).choose
  map_one' := injective_incl ((unit_ex 1).choose_spec.trans (by simp))
  map_mul' x y := injective_incl (by
    rw [(unit_ex (x*y)).choose_spec,map_mul,map_mul,map_mul,(unit_ex x).choose_spec,
      (unit_ex y).choose_spec]; ac_rfl)

theorem incl_unit (x) : incl (unit x) = x * rat (abs x) := (unit_ex x).choose_spec

@[fun_prop] theorem continuous_unit : Continuous unit := by
  apply openEmbedding_incl.isInducing.continuous_iff.mpr
  simp only [Function.comp_def,incl_unit]
  exact continuous_id.mul (lc_abs.comp rat).continuous

@[simp] theorem unit_incl (x) : unit (incl x) = x :=
  injective_incl (by rw [incl_unit,(abs_eq_one _).mpr (incl_mem x),map_one,mul_one])

@[simp] theorem val_rat_eq (x) : val (rat x) = Af.rat x.val := by
  ext q; rw [val_apply,val_rat,Af.rat_apply]

theorem one_le_of_rat_mem {x : ℚˣ} (hx : 0 < x.val) (h : rat (x : ℚˣ) ∈ U) :
    1 ≤ x.val := by
  obtain ⟨z,hz⟩ := (Af.rat_mem_O _).mp (by rw [← val_rat_eq]; exact val_mem h)
  rw [← hz] at hx ⊢
  have : 0 < z := by exact_mod_cast hx
  exact_mod_cast (show 1 ≤ z from this)

theorem eq_one_of_rat_mem {x : ℚˣ} (hx : 0 < x.val) (h : rat x ∈ U) : x = 1 :=
  Units.ext (le_antisymm ((one_le_inv₀ hx).mp
    (by simpa using one_le_of_rat_mem (x := x⁻¹) (by simp [hx]) (by simpa))) (one_le_of_rat_mem hx h))

theorem abs_rat {x : ℚˣ} (hx : 0 < x.val) : abs (rat x) = x⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm]
  exact eq_one_of_rat_mem (mul_pos hx (abs_pos _)) (by rw [map_mul]; exact normalize_mem _)

theorem unit_rat {x : ℚˣ} (hx : 0 < x.val) : unit (rat x) = 1 :=
  injective_incl (by rw [incl_unit,abs_rat hx,map_inv,mul_inv_cancel,map_one])

theorem coord_unit (x q) :
    GLq.uq q (coord q (unit x)) = x q * rat (abs x) q := by rw [← incl_apply,incl_unit]; rfl

theorem coord_unit_single (q : Nat.Primes) (x : ℚ_[q]ˣ) :
    coord q (unit (single q x)) = GLq.up q x := by
  apply GLq.injective_uq
  rw [coord_unit, GLq.uq_up, abs_single,R.single_same,map_zpow]
  have e : rat (GLq.prime q) q = GLq.πq q := Units.ext (by simp)
  rw [← R.eval_apply _ q (_ ^ _),map_zpow,R.eval_apply]
  rw [e]

theorem unit_prime_inv (q) {p} (h : p ≠ q) :
    (unit (single q (GLq.πq q)))⁻¹.val p = q.val := by
  apply Subtype.ext
  rw [← val_coord,map_inv]
  rw [← GLq.val_uq,map_inv,coord_unit,R.single_ne _ h,abs_single,GLq.ordq_πq,
    zpow_neg,zpow_one,map_inv, RestrictedProduct.inv_apply,one_mul,inv_inv,val_rat]
  simp

theorem mod_unit_prime_inv {N : ℕ} [NeZero N] {q : Nat.Primes} (h : ¬q.val ∣ N) :
    ZHat.mod N (unit (single q (GLq.πq q)))⁻¹.val = q.val := by
  rw [← map_natCast (ZHat.mod N), ZHat.mod_eq, ZHat.dvd_iff]
  intro p
  rw [Pi.sub_apply, Pi.natCast_apply, Pi.natCast_apply]
  rcases eq_or_ne p q with rfl|hp
  · have hu := PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
      (p.prop.coprime_iff_not_dvd.mpr h))
    exact hu.dvd
  · rw [unit_prime_inv _ hp,sub_self]
    exact dvd_zero _

variable {N : ℕ} [NeZero N]

def dirChar (χ : DirichletCharacter ℂ N) : Ifd →* ℂ where
  toFun x := χ (ZHat.mod N (unit x)⁻¹.val)
  map_one' := by simp
  map_mul' x y := by rw [map_mul,mul_inv,Units.val_mul,map_mul,map_mul]

theorem loc_dirChar (χ : DirichletCharacter ℂ N) : IsLocallyConstant (dirChar χ) :=
  (IsLocallyConstant.of_discrete (fun x => χ x)).comp_continuous
    ((ZHat.continuous_mod N).comp (Units.continuous_val.comp continuous_unit.inv))

theorem dirChar_rat (χ : DirichletCharacter ℂ N) {x : ℚˣ} (hx : 0 < x.val) :
    dirChar χ (rat x) = 1 := by simp [dirChar,unit_rat hx]

theorem dirChar_single (χ : DirichletCharacter ℂ N) {q : Nat.Primes} (h : ¬q.val ∣ N) :
    dirChar χ (single q (GLq.πq q)) = χ q.val := congrArg χ (mod_unit_prime_inv h)

theorem exists_dirichlet (χ : DirichletCharacter ℂ N) :
    ∃ f : Ifd →* ℂ, IsLocallyConstant f ∧ (∀ x : ℚˣ, 0 < x.val → f (rat x) = 1) ∧
      ∀ᶠ q in cofinite, f (single q (GLq.πq q)) = χ q.val := by
  refine ⟨dirChar χ,loc_dirChar χ,fun _ => dirChar_rat χ,?_⟩
  filter_upwards [GLq.eventually_factorization N] with q h
  exact dirChar_single χ (by
    rw [← pow_one q.val,q.prop.pow_dvd_iff_le_factorization (NeZero.ne N),h]
    simp)

end Ifd

namespace GLAd

@[fun_prop] theorem continuous_det : Continuous det := by
  refine continuous_iff_continuousAt.mpr fun x => (R.tendsto_iff _).mpr ?_
  obtain ⟨hc,S,hs,he⟩ := (R.tendsto_iff _).mp (tendsto_id (x := 𝓝 x))
  simp only [det_apply]
  exact ⟨fun q => (GeneralLinearGroup.continuous_det.tendsto _).comp (hc q), S,hs,
    he.mono fun y hy q h => (GLq.mem_Ostar ..).mpr ((GLq.mem_K ..).mp (hy q h)).2⟩

@[fun_prop] theorem continuous_n : Continuous n := by
  refine continuous_iff_continuousAt.mpr fun x => (R.tendsto_iff _).mpr ?_
  obtain ⟨hc,S,hs,he⟩ := Af.tendsto_iff.mp (tendsto_id (x := 𝓝 x))
  simp only [n_apply]
  exact ⟨fun q => ((G2.continuous_n _).tendsto _).comp (hc q), S,hs,
    he.mono fun y hy q h => (GLq.n_mem_K ..).mpr ((GLq.mem_O ..).mp (hy q h))⟩

@[simp] theorem n_single (q x) :
    n (Af.single q x) = single q (GLq.n q x) := by
  apply RestrictedProduct.ext; intro p
  rcases eq_or_ne p q with rfl|h
  · simp [single]
  · simp [single,h]

@[fun_prop] theorem continuous_l : Continuous l := by
  refine continuous_iff_continuousAt.mpr fun x => (R.tendsto_iff _).mpr ?_
  obtain ⟨hc,S,hs,he⟩ := Af.tendsto_iff.mp (tendsto_id (x := 𝓝 x))
  simp only [l_apply]
  exact ⟨fun q => ((G2.continuous_l _).tendsto _).comp (hc q), S,hs,
    he.mono fun y hy q h => (GLq.l_mem_K ..).mpr ((GLq.mem_O ..).mp (hy q h))⟩

@[simp] theorem l_single (q x) :
    l (Af.single q x) = single q (GLq.l q x) := by
  apply RestrictedProduct.ext; intro p
  rcases eq_or_ne p q with rfl|h
  · simp [single]
  · simp [single,h]

@[fun_prop] theorem continuous_a : Continuous a := by
  refine continuous_iff_continuousAt.mpr fun x => (R.tendsto_iff _).mpr ?_
  obtain ⟨hc,S,hs,he⟩ := (R.tendsto_iff _).mp (tendsto_id (x := 𝓝 x))
  simp only [a_apply]
  exact ⟨fun q => ((G2.continuous_a _).tendsto _).comp (hc q), S,hs,
    he.mono fun y hy q h => (GLq.a_mem_K ..).mpr ((GLq.mem_Ostar ..).mp (hy q h))⟩

@[simp] theorem a_single (q x) :
    a (Ifd.single q x) = single q (GLq.a q x) := by
  apply RestrictedProduct.ext; intro p
  rcases eq_or_ne p q with rfl|h
  · simp [single,Ifd.single]
  · simp [single,Ifd.single,h]

@[fun_prop] theorem continuous_d : Continuous d := by
  refine continuous_iff_continuousAt.mpr fun x => (R.tendsto_iff _).mpr ?_
  obtain ⟨hc,S,hs,he⟩ := (R.tendsto_iff _).mp (tendsto_id (x := 𝓝 x))
  simp only [d_apply]
  exact ⟨fun q => ((G2.continuous_d _).tendsto _).comp (hc q), S,hs,
    he.mono fun y hy q h => (GLq.d_mem_K ..).mpr ((GLq.mem_Ostar ..).mp (hy q h))⟩

@[simp] theorem d_single (q x) :
    d (Ifd.single q x) = single q (GLq.d q x) := by
  apply RestrictedProduct.ext; intro p
  rcases eq_or_ne p q with rfl|h
  · simp [single,Ifd.single]
  · simp [single,Ifd.single,h]

@[fun_prop] theorem continuous_z : Continuous z := by
  refine continuous_iff_continuousAt.mpr fun x => (R.tendsto_iff _).mpr ?_
  obtain ⟨hc,S,hs,he⟩ := (R.tendsto_iff _).mp (tendsto_id (x := 𝓝 x))
  simp only [z_apply]
  exact ⟨fun q => ((G2.continuous_z _).tendsto _).comp (hc q), S,hs,
    he.mono fun y hy q h => (GLq.z_mem_K ..).mpr ((GLq.mem_Ostar ..).mp (hy q h))⟩

@[simp] theorem z_single (q x) :
    z (Ifd.single q x) = single q (GLq.z q x) := by
  apply RestrictedProduct.ext; intro p
  rcases eq_or_ne p q with rfl|h
  · simp [single,Ifd.single]
  · simp [single,Ifd.single,h]

@[simp] theorem det_single (q x) :
    det (single q x) = Ifd.single q x.det := by
  apply RestrictedProduct.ext; intro p
  rcases eq_or_ne p q with rfl|h
  · simp [single,Ifd.single]
  · simp [single,Ifd.single,h]

theorem lc_detAbs : IsLocallyConstant detAbs := by
  rw [show ⇑detAbs = Ifd.abs ∘ det from funext detAbs_eq]
  exact Ifd.lc_abs.comp_continuous continuous_det

theorem detAbs_ad (g : GLQr) : detAbs (GLQr.ad g) = g.val.det⁻¹ := by
  rw [detAbs_eq,GLQr.det_ad,Ifd.abs_rat g.property]

theorem detAbs_single (q x) :
    detAbs (single q x) = GLq.prime q ^ (-GLq.ordq q x.det) := by
  rw [detAbs_eq,det_single,Ifd.abs_single]

@[simp] theorem det_n (x) : det (n x) = 1 := by
  apply RestrictedProduct.ext; intro q
  rw [det_apply,n_apply,G2.det_n]
  rfl

@[simp] theorem n_mem_K (x) : n x ∈ K ↔ x ∈ Af.O := by
  simp [mem_K,Af.mem_O]

@[simp] theorem det_l (x) : det (l x) = 1 := by
  apply RestrictedProduct.ext; intro q
  rw [det_apply,l_apply,G2.det_l]
  rfl

@[simp] theorem l_mem_K (x) : l x ∈ K ↔ x ∈ Af.O := by
  simp [mem_K,Af.mem_O]

@[simp] theorem det_a (x) : det (a x) = x := by
  apply RestrictedProduct.ext; intro q
  rw [det_apply,a_apply,G2.det_a]

@[simp] theorem a_mem_K (x) : a x ∈ K ↔ x ∈ Ifd.U := by
  simp [mem_K,Ifd.mem_U]

@[simp] theorem det_d (x) : det (d x) = x := by
  apply RestrictedProduct.ext; intro q
  rw [det_apply,d_apply,G2.det_d]

@[simp] theorem d_mem_K (x) : d x ∈ K ↔ x ∈ Ifd.U := by
  simp [mem_K,Ifd.mem_U]

@[simp] theorem det_z (x) : det (z x) = x ^ 2 := by
  apply RestrictedProduct.ext; intro q
  rw [det_apply,z_apply,G2.det_z]
  rw [sq,sq,RestrictedProduct.mul_apply]

@[simp] theorem z_mem_K (x) : z x ∈ K ↔ x ∈ Ifd.U := by
  simp [mem_K,Ifd.mem_U]

theorem z_comm (x y) : z x * y = y * z x := by
  apply RestrictedProduct.ext; intro q
  rw [RestrictedProduct.mul_apply,RestrictedProduct.mul_apply,z_apply,G2.z_comm]

variable (N : ℕ)

@[simp] theorem n_mem_K0 (x) : n x ∈ K0 N ↔ x ∈ Af.O := by
  simp [mem_K0,Af.mem_O]

@[simp] theorem n_mem_K1 (x) : n x ∈ K1 N ↔ x ∈ Af.O := by
  simp [mem_K1,Af.mem_O]

@[simp] theorem a_mem_K0 (x) : a x ∈ K0 N ↔ x ∈ Ifd.U := by
  simp [mem_K0,Ifd.mem_U]

@[simp] theorem a_mem_K1 (x) : a x ∈ K1 N ↔ x ∈ Ifd.U := by
  simp [mem_K1,Ifd.mem_U]

@[simp] theorem d_mem_K0 (x) : d x ∈ K0 N ↔ x ∈ Ifd.U := by
  simp [mem_K0,Ifd.mem_U]

@[simp] theorem z_mem_K0 (x) : z x ∈ K0 N ↔ x ∈ Ifd.U := by
  simp [mem_K0,Ifd.mem_U]

theorem a_prime (q) :
    (a (Ifd.rat (GLq.prime q)))⁻¹ * single q (GLq.a q (GLq.πq q)) ∈ K1 N := by
  rw [← a_single,← map_inv,← map_mul,a_mem_K1]
  have h := Ifd.normalize_mem (Ifd.single q (GLq.πq q))
  rwa [Ifd.abs_single,GLq.ordq_πq,zpow_neg,zpow_one,map_inv,mul_comm] at h

end GLAd

namespace GLQr

open GLAd

theorem det_one_of_ad_mem {g} (h : ad g ∈ K) : g.val.det = 1 := by
  have := det_K h
  rw [det_ad] at this
  exact Ifd.eq_one_of_rat_mem g.property this

theorem ad_sl_mem (x) : ad (sl x) ∈ K := by
  rw [mem_K]
  intro q; rw [GLq.mem_K]
  constructor
  · intro i j
    rw [sl_ad_entry]
    simpa using (x i j : ℤ_[q]).property
  · rw [← det_apply,det_ad]
    simp

theorem ad_mem_K (g) : ad g ∈ K ↔ ∃ x, sl x = g := by
  constructor
  · intro h
    have he (i j) : Af.rat (g.val i j) ∈ Af.O :=
      (Af.mem_O _).mpr fun q => by
        rw [Af.rat_apply,← ad_entry]
        exact ((GLq.mem_K ..).mp ((mem_K _).mp h q)).1 i j
    choose A hA using fun i j => (Af.rat_mem_O _).mp (he i j)
    have hd : (Matrix.of A).det = 1 := by
      have d := congrArg Units.val (det_one_of_ad_mem h)
      apply Int.cast_injective (α := ℚ)
      simpa [det_fin_two,hA] using d
    refine ⟨⟨Matrix.of A, hd⟩,Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))⟩
    erw [sl_entry]
    exact hA i j
  · rintro ⟨x,rfl⟩
    exact ad_sl_mem _

end GLQr
