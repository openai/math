module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Norm
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.BD

/-!
# The crystalline period ring

* `BC`, Fontaine's B-cris, as subalgebra of `BD` (B-dR): invert the
  period t in the rational crystalline plus ring. Frobenius and Galois
  action; Frobenius injective. Compatibility with Galois action on BD.
* Tate period `BD.t` and its transformation by the cyclotomic character.
* Working in the field BD: linear projection onto BDPlus, residue and
  symbol maps. Subring `BD.jetInt` of elements integral through a given
  jet length; evaluation in `PD`.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Deep

noncomputable section

open Arith.Local

variable {p : ℕ} [Fact p.Prime]

local notation "O" => integers ℂ_[p]

namespace Cyclo

lemma exists_exponent {R : Type*} [CommRing R] [IsDomain R] (hp : (p : R) ≠ 0)
    (e d : Cyclo p R) :
    ∃ c : ℤ_[p], ∀ n, d.z n = e.z n ^ (PadicInt.toZModPow n c).val := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hn (n : ℕ) : 0 < p^n := NeZero.pos _
  have he := e.primitive_of_ne hp
  choose a ha₀ ha using fun n => (he n).eq_pow_of_pow_eq_one (d.pow_root n)
  have eq (n i j : ℕ) : e.z n ^ i = e.z n ^ j ↔ (i : ZMod (p^n)) = j := by
    have ho := IsPrimitiveRoot.iff_orderOf.mp (he n)
    have hf : IsOfFinOrder (e.z n) := by rw [← orderOf_pos_iff, ho]; exact hn n
    rw [hf.pow_eq_pow_iff_modEq, ho, ZMod.natCast_eq_natCast_iff]
  have dvd (n : ℕ) (c : ℤ_[p]) :
      (p : ℤ_[p])^n ∣ c - (a n : ℤ_[p]) ↔ PadicInt.toZModPow n c = a n := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
      map_natCast, sub_eq_zero]
  have hw : Whole (p : ℤ_[p]) := by simpa using (PA.adic_Zp p).whole
  obtain ⟨c,hc⟩ := hw.complete (fun n => a n) (fun n => by
    rw [dvd, map_natCast, ← eq, ha n, ← e.compat n, pow_right_comm, ha, d.compat])
  exact ⟨c, fun n => by
    rw [← ha, eq, ZMod.natCast_zmod_val, (dvd n c).mp (hc n)]⟩

lemma cyc_spec (g : GQp p) (e : Cyclo p O) (n) :
    (e.map (galInt g)).z n =
      e.z n ^ (PadicInt.toZModPow n (cyc p g : ℤ_[p])).val := by
  apply Subtype.ext
  change (galInt g _ : ℂ_[p]) = _
  rw [galInt_coe]
  exact cyc_spec_cp g (e.primitive_coe n).pow_eq_one

end Cyclo

lemma BT.t_dvd {R : Type*} [CommRing R] [IsDomain R] [FontaineBase p R]
    (L : ℕ∞) (e d : Cyclo p R) :
    t e L ∣ t d L := by
  obtain ⟨c,h⟩ := Cyclo.exists_exponent FontaineBase.regular.ne_zero e d
  rw [t_zpow e d c h]
  exact dvd_mul_left _ _

lemma BDPlus.act_t (g : GQp p) (e : Cyclo p O) :
    act g (BPos.t e) = algebraMap ℤ_[p] _ (cyc p g) * BPos.t e := by
  rw [act_def, BPos.map_t, BPos.t_zpow e _ (cyc p g : ℤ_[p]) (Cyclo.cyc_spec g e)]

namespace BD

variable (e : Cyclo p (integers ℂ_[p]))

lemma t_parameter : Parameter (p:=p) (BPos.t e) := by
  apply parameter_of_dvd (BDPlus.trait e)
  · rw [BDPlus.ξ_def]; exact (BPos.ξ_assoc_t e).dvd
  · rw [BDPlus.ξ_def]; exact (BPos.ξ_assoc_t e).symm.dvd

def t (e : Cyclo p O) : BD p :=
  inc p (BPos.t e)

lemma inc_t : inc p (BPos.t e) = t e := by rfl

lemma t_ne : t e ≠ 0 := parameter_ne (t_parameter e)

lemma act_t (g : GQp p) :
    act g (t e) = algebraMap ℤ_[p] _ (cyc p g) * t e := by
  rw [← inc_t, act_inc, BDPlus.act_t, map_mul, AlgHom.map_algebraMap]

lemma mem_fil_t (i : ℤ) (x) :
    x ∈ fil p i ↔ ∃ a, x = t e ^ i * inc p a :=
  mem_fil (t_parameter e) i x

lemma t_zpow_fil (i : ℤ) : t e ^ i ∈ fil p i :=
  zpow_fil (t_parameter e) i

lemma t_pow_fil (r : ℕ) : t e ^ r ∈ fil p r := by
  rw [← zpow_natCast]
  exact t_zpow_fil _ _

lemma t_shift (i j : ℤ) (x) :
    t e ^ i * x ∈ fil p (i+j) ↔ x ∈ fil p j :=
  shift_fil (t_parameter e) i j x

end BD

namespace BT

local notation "Bp" => BT p O ⊤

/-- Inclusion of rational crystalline plus into de Rham. -/
def toBD (p : ℕ) [Fact p.Prime] :
    BT p (integers ℂ_[p]) ⊤ →ₐ[ℚ_[p]] BD p :=
  ((BD.inc p).restrictScalars ℚ_[p]).comp pos

lemma toBD_def (x : Bp) : toBD p x = BD.inc p (pos x) := by rfl

lemma toBD_inj (p : ℕ) [Fact p.Prime] : Function.Injective (toBD p) :=
  (BD.inj p).comp pos_injective

lemma toBD_t (e : Cyclo p O) :
    toBD p (t e ⊤) = BD.t e := by
  rw [toBD_def, BPos.pos_t, BD.inc_t]

lemma toBD_fil (n : ℕ) (x) :
    toBD p x ∈ BD.fil p n ↔ x ∈ fil p O ⊤ n := by
  rw [toBD_def, BD.inc_fil_nat, pos_fil]

instance : IsDomain Bp := Function.Injective.isDomain (toBD p) (toBD_inj p)

/-! Galois action -/

variable {L : ℕ∞}

private lemma act_inv_aux (g h : GQp p) (he : g*h = 1) (x) :
    map p L (galInt g) (map p L (galInt h) x) = x := by
  rw [← map_comp, ← galInt_mul, he, galInt_one, map_id]

def act (g : GQp p) : BT p O L ≃ₐ[ℚ_[p]] BT p O L where
  __ := map p L (galInt g)
  invFun := map p L (galInt g⁻¹)
  left_inv := act_inv_aux g⁻¹ g (inv_mul_cancel _)
  right_inv := act_inv_aux g g⁻¹ (mul_inv_cancel _)

lemma act_def (g : GQp p) (x : BT p O L) :
    act g x = map p L (galInt g) x := by rfl

lemma toBD_act (g : GQp p) (x) :
    toBD p (act g x) = BD.act g (toBD p x) := by
  rw [toBD_def, act_def, pos_map, toBD_def, BD.act_inc, BDPlus.act_def]

lemma φ_act (g : GQp p) (x) :
    φ (act g x) = act g (φ x) := by
  rw [act_def, φ_map, act_def]

end BT

/-! ### B-cris

We first spell out the general construction: localize a subring of a field
(or larger ring) at an element which becomes a unit there. -/

namespace Inversion

variable {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B]

def away (f : A →ₐ[K] B) (a : A) : Subalgebra K B where
  carrier := {x | ∃ (n : ℕ) (y : A), f a ^ n * x = f y}
  algebraMap_mem' c := ⟨0, algebraMap _ _ c, by rw [pow_zero, one_mul, f.commutes]⟩
  add_mem' := by
    rintro x y ⟨n,r,hr⟩ ⟨m,s,hs⟩
    refine ⟨n+m,a^m*r + a^n*s,?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hr, ← hs, pow_add]
    ring
  mul_mem' := by
    rintro x y ⟨n,r,hr⟩ ⟨m,s,hs⟩
    exact ⟨n+m,r*s, by rw [pow_add, mul_mul_mul_comm, hr, hs, map_mul]⟩

lemma away_mem (f : A →ₐ[K] B) (a : A) (x) :
    x ∈ away f a ↔ ∃ (n : ℕ) (y : A), f a ^ n * x = f y := by rfl

lemma away_mono (f : A →ₐ[K] B) {a b : A} (h : a ∣ b) :
    away f a ≤ away f b := by
  obtain ⟨c,rfl⟩ := h
  rintro x ⟨n,y,hy⟩
  refine ⟨n,c^n*y,?_⟩
  rw [map_mul, mul_pow, mul_comm (f a ^ n), mul_assoc, hy, map_mul, map_pow]

variable {C : Type*} [CommRing C] [Algebra K C]
variable {f : A →ₐ[K] B} {a : A}

def liftAlg (h : Inversion a f.toRingHom) (g : A →ₐ[K] C) (u : IsUnit (g a)) :
    B →ₐ[K] C where
  __ := h.lift g.toRingHom u
  commutes' x := by
    change h.lift _ _ _ = _
    have hh := h.lift_of g.toRingHom u (algebraMap K A x)
    simpa using hh

lemma liftAlg_of (h : Inversion a f.toRingHom) (g : A →ₐ[K] C) (u : IsUnit (g a)) (x) :
    h.liftAlg g u (f x) = g x :=
  h.lift_of g.toRingHom u x

lemma inj_of_base (h : Inversion a f.toRingHom) (g : B →ₐ[K] C)
    (hi : ∀ x, g (f x) = 0 → x = 0) :
    Function.Injective g := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨n,x,hx⟩ := h.clear y
  change f a ^ n * y = f x at hx
  have hz := hi x (by rw [← hx, map_mul, hy, mul_zero])
  rw [hz, map_zero] at hx
  exact (h.unit.pow n).mul_right_eq_zero.mp hx

end Inversion

/-- B-cris, inside B-dR. -/
def BC (p : ℕ) [Fact p.Prime] : Subalgebra ℚ_[p] (BD p) :=
  Inversion.away (BT.toBD p) (BT.t (FontaineBase.root p _) ⊤)

namespace BC

local notation "Bp" => BT p O ⊤

lemma away_eq (e : Cyclo p O) :
    BC p = Inversion.away (BT.toBD p) (BT.t e ⊤) :=
  le_antisymm (Inversion.away_mono _ (BT.t_dvd _ _ _))
    (Inversion.away_mono _ (BT.t_dvd _ _ _))

lemma mem (e : Cyclo p O) (x) :
    x ∈ BC p ↔ ∃ (n : ℕ) (y : Bp), BD.t e ^ n * x = BT.toBD p y := by
  rw [away_eq e, Inversion.away_mem, BT.toBD_t]

lemma toBD_mem (x : Bp) : BT.toBD p x ∈ BC p := by
  rw [mem (FontaineBase.root p _)]
  exact ⟨0,x,by rw [pow_zero, one_mul]⟩

lemma t_mem (e : Cyclo p O) : BD.t e ∈ BC p := by
  rw [← BT.toBD_t]; exact toBD_mem _

lemma t_inv_mem (e : Cyclo p O) : (BD.t e)⁻¹ ∈ BC p :=
  (mem e _).mpr ⟨1,1,by rw [pow_one, mul_inv_cancel₀ (BD.t_ne _), map_one]⟩

def inc : Bp →ₐ[ℚ_[p]] BC p :=
  (BT.toBD p).codRestrict (BC p) toBD_mem

lemma coe_inc (x : Bp) : (inc x : BD p) = BT.toBD p x := by rfl

lemma inj : Function.Injective (inc (p:=p)) := by
  intro x y he
  apply BT.toBD_inj p
  rw [← coe_inc, ← coe_inc, he]

def t (e : Cyclo p O) : BC p := ⟨BD.t e,t_mem e⟩

lemma coe_t (e : Cyclo p O) : (t e : BD p) = BD.t e := by rfl

lemma inc_t (e : Cyclo p O) : inc (BT.t e ⊤) = t e :=
  Subtype.ext (BT.toBD_t e)

lemma t_unit (e : Cyclo p O) : IsUnit (t e) :=
  isUnit_iff_exists_inv.mpr
    ⟨⟨_,t_inv_mem e⟩,Subtype.ext (mul_inv_cancel₀ (BD.t_ne _))⟩

lemma clear (e : Cyclo p O) (x : BC p) :
    ∃ (n : ℕ) (y : Bp), t e ^ n * x = inc y := by
  obtain ⟨n,y,he⟩ := (mem e _).mp x.property
  exact ⟨n,y,Subtype.ext he⟩

lemma inversion (e : Cyclo p O) :
    Inversion (BT.t e ⊤) inc.toRingHom where
  unit := by change IsUnit (inc _); rw [inc_t]; exact t_unit _
  clear x := by
    change ∃ (n : ℕ) (y : Bp), inc _ ^ n * x = inc y
    rw [inc_t]; exact clear e x
  reflect := by
    intro a b h
    rw [inj h]
    exact ⟨0,rfl⟩

lemma ext {R : Type*} [CommRing R] {f g : BC p →+* R}
    (h : ∀ x, f (inc x) = g (inc x)) (y) : f y = g y :=
  (inversion (FontaineBase.root p _)).ext h y

private lemma lift_unit (e : Cyclo p O) :
    IsUnit ((inc.comp BT.φ) (BT.t e ⊤)) := by
  rw [AlgHom.comp_apply, BT.φ_t, map_mul, map_natCast, inc_t]
  exact (PA.qp_unit p _).mul (t_unit e)

/-- Crystalline Frobenius. -/
def φ : BC p →ₐ[ℚ_[p]] BC p :=
  (inversion (FontaineBase.root p _)).liftAlg (inc.comp BT.φ) (lift_unit _)

lemma φ_inc (x : Bp) : φ (inc x) = inc (BT.φ x) :=
  (inversion (FontaineBase.root p _)).liftAlg_of _ (lift_unit _) x

lemma φ_t (e : Cyclo p O) : φ (t e) = (p : BC p) * t e := by
  rw [← inc_t, φ_inc, BT.φ_t, map_mul, map_natCast]

lemma φ_injective : Function.Injective (φ (p:=p)) := by
  apply (inversion (FontaineBase.root p _)).inj_of_base
  intro x hx
  rwa [φ_inc, map_eq_zero_iff _ inj, map_eq_zero_iff _ BT.φ_injective] at hx

lemma act_mem (g : GQp p) {x} (hx : x ∈ BC p) : BD.act g x ∈ BC p := by
  obtain ⟨e⟩ : Nonempty (Cyclo p O) := FontaineBase.cyclo
  obtain ⟨n,y,he⟩ := (mem e _).mp hx
  rw [mem (e.map (galInt g))]
  refine ⟨n,BT.act g y, ?_⟩
  rw [BT.toBD_act, ← he, map_mul, map_pow, ← BD.inc_t, ← BD.inc_t, BD.act_inc,
    BDPlus.act_def, BPos.map_t]

def act (g : GQp p) : BC p ≃ₐ[ℚ_[p]] BC p where
  toFun x := ⟨BD.act g x,act_mem g x.property⟩
  invFun x := ⟨BD.act g⁻¹ x,act_mem _ x.property⟩
  left_inv x := Subtype.ext (show BD.act _ (BD.act _ _) = _ by
    rw [← BD.act_mul, inv_mul_cancel, BD.act_one])
  right_inv x := Subtype.ext (show BD.act _ (BD.act _ _) = _ by
    rw [← BD.act_mul, mul_inv_cancel, BD.act_one])
  map_mul' _ _ := Subtype.ext (map_mul (BD.act g) _ _)
  map_add' _ _ := Subtype.ext (map_add (BD.act g) _ _)
  commutes' x := Subtype.ext ((BD.act g).commutes x)

lemma coe_act (g : GQp p) (x) : (act g x : BD p) = BD.act g x := by rfl

lemma act_mul (g h : GQp p) (x) : act (g*h) x = act g (act h x) :=
  Subtype.ext (BD.act_mul g h x)

lemma act_one (x : BC p) : act (1 : GQp p) x = x :=
  Subtype.ext (BD.act_one (x : BD p))

lemma act_inc (g : GQp p) (x) : act g (inc x) = inc (BT.act g x) :=
  Subtype.ext (BT.toBD_act g x).symm

lemma φ_act (g : GQp p) (x) : φ (act g x) = act g (φ x) := by
  refine ext (f:=(φ.comp (act g).toAlgHom).toRingHom)
    (g:=((act g).toAlgHom.comp φ).toRingHom) (fun y => ?_) x
  change φ (act g _) = act g (φ _)
  rw [act_inc, φ_inc, φ_inc, act_inc, BT.φ_act]

end BC

/-! ### Working inside the field

Often computations want to take place in the field `BD` itself. We have
Fil^i submodules there defined already; we give here some associated
infrastructure: symbols and jets. -/

namespace BD

private lemma exists_proj (p : ℕ) [Fact p.Prime] :
    ∃ f : BD p →ₗ[Qpbar p] BDPlus p, ∀ x, f (inc p x) = x := by
  obtain ⟨f,h⟩ := (inc p).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (inj p))
  exact ⟨f,fun x => LinearMap.congr_fun h x⟩

/-- The inverse to inc, extended linearly (arbitrarily) outside Fil⁰. -/
def proj (p : ℕ) [Fact p.Prime] : BD p →ₗ[Qpbar p] BDPlus p :=
  (exists_proj p).choose

lemma proj_inc (a : BDPlus p) : proj p (inc p a) = a :=
  (exists_proj p).choose_spec a

variable {x y : BD p}

lemma inc_proj (hx : x ∈ fil p 0) : inc p (proj p x) = x := by
  obtain ⟨a,rfl⟩ := (fil_zero x).mp hx
  rw [proj_inc]

lemma proj_one : proj p 1 = 1 := by
  rw [← map_one (inc p), proj_inc]

lemma proj_mul (hx : x ∈ fil p 0) (hy : y ∈ fil p 0) :
    proj p (x*y) = proj p x * proj p y := by
  obtain ⟨a,rfl⟩ := (fil_zero x).mp hx
  obtain ⟨b,rfl⟩ := (fil_zero y).mp hy
  rw [← map_mul, proj_inc, proj_inc, proj_inc]

lemma proj_act (g : GQp p) (hx : x ∈ fil p 0) :
    proj p (act g x) = BDPlus.act g (proj p x) := by
  obtain ⟨a,rfl⟩ := (fil_zero x).mp hx
  rw [act_inc, proj_inc, proj_inc]

/-- The degree-zero symbol, extended linearly outside Fil⁰. -/
def θ (p : ℕ) [Fact p.Prime] : BD p →ₗ[Qpbar p] ℂ_[p] :=
  (BDPlus.θ p).toLinearMap.comp (proj p)

lemma θ_proj (x : BD p) : θ p x = BDPlus.θ p (proj p x) := by rfl

lemma θ_inc (x : BDPlus p) : θ p (inc p x) = BDPlus.θ p x := by
  rw [θ_proj, proj_inc]

lemma θ_one : θ p 1 = 1 := by rw [θ_proj, proj_one, map_one]

lemma θ_alg (a : Qpbar p) :
    θ p (algebraMap (Qpbar p) _ a) = algebraMap (Qpbar p) _ a := by
  rw [← (inc p).commutes, θ_inc, AlgHom.commutes]

lemma θ_mul (hx : x ∈ fil p 0) (hy : y ∈ fil p 0) :
    θ p (x*y) = θ p x * θ p y := by
  rw [θ_proj, proj_mul hx hy, map_mul, θ_proj, θ_proj]

lemma θ_act (g : GQp p) (hx : x ∈ fil p 0) :
    θ p (act g x) = g • θ p x := by
  rw [θ_proj, proj_act _ hx, BDPlus.θ_act, θ_proj]

lemma θ_zero (hx : x ∈ fil p 0) :
    θ p x = 0 ↔ x ∈ fil p 1 := by
  obtain ⟨a,rfl⟩ := (fil_zero x).mp hx
  rw [θ_inc, inc_fil_one]

lemma θ_smaller (hx : x ∈ fil p 1) : θ p x = 0 :=
  (θ_zero (fil_anti p zero_le_one hx)).mpr hx

lemma θ_BTp (x : BT p O ⊤) :
    θ p (BT.toBD p x) = BT.θ (by simp) x := by
  rw [BT.toBD_def, θ_inc, BT.θ_pos]

/-- A strict jump index for BD. -/
lemma jump (hx : x ≠ 0) :
    ∃ i, x ∈ fil p i ∧ x ∉ fil p (i+1) := by
  obtain ⟨i,u,rfl⟩ := factor (std_param p) hx
  exact ⟨i, (factor_fil (std_param p) u u.isUnit _ _).mpr le_rfl,
    fun h => by have := (factor_fil (std_param p) u u.isUnit _ _).mp h; omega⟩

section
variable (e : Cyclo p (integers ℂ_[p])) {i j : ℤ}

lemma shift_zero (hx : x ∈ fil p i) :
    t e ^ (-i) * x ∈ fil p 0 := by
  simpa using (t_shift e (-i) i x).mpr hx

/-- The degree-i symbol with respect to a Tate period, extended linearly. -/
def symbol (i : ℤ) : BD p →ₗ[Qpbar p] ℂ_[p] :=
  (θ p).comp (Algebra.lmul (Qpbar p) (BD p) (t e ^ (-i)))

lemma symbol_def (i) (x) :
    symbol e i x = θ p (t e ^ (-i) * x) := by rfl

lemma symbol_zero (hx : x ∈ fil p i) :
    symbol e i x = 0 ↔ x ∈ fil p (i+1) := by
  rw [symbol_def, θ_zero (shift_zero e hx)]
  simpa using t_shift e (-i) (i+1) x

lemma symbol_mul (hx : x ∈ fil p i) (hy : y ∈ fil p j) :
    symbol e (i+j) (x*y) = symbol e i x * symbol e j y := by
  rw [symbol_def, neg_add, zpow_add₀ (t_ne e), mul_mul_mul_comm,
    θ_mul (shift_zero e hx) (shift_zero e hy), symbol_def, symbol_def]

lemma act_t_qp (g : GQp p) :
    act g (t e) = algebraMap ℚ_[p] _ ((cyc p g : ℤ_[p]) : ℚ_[p]) * t e := by
  rw [act_t, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (BD p)]
  rfl

lemma symbol_act (hx : x ∈ fil p i) (g : GQp p) :
    g • symbol e i x = (((cyc p g : ℤ_[p]) : ℚ_[p]) ^ (-i)) • symbol e i (act g x) := by
  rw [symbol_def, symbol_def, ← θ_act g (shift_zero e hx),
    map_mul, map_zpow₀, act_t_qp, mul_zpow, ← map_zpow₀, mul_assoc,
    ← Algebra.smul_def, LinearMap.map_smul_of_tower]

lemma symbol_t_mul (i : ℤ) (x) :
    symbol e i (t e ^ i * x) = θ p x := by
  rw [symbol_def, ← mul_assoc, ← zpow_add₀ (t_ne e), neg_add_cancel, zpow_zero, one_mul]

end

/-! Integral jets inside BD. -/

def jetInt (p : ℕ) [Fact p.Prime] (n : ℕ) : Subring (BD p) :=
  (BDPlus.lattice p n).map (inc p).toRingHom

variable {n m : ℕ}

lemma jetInt_mem (x) :
    x ∈ jetInt p n ↔ ∃ a ∈ BDPlus.lattice p n, inc p a = x := by rfl

lemma inc_mem (a : BDPlus p) : inc p a ∈ jetInt p n ↔ a ∈ BDPlus.lattice p n := by
  rw [jetInt_mem]
  simp [(inj p).eq_iff]

lemma jetInt_anti (h : m ≤ n) : jetInt p n ≤ jetInt p m := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := (jetInt_mem _).mp hx
  exact (inc_mem a).mpr (BPos.lattice_anti h ha)

lemma jetInt_fil (hx : x ∈ jetInt p n) : x ∈ fil p 0 := by
  obtain ⟨a,-,rfl⟩ := (jetInt_mem _).mp hx
  exact inc_fil_zero _

lemma fil_jetInt (hx : x ∈ fil p n) : x ∈ jetInt p n := by
  obtain ⟨a,rfl⟩ := (fil_zero x).mp (fil_anti p (Int.natCast_nonneg n) hx)
  exact (inc_mem a).mpr (BPos.fil_lattice ((inc_fil_nat n a).mp hx))

lemma jetInt_t (e : Cyclo p O) : t e ∈ jetInt p n := by
  rw [← inc_t, inc_mem]; exact BPos.lattice_t n e

lemma jetInt_ac (a : AC p O) : BT.toBD p (BT.inc a) ∈ jetInt p n := by
  rw [BT.toBD_def, inc_mem]; exact BPos.lattice_ac n a

lemma jetInt_act (g : GQp p) (hx : x ∈ jetInt p n) : act g x ∈ jetInt p n := by
  obtain ⟨a,ha,rfl⟩ := (jetInt_mem _).mp hx
  rw [act_inc, inc_mem]
  exact BDPlus.lattice_act g ha

lemma jetInt_zp (c : ℤ_[p]) : algebraMap ℤ_[p] _ c ∈ jetInt p n := by
  rw [← (inc p).map_algebraMap, inc_mem]
  exact BPos.lattice_zp n c

lemma proj_lattice (hx : x ∈ jetInt p n) : proj p x ∈ BDPlus.lattice p n := by
  rw [← inc_mem, inc_proj (jetInt_fil hx)]; exact hx

lemma θ_jetInt (hn : 0 < n) (hx : x ∈ jetInt p n) : ‖θ p x‖ ≤ 1 := by
  rw [θ_proj]
  exact BDPlus.lattice_θ hn (proj_lattice hx)

lemma jetInt_denom {r : ℕ} (h : r < n) (e : Cyclo p O) (c : ℚ_[p])
    (hx : c • t e ^ r ∈ jetInt p n) :
    ‖((r+1).factorial : ℚ_[p])^(r+1) * c‖ ≤ 1 := by
  rw [← inc_t, ← map_pow, Algebra.smul_def, ← (inc p).map_algebraMap,
    ← map_mul, inc_mem, ← Algebra.smul_def] at hx
  exact BDPlus.lattice_denom h e c hx

def latticeLift (n : ℕ) : jetInt p n →+* BDPlus.lattice p n where
  toFun x := ⟨proj p x,proj_lattice x.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_one' := Subtype.ext proj_one
  map_mul' x y := Subtype.ext (proj_mul (jetInt_fil x.property) (jetInt_fil y.property))

lemma coe_latticeLift (x : jetInt p n) :
    (latticeLift n x : BDPlus p) = proj p x := by rfl

lemma inc_latticeLift (x : jetInt p n) :
    inc p (latticeLift n x) = x := inc_proj (jetInt_fil x.property)

def jet (n : ℕ) : jetInt p n →+* PD p O n ⊤ :=
  (BPos.jet n).comp (latticeLift n)

lemma jet_def (x : jetInt p n) : jet n x = BPos.jet n (latticeLift n x) := by rfl

lemma jet_fil {i : ℕ} {x : jetInt p n} (hx : (x : BD p) ∈ fil p i) :
    jet n x ∈ PD.fil p O n ⊤ i := by
  apply BPos.jet_fil
  rwa [← inc_fil_nat, inc_latticeLift]

lemma jet_act (g : GQp p) {x y : jetInt p n} (h : act g x = y) :
    PD.map p n ⊤ (galInt g) (jet n x) = jet n y := by
  apply BPos.jet_map
  apply inj p
  rwa [← BDPlus.act_def, ← act_inc, inc_latticeLift, inc_latticeLift]

lemma jet_t (e : Cyclo p O) (n) :
    jet n ⟨t e,jetInt_t e⟩ = PD.t n ⊤ e := by
  rw [jet_def, ← BPos.jet_t]
  congr 1
  apply Subtype.ext
  apply inj p
  rw [inc_latticeLift]
  rfl

end BD
end
end OAI.NumberTheory.Transcendence.Deep
