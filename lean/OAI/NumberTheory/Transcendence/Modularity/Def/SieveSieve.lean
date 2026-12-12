module

public import OAI.NumberTheory.Transcendence.Modularity.Def.SieveSpec
import OAI.NumberTheory.Transcendence.Modularity.Def.SieveDescend
import OAI.NumberTheory.Transcendence.Modularity.EighthRoot
import Mathlib.RingTheory.ZMod.UnitsCyclic


noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def
namespace Sieving

open Arith Local Filter NumberField

namespace MixedTate

local notation "two" => (Subtype.mk 2 Nat.prime_two : Nat.Primes)
variable {ρ : Res two} {E : IntermediateField ℚ ℂ}

lemma generated (n : ℕ) (H : Subgroup (ZMod (2 ^ (n+2)))ˣ)
    (a b : (ZMod (2 ^ (n+2)))ˣ) (va : a.val = -1) (vb : b.val = 5)
    (ha : a ∈ H) (hb : b ∈ H) : H = ⊤ := by
  have card : Nat.card (ZMod (2 ^ (n+2)))ˣ = 2 ^ n * 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime_pow_succ Nat.prime_two (n+1), pow_succ, show 2-1 = 1 from rfl, mul_one]
  have cb : Nat.card (Subgroup.zpowers b) = 2 ^ n := by
    rw [Nat.card_zpowers, ← orderOf_injective _ Units.coeHom_injective, Units.coeHom_apply,
        vb, ZMod.orderOf_five]
  have large : 2 ^ n < Nat.card H := by
    by_contra! h
    rw [← cb] at h
    have eq := Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hb) h
    rw [← eq] at ha
    let d : 4 ∣ 2 ^ (n+2) := pow_dvd_pow 2 (by omega : 2 ≤ n+2)
    have hb' : b ∈ (ZMod.unitsMap d).ker := by
      rw [MonoidHom.mem_ker, ZMod.unitsMap_def]
      exact Units.ext (show ZMod.castHom d _ b.val = 1 by rw [vb, map_ofNat]; decide)
    have he := Subgroup.zpowers_le.mpr hb' ha
    rw [MonoidHom.mem_ker, ZMod.unitsMap_def] at he
    have hh : ZMod.castHom d (ZMod 4) a.val = 1 := congrArg Units.val he
    rw [va, map_neg, map_one] at hh
    exact (by decide : (-1 : ZMod 4) ≠ 1) hh
  rw [← Subgroup.index_eq_one]
  have eq := H.index_mul_card.trans card
  have pos : 0 < 2 ^ n := pow_pos (by decide) _
  rcases Nat.lt_or_ge H.index 2 with h|h
  · interval_cases H.index <;> omega
  · have := Nat.mul_le_mul_right (Nat.card H) h
    omega

/-- Signs of the two radicals under the two generators. -/
structure Signs (ρ : Res two) where
  i : qbar
  t : qbar
  i_sq : i^2 = -1
  t_sq : t^2 = 2
  a : GQ
  b : GQ
  pa : proj ρ a = 1
  pb : proj ρ b = 1
  ca (n : ℕ) : (modCyc (2 ^ n) a).val = -1
  cb (n : ℕ) : (modCyc (2 ^ n) b).val = 5
  ai : a i = -i
  at' : a t = t
  bi : b i = i
  bt : b t = -t
  fixed (g : GQ) : modCyc 8 g = 1 → g i = i ∧ g t = t

lemma signs (good : ρ.Good) : Nonempty (Signs ρ) := by
  obtain ⟨a,ea,pa⟩ := disjoint_two good rfl (-1)
  have five : IsUnit ((5:ℕ) : ℤ_[2]) := by
    rw [PadicInt.isUnit_iff]
    change ‖(((5:ℕ) : ℤ_[2]) : ℚ_[2])‖ = 1
    rw [PadicInt.coe_natCast, Padic.norm_natCast_eq_one_iff]
    decide
  obtain ⟨b,eb,pb⟩ := disjoint_two good rfl five.unit
  have ca (n) : (modCyc (2 ^ n) a).val = -1 := by
    rw [← cycQ_toZModPow, ea]
    simp
  have cb (n) : (modCyc (2 ^ n) b).val = 5 := by
    rw [← cycQ_toZModPow, eb, five.unit_spec, map_natCast]
    simp

  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot qbar 8
  have z4 := eighth_fourth_pow hz
  have az : a z = z⁻¹ := by
    rw [modCyc_spec a hz.pow_eq_one, show (modCyc 8 a).val = -1 from ca 3]
    exact eq_inv_of_mul_eq_one_left ((pow_succ z 7).symm.trans hz.pow_eq_one)
  have bz : b z = -z := by
    rw [modCyc_spec b hz.pow_eq_one, show (modCyc 8 b).val = 5 from cb 3]
    change z^5 = _
    rw [pow_succ, z4, neg_one_mul]
  refine ⟨⟨z^2,z+z⁻¹,(pow_mul z 2 2).symm.trans z4, eighth_add_inv_sq hz,
    a,b,pa,pb,ca,cb,?_,?_,?_,?_,?_⟩⟩
  · rw [map_pow, az, inv_pow]
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [neg_mul, ← pow_add, z4, neg_neg]
  · rw [map_add, map_inv₀, az, inv_inv, add_comm]
  · rw [map_pow, bz, neg_sq]
  · rw [map_add, map_inv₀, bz, inv_neg, neg_add]
  · have : Fact (1 < 8) := ⟨by decide⟩
    intro g hg
    rw [map_pow, map_add, map_inv₀, modCyc_spec g hz.pow_eq_one, hg,
      Units.val_one, ZMod.val_one, pow_one]
    exact ⟨rfl,rfl⟩

variable (s : SieveData ρ E) (w : Signs ρ)

lemma Signs.ine : w.i ≠ 0 := by
  intro h
  simpa [h] using w.i_sq

lemma Signs.tne : w.t ≠ 0 := by
  intro h
  simpa [h] using w.t_sq

private lemma parity (z : qbar) (hz : z^2 = 1) : ∃ j : ℕ, z = (-1)^j := by
  rcases sq_eq_one_iff.mp hz with h|h
  · exact ⟨0,by simp [h]⟩
  · exact ⟨1,by simp [h]⟩

include s

lemma correct_two {n : ℕ} {x : qbar} (hn : x ≠ 0)
    (pow : ∀ g ∈ GK E, g (x^2) = x^2)
    (fix : ∀ g ∈ GK E, modCyc (2 ^ (n+3)) g = 1 → g x = x) :
    Correct two E x := by
  obtain ⟨w⟩ := signs s.good
  have ha := s.le w.pa
  have hb := s.le w.pb
  obtain ⟨j,hj⟩ := parity _ (delta_pow hn _ (pow _ ha))
  obtain ⟨k,hk⟩ := parity _ (delta_pow hn _ (pow _ hb))
  have nz := mul_ne_zero (pow_ne_zero j w.ine) (pow_ne_zero k w.tne)
  refine ⟨w.i^j * w.t^k, (-1)^j, k, .inr rfl, ?_, ?_, ?_⟩
  · exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,neg_one_sq⟩).pow
  · change _ ^ 2 = _
    rw [mul_pow, pow_right_comm w.i, pow_right_comm w.t, w.i_sq, w.t_sq]
  apply fixed_of_generate (m := 2 ^ (n+3))
  · intro g hg eg
    obtain ⟨gi,gt⟩ := w.fixed g (ker_modCyc_le
      (pow_dvd_pow 2 (Nat.le_add_left 3 n)) eg)
    rw [map_div₀, fix g hg eg, map_mul, map_pow, map_pow, gi, gt]
  · intro H hH
    refine le_of_le_of_eq le_top (generated (n+1) H _ _ (w.ca _) (w.cb _)
      (hH _ ha (fixed_div hn nz ?_)) (hH _ hb (fixed_div hn nz ?_))).symm
    · rw [hj, delta, eq_div_iff nz, map_mul, map_pow, map_pow, w.ai, w.at',
        ← mul_assoc, ← mul_pow, neg_one_mul]
    · rw [hk, delta, eq_div_iff nz, map_mul, map_pow, map_pow, w.bi, w.bt,
        mul_left_comm, ← mul_pow, neg_one_mul]

variable [NumberField E]

lemma no_fourth (u : Eˣ) :
    ¬ ∃ᶠ Q in Enforce ρ, ∀ q ∈ Q, HasRoots (u.val^2 * 2) 4 q := by
  intro freq
  obtain ⟨w⟩ := signs s.good
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (inclQbar E u.val * w.t) (by decide : 0 < 2)
  have hn : x ≠ 0 := by
    rintro rfl
    exact mul_ne_zero ((map_ne_zero _).mpr u.ne_zero) w.tne (hx.symm.trans (by simp))
  have hx4 : x ^ 4 = inclQbar E (u.val^2 * 2) := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, hx, mul_pow, w.t_sq,
      map_mul, map_pow, map_ofNat]
  have fixed := detect_root (d := 2) s.good s.le freq hn hx4

  -- a,b must commute on x. But a acts with sign and b with factor ±i.
  have eq := fixed ((w.a*w.b)⁻¹ * (w.b*w.a)) ⟨by
    show cycQ _ _ = 1
    rw [map_mul, map_inv, map_mul, map_mul, mul_comm ((cycQ _) w.b), inv_mul_cancel],
    by simp [w.pa,w.pb]⟩
  have comm : delta x (w.b*w.a) = delta x (w.a*w.b) := by
    rw [← mul_inv_cancel_left (w.a*w.b) (w.b*w.a), delta, AlgEquiv.mul_apply, eq]
    rfl

  have da : delta x w.a ^ 2 = 1 := delta_pow hn _ (by
    rw [hx, map_mul, w.at', show w.a _ = _ from apply_inclQbar E ⟨_,s.le w.pa⟩ u.val])
  have db : delta x w.b ^ 2 = w.i ^ 2 := by
    rw [w.i_sq, delta, div_pow, div_eq_iff (pow_ne_zero _ hn),
      ← map_pow, hx, map_mul, w.bt,
      show w.b _ = _ from apply_inclQbar E ⟨_,s.le w.pb⟩ u.val,
      mul_neg, neg_one_mul]
  have ba : w.b (delta x w.a) = delta x w.a := by
    rcases sq_eq_one_iff.mp da with h|h <;> simp [h]
  have ab : w.a (delta x w.b) = -delta x w.b := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp db with h|h <;> simp [h, w.ai]
  rw [delta_mul hn, delta_mul hn, ba, ab, mul_neg, mul_comm] at comm
  exact mul_ne_zero (div_ne_zero ((map_ne_zero w.a).mpr hn) hn)
    (div_ne_zero ((map_ne_zero w.b).mpr hn) hn) (neg_eq_self.mp comm.symm)

lemma nonsquare :
    ¬ IsSquare (-1 : E) ∧ ¬ IsSquare (2 : E) ∧ ¬ IsSquare (-2 : E) := by
  obtain ⟨w⟩ := signs s.good
  have ns (u : E) (x : qbar) (g : GQ) (hn : x ≠ 0) (pg : proj ρ g = 1)
      (neg : g x = -x) (sq : x^2 = inclQbar E u) : ¬ IsSquare u := by
    rintro ⟨z,rfl⟩
    rw [← pow_two, map_pow] at sq
    have gz : g (inclQbar E z) = _ := apply_inclQbar E ⟨_,s.le pg⟩ z
    have gx : g x = x := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h <;> simp [h,gz]
    exact hn (neg_eq_self.mp (neg.symm.trans gx))
  exact ⟨ns _ _ _ w.ine w.pa w.ai (by rw [w.i_sq, map_neg, map_one]),
    ns _ _ _ w.tne w.pb w.bt (by rw [w.t_sq, map_ofNat]),
    ns _ _ _ (mul_ne_zero w.ine w.tne) w.pb
      (by rw [map_mul, w.bi, w.bt, mul_neg])
      (by rw [mul_pow, w.i_sq, w.t_sq, neg_one_mul, map_neg, map_ofNat])⟩

open Matrix in
lemma imaginary : IsTotallyComplex E := by
  obtain ⟨H,adm,hH⟩ := s.gal
  have odd : ¬ 2 ∣ Nat.card H := adm.resolve_left (by decide)
  rw [totallyComplex_iff_archConj, hH]
  intro g hg
  rw [Subgroup.mem_comap] at hg
  let x : H := ⟨_,hg⟩
  have xsq : x^2 = 1 := Subtype.ext (by
    rw [sq]
    change (proj ρ).rangeRestrict (archConj g) * _ = _
    rw [← map_mul, archConj_mul_self, map_one]
    rfl)
  have hx : x = 1 := by_contra fun h => odd
    ((dvd_of_eq (orderOf_eq_prime xsq h).symm).trans (orderOf_dvd_natCard x))
  have e : proj ρ (archConj g) = 1 := congrArg (fun u : H => u.val.val) hx
  change ProjGenLinGroup.mk (ρ (archConj g)) = 1 at e
  rw [ProjGenLinGroup.mk_eq_one,
    GeneralLinearGroup.center_eq_range_scalar] at e
  obtain ⟨z,hz⟩ := e
  have one : z = 1 := (by decide : ∀ u : (ZMod 2)ˣ, u = 1) z
  rw [one, map_one, archConj, map_mul, map_mul, map_inv] at hz
  apply s.good.conj_ne_one
  simpa [mul_assoc] using congrArg (fun a => ρ g * a * (ρ g)⁻¹) hz.symm

end MixedTate

variable {p : Nat.Primes} {ρ : Res p} {E : IntermediateField ℚ ℂ} [NumberField E]

lemma descend {u : Eˣ} {x : qbar}
    (hn : x ≠ 0) (hx : x ^ p.val = inclQbar E u.val)
    (c : Correct p E x) :
    ∃ y ζ : Eˣ, IsOfFinOrder ζ ∧ ∃ i : ℕ, (i = 0 ∨ p.val = 2) ∧
      u.val = (ζ * y^p.val).val * (2 : E)^i := by
  obtain ⟨z,t,i,hi,ft,e,fix⟩ := c
  have zn : z ≠ 0 := by
    rintro rfl
    rw [zero_pow p.2.ne_zero] at e
    exact mul_ne_zero ft.isUnit.ne_zero (pow_ne_zero _ two_ne_zero) e.symm
  let y0 : E := ⟨_, (forall_GK_apply_eq_iff E).mp fix⟩
  have ny : y0 ≠ 0 := (map_ne_zero (inclQbar E)).mp (div_ne_zero hn zn)
  let y := Units.mk0 y0 ny
  let d := Units.mk0 (2 : E) two_ne_zero
  let ζ := u / d^i / y^p.val
  have eq : u = ζ * y^p.val * d^i := by simp [ζ]
  refine ⟨y,ζ,?_,i,hi,?_⟩
  case refine_2 => exact congrArg Units.val eq
  have zet : inclQbar E ζ.val = t := by
    rw [show ζ = _ from rfl, Units.val_div_eq_div_val, Units.val_div_eq_div_val]
    change inclQbar E ((u.val / 2^i) / y0 ^ p.val) = t
    rw [map_div₀, map_div₀, ← hx, map_pow, map_ofNat, map_pow,
        show inclQbar E y0 = x/z from rfl]
    rw [div_pow, e]
    field_simp [ft.isUnit.ne_zero]
  obtain ⟨n,hn',eq'⟩ := isOfFinOrder_iff_pow_eq_one.mp ft
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn',Units.ext ((inclQbar E).injective (by
    change inclQbar E (ζ.val ^ n) = inclQbar E 1
    rw [map_pow, zet, eq', map_one]))⟩

lemma sieveProperty (s : SieveData ρ E) : SieveProperty ρ E where
  detect u := by
    let R (Q : Finset Nat.Primes) := ∀ q ∈ Q, HasRoots u.val p.val q
    by_cases freq : ∃ᶠ Q in Enforce ρ, R Q
    · obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (inclQbar E u.val) p.2.pos
      have hn : x ≠ 0 := by
        rintro rfl
        exact ((map_ne_zero _).mpr u.ne_zero) (hx.symm.trans (zero_pow p.2.ne_zero))
      have pow : ∀ g ∈ GK E, g (x ^ p.val) = x ^ p.val :=
        fun g hg => by rw [hx]; exact apply_inclQbar E ⟨g,hg⟩ u.val
      obtain ⟨n,fix⟩ := s.finite_level freq hn hx
      exact Eventually.of_forall fun _ _ => descend hn hx (by
        by_cases hp : p.val = 2
        · obtain rfl : p = ⟨2, Nat.prime_two⟩ := Subtype.ext hp
          exact MixedTate.correct_two s hn pow fix
        · exact correct_odd (by omega : 0 < n+3) hp hn pow fix)
    · filter_upwards [not_frequently.mp freq] with Q h localroots
      exfalso
      apply h
      intro q hq v
      obtain ⟨y,hy⟩ := localroots q hq v
      exact ⟨y, congrArg Units.val hy⟩
  noFourth hp u := by
    obtain rfl : p = ⟨2, Nat.prime_two⟩ := Subtype.ext hp
    filter_upwards [not_frequently.mp (MixedTate.no_fourth s u)] with Q h localroots
    apply h
    intro q hq v
    obtain ⟨y,hy⟩ := localroots q hq v
    exact ⟨y, by rw [map_mul, map_pow, map_ofNat]; exact hy⟩
  imaginary hp := by
    obtain rfl : p = ⟨2, Nat.prime_two⟩ := Subtype.ext hp
    exact MixedTate.imaginary s
  nonsquare hp := by
    obtain rfl : p = ⟨2, Nat.prime_two⟩ := Subtype.ext hp
    exact MixedTate.nonsquare s

end Sieving

open Sieving in
public theorem Sieve.assemblyStep : Sieve := by
  intro p ρ good
  constructor
  · obtain ⟨g,_,_,probe,-⟩ := probe_pair good
    exact ⟨g, probe.test_of probe.cyc rfl, probe.cyc⟩
  · intro H adm E inst he
    exact sieveProperty ⟨good,H,adm,he⟩

end OAI.NumberTheory.Transcendence.Modularity.Def
