module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Basic
public import OAI.NumberTheory.Transcendence.Deep.Tray.PLRing
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Residue log ring

`T.red : T.src.Hom T.res` reduces modulo the PD ideal J.
It's surjective and strict, with a cancellative associated log structure
on `T.res`. `T.resLift` gives the universal property.

Other views:

* `T.quotEquiv`: identifies residue with the usual ideal quotient.
* `T.redTotal`: residue is also the total ring modulo F 1.
* `T.twist`, `T.ratio`: identify ratios of logs agreeing residually
  with elements of J. `T.shift` modifies a coordinate (either a ring or
  a log element) by a J-element. These work even when J isn't nil.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tray

open Function
variable {T S : Tray} {P : PLRing}

public section
section
variable (T)

-- Also canonicalize these abbreviations when reducing projections.
@[simp] lemma src_M : T.src.M = T.log.M := rfl
@[simp] lemma src_α : T.src.α = T.log.α := rfl

/-- Residue log ring. -/
def res : PLRing := (T.log.push (Ideal.Quotient.mk T.J)).assoc.bundle

/-- Reduction. Surjective on both ring and logs. -/
def red : T.src.Hom T.res :=
  ⟨Ideal.Quotient.mk T.J,
   (T.log.push _).toAssoc.comp (T.log.pushHom _)⟩

-- Convenient components; also help index simp rules to match with
-- or without projection reduction on `T.src`.
abbrev red0 : (no_index T.deg0) →+* T.res.A := T.red.ring
abbrev redM : (no_index T.log.M) →* T.res.M := T.red.map

lemma res_isLog : T.res.log.IsLog := (T.log.push _).assoc_isLog

instance res_cancel : IsCancelMul T.res.M := by
  unfold res
  infer_instance

lemma red_strict : T.red.log.IsStrict :=
  .comp (Prelog.toAssoc_strict _) (Prelog.pushHom_strict _ _)

lemma red_ring_surjective : Surjective T.red0 :=
  Ideal.Quotient.mk_surjective

lemma red_zero {x : T.deg0} : T.red0 x = 0 ↔ x ∈ T.J :=
  Ideal.Quotient.eq_zero_iff_mem

lemma ker_red : RingHom.ker T.red0 = T.J :=
  Ideal.ext fun _ => T.red_zero

lemma red_eq {x y : T.deg0} : T.red0 x = T.red0 y ↔ x - y ∈ T.J := by
  rw [← sub_eq_zero, ← map_sub, red_zero]

lemma red_ring_isUnit (x : T.deg0) : IsUnit (T.red0 x) → IsUnit x := by
  intro h
  obtain ⟨y, hy⟩ := T.red_ring_surjective (h.unit⁻¹).val
  apply isUnit_of_mul_isUnit_left (y := y)
  apply T.unitOK.unit_one
  exact T.red_eq.mp (by rw [map_mul, hy, map_one, h.mul_val_inv])

@[simp] lemma isUnit_red_ring (x : T.deg0) : IsUnit (T.red0 x) ↔ IsUnit x :=
  ⟨T.red_ring_isUnit x, fun h => h.map T.red0⟩

lemma red_map_surjective : Surjective T.redM :=
  PLRing.Hom.map_surjective_of_local T.isLog T.res_isLog
    T.red_strict T.red_ring_surjective T.red_ring_isUnit

lemma red_term_surjective : Surjective T.red.term :=
  PLRing.Hom.term_surjective.mpr ⟨T.red_ring_surjective, T.red_map_surjective⟩

@[simp] lemma isUnit_red_map (m : T.log.M) : IsUnit (T.redM m) ↔ IsUnit m := by
  rw [← T.res_isLog.isUnit_iff, T.red.comm, T.isUnit_red_ring]
  exact T.isLog.isUnit_iff

lemma res_ext {f g : T.res.Hom P} (e : f.comp T.red = g.comp T.red) : f = g :=
  PLRing.Hom.cancel_right T.red_ring_surjective T.red_map_surjective e

lemma red_isIso (h : T.J = ⊥) : T.red.IsIso :=
  .of_strict T.isLog T.res_isLog T.red_strict
    ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (T.ker_red.trans h),
     T.red_ring_surjective⟩

lemma red_isThick_of_nil (h : ∀ x ∈ T.J, IsNilpotent x) :
    T.red.IsThick where
  tlog := T.isLog
  slog := T.res_isLog
  cancel := T.cancel
  strict := T.red_strict
  surj := T.red_ring_surjective
  nil _ hx := h _ (T.red_zero.mp hx)

lemma red_isThick {L} (ha : T.At L) (hs : T.Safe L) :
    T.red.IsThick :=
  T.red_isThick_of_nil fun _ => hs.nil ha

/-- Identify residue with ideal quotient. -/
def quotEquiv : (T.deg0 ⧸ T.J) ≃+* T.res.A := RingEquiv.refl _

@[simp] lemma quotEquiv_mk (x : T.deg0) :
    T.quotEquiv (Ideal.Quotient.mk T.J x) = T.red0 x := by
  unfold quotEquiv red0 red
  rfl

@[simp] lemma quotEquiv_symm_red (x : T.deg0) :
    T.quotEquiv.symm (T.red0 x) = Ideal.Quotient.mk T.J x := by
  rw [← quotEquiv_mk, RingEquiv.symm_apply_apply]

section
variable {R : Type*} [Semiring R]
    (f : T.deg0 →+* R) (hf : ∀ x ∈ T.J, f x = 0)

/-- Lift out of the residue ring. -/
def resRingLift (hf : ∀ x ∈ T.J, f x = 0) : T.res.A →+* R :=
  Ideal.Quotient.lift T.J f hf

@[simp] lemma resRingLift_red (x) : T.resRingLift f hf (T.red0 x) = f x :=
  Ideal.Quotient.lift_mk T.J f hf

end
section
variable (hp : P.log.IsLog) (f : T.src.Hom P) (hf : ∀ x ∈ T.J, f.ring x = 0)

/-- Universal property of residue log ring. -/
def resLift (hf : ∀ x ∈ T.J, f.ring x = 0) : T.res.Hom P :=
  PLRing.Hom.desc T.red_strict hp f (T.resRingLift f.ring hf)
    (RingHom.ext (T.resRingLift_red f.ring hf))

@[simp] lemma resLift_red : (T.resLift hp f hf).comp T.red = f :=
  PLRing.Hom.desc_comp ..

@[simp] lemma resLift_red_ring (x) :
    (T.resLift hp f hf).ring (T.red0 x) = f.ring x :=
  PLRing.Hom.congr_ring (T.resLift_red hp f hf) x

@[simp] lemma resLift_red_map (m) :
    (T.resLift hp f hf).map (T.redM m) = f.map m :=
  PLRing.Hom.congr_map (T.resLift_red hp f hf) m

@[simp] lemma resLift_red_term (z) :
    (T.resLift hp f hf).term (T.red.term z) = f.term z := by
  rw [← PLRing.Hom.comp_term, resLift_red]

end

/-- Criterion identifying another model of residue. -/
lemma res_isIso (hp : P.log.IsLog) {g : T.res.Hom P} {f : T.src.Hom P}
    (e : g.comp T.red = f) (hs : f.log.IsStrict) (ho : Surjective f.ring)
    (hk : ∀ x, f.ring x = 0 → x ∈ T.J) :
    g.IsIso := by
  subst f
  refine .of_strict T.res_isLog hp (.of_comp hs T.red_strict)
    ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (le_bot_iff.mp ?_),
     Surjective.of_comp (g := T.red0) ho⟩
  intro x hx
  obtain ⟨y, rfl⟩ := T.red_ring_surjective x
  exact Ideal.mem_bot.mpr (T.red_zero.mpr (hk y hx))

end

/-! ## Functoriality -/

namespace Hom

/-- Residue map. -/
def res (φ : T.Hom S) : T.res.Hom S.res :=
  T.resLift S.res_isLog (S.red.comp φ.src) fun _ hx =>
    S.red_zero.mpr (φ.map_J hx)

lemma res_red (φ : T.Hom S) : φ.res.comp T.red = S.red.comp φ.src :=
  T.resLift_red ..

@[simp] lemma res_red_ring (φ : T.Hom S) (x : T.deg0) :
    φ.res.ring (T.red0 x) = S.red0 (φ.f0 x) :=
  PLRing.Hom.congr_ring φ.res_red x

@[simp] lemma res_red_map (φ : T.Hom S) (m : T.log.M) :
    φ.res.map (T.redM m) = S.redM (φ.map m) :=
  PLRing.Hom.congr_map φ.res_red m

@[simp] lemma res_red_term (φ : T.Hom S) (z : T.src.Term) :
    φ.res.term (T.red.term z) = S.red.term (φ.src.term z) :=
  PLRing.Hom.comp_eq φ.res_red z

@[simp] lemma id_res : (id T).res = .id T.res :=
  T.res_ext (id T).res_red

@[simp] lemma comp_res {A : Tray} (ψ : S.Hom A) (φ : T.Hom S) :
    (ψ.comp φ).res = ψ.res.comp φ.res := by
  apply T.res_ext
  rw [res_red, comp_src, PLRing.Hom.comp_assoc, res_red, ← PLRing.Hom.comp_assoc ψ.res,
      res_red, PLRing.Hom.comp_assoc]

lemma IsIso.res {φ : T.Hom S} (h : φ.IsIso) : φ.res.IsIso :=
  PLRing.Hom.isIso (g := (φ.symm h).res) (by rw [← comp_res, symm_comp, id_res])
    (by rw [← comp_res, comp_symm, id_res])

lemma IsIso.src {φ : T.Hom S} (h : φ.IsIso) : φ.src.IsIso :=
  ⟨h.f0_bijective, h.map_bijective⟩

lemma res_strict {φ : T.Hom S} (h : φ.log.IsStrict) : φ.res.log.IsStrict := by
  have k : (S.red.comp φ.src).log.IsStrict := .comp S.red_strict h
  rw [← φ.res_red] at k
  exact .of_comp k T.red_strict

lemma res_ring_injective_iff {φ : T.Hom S} :
    Injective φ.res.ring ↔ ∀ x, φ.f0 x ∈ S.J → x ∈ T.J := by
  refine ⟨fun h x hx => T.red_zero.mp (h (by rw [res_red_ring, map_zero, red_zero]; exact hx)),
    fun h => (RingHom.injective_iff_ker_eq_bot _).mpr (le_bot_iff.mp ?_)⟩
  intro x hx
  obtain ⟨y, rfl⟩ := T.red_ring_surjective x
  rw [Ideal.mem_bot, red_zero]
  rw [RingHom.mem_ker, res_red_ring, red_zero] at hx
  exact h y hx

lemma res_ring_surjective {φ : T.Hom S} (h : Surjective φ.f0) :
    Surjective φ.res.ring := by
  intro x
  obtain ⟨y, rfl⟩ := S.red_ring_surjective x
  obtain ⟨y, rfl⟩ := h y
  exact ⟨_, φ.res_red_ring y⟩

lemma res_map_surjective {φ : T.Hom S} (h : Surjective φ.map) :
    Surjective φ.res.map := by
  intro m
  obtain ⟨n, rfl⟩ := S.red_map_surjective m
  obtain ⟨n, rfl⟩ := h n
  exact ⟨_, φ.res_red_map n⟩

end Hom

/-! ## Residue as total ring quotient -/

section
variable (T)

lemma quot_incl0_bijective : Bijective (T.F 1).quot.incl0 := by
  refine ⟨GA.Piece.val_injective, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := (T.F 1).π_onto.surjective x
  obtain ⟨a, ha⟩ := T.shadow x
  exact ⟨(T.F 1).π.f0 a, ((T.F 1).π_eq.mpr ha).symm⟩

def quotTotalEquiv : T.res.A ≃+* (T.F 1).quot :=
  (T.quotEquiv.symm.trans (T.F 1).quotDeg0Equiv).trans
    (RingEquiv.ofBijective _ T.quot_incl0_bijective)

@[simp] lemma quotTotalEquiv_red (a : T.deg0) :
    T.quotTotalEquiv (T.red0 a) = (T.F 1).π.f a := by
  simp [quotTotalEquiv]

/-- Reduction of the total ring. -/
def redTotal : T →+* T.res.A :=
  T.quotTotalEquiv.symm.toRingHom.comp (T.F 1).π.f

@[simp] lemma quotTotalEquiv_redTotal (x : T) :
    T.quotTotalEquiv (T.redTotal x) = (T.F 1).π.f x :=
  T.quotTotalEquiv.apply_symm_apply _

@[simp] lemma redTotal_deg0 (a : T.deg0) : T.redTotal a = T.red0 a :=
  T.quotTotalEquiv.injective (by simp only [quotTotalEquiv_redTotal, quotTotalEquiv_red])

lemma redTotal_zero {x : T} : T.redTotal x = 0 ↔ x ∈ T.F 1 := by
  rw [← T.quotTotalEquiv.injective.eq_iff, quotTotalEquiv_redTotal, map_zero]
  exact (T.F 1).π_zero

lemma redTotal_eq {x y : T} : T.redTotal x = T.redTotal y ↔ x - y ∈ T.F 1 := by
  rw [← sub_eq_zero, ← map_sub, redTotal_zero]

lemma redTotal_surjective : Surjective T.redTotal := by
  intro x
  obtain ⟨a, rfl⟩ := T.red_ring_surjective x
  exact ⟨_, T.redTotal_deg0 a⟩

@[simp] lemma redTotal_sign (x : T) : T.redTotal (T.sign x) = T.redTotal x :=
  T.redTotal_eq.mpr (T.sign_shadow x)

@[simp] lemma redTotal_d (x : T) : T.redTotal (T.d x) = 0 :=
  T.redTotal_zero.mpr (T.d_mem_F_one x)

lemma redTotal_deg {i : ℤ} (hi : i ≠ 0) {x : T} (hx : x ∈ T.deg i) : T.redTotal x = 0 :=
  T.redTotal_zero.mpr (T.deg_F_one hi hx)

end

lemma Hom.res_redTotal (φ : T.Hom S) (x : T) :
    φ.res.ring (T.redTotal x) = S.redTotal (φ.f x) := by
  obtain ⟨a, ha⟩ := T.shadow x
  rw [T.redTotal_eq.mpr ha, redTotal_deg0, res_red_ring, ← redTotal_deg0]
  exact (S.redTotal_eq.mpr (show φ.f x - φ.f a ∈ _ by
    rw [← map_sub]; exact φ.map_F ha)).symm

/-! ## Twists, ratios, shifts -/

namespace Frame.Hom
variable {A B C : Frame}

/-- Map on PD ideals. -/
@[expose] def j (φ : A.Hom B) : A.J →+ B.J where
  toFun x := ⟨φ.f0 x, φ.map_J x.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

@[simp] lemma coe_j (φ : A.Hom B) (x : A.J) : (φ.j x : B.deg0) = φ.f0 x := rfl

@[simp] lemma id_j : (id A).j = AddMonoidHom.id _ := rfl

@[simp] lemma comp_j (ψ : B.Hom C) (φ : A.Hom B) :
    (ψ.comp φ).j = ψ.j.comp φ.j := rfl

end Frame.Hom

lemma Hom.congr_j {φ ψ : T.Hom S} (h : φ = ψ) (x : T.J) :
    φ.j x = ψ.j x := h ▸ rfl

section
variable (T)

@[simp] lemma red_coe_J (x : T.J) : T.red0 x = 0 := T.red_zero.mpr x.property

/-- Log structure unit corresponding to 1+δ. -/
def twist (δ : T.J) : T.log.M :=
  T.isLog.unit (T.unitOK δ.property).unit

@[simp] lemma α_twist (δ : T.J) : T.log.α (T.twist δ) = 1 + δ :=
  T.isLog.α_unit (T.unitOK δ.property).unit

lemma eq_twist {m : T.log.M} {δ : T.J} (h : T.log.α m = 1 + δ) :
    m = T.twist δ :=
  T.isLog.eq_unit (u := (T.unitOK δ.property).unit) h

@[simp] lemma twist_zero : T.twist 0 = 1 := (T.eq_twist (by simp)).symm

lemma twist_injective : Injective T.twist := by
  intro δ ε e
  apply Subtype.ext
  simpa using congrArg T.log.α e

@[simp] lemma twist_inj {δ ε} : T.twist δ = T.twist ε ↔ δ = ε :=
  T.twist_injective.eq_iff

@[simp] lemma twist_eq_one (δ) : T.twist δ = 1 ↔ δ = 0 := by
  rw [← twist_zero, twist_inj]

@[simp] lemma red_twist (δ : T.J) : T.redM (T.twist δ) = 1 := by
  symm
  apply T.res_isLog.inj (by simp)
  rw [T.red.comm, α_twist, map_add, red_coe_J]
  simp

lemma red_eq_iff_twist {m n : T.log.M} :
    T.redM m = T.redM n ↔ ∃ δ, m = n * T.twist δ := by
  refine ⟨fun h => ?_, by rintro ⟨δ, rfl⟩; simp⟩
  obtain ⟨u, rfl, hu⟩ :=
    (PLRing.Hom.unit_ratio T.isLog T.res_isLog T.red_strict T.red_ring_isUnit).mp h
  refine ⟨⟨(u : T.deg0) - 1, T.red_eq.mp (by rw [map_one]; exact hu)⟩,
    congrArg (n * ·) (T.eq_twist ?_)⟩
  simp

/-- Ratio-minus-one of two log elements with equal reduction. -/
def ratio {m n : T.log.M} (h : T.redM m = T.redM n) : T.J :=
  (T.red_eq_iff_twist.mp h).choose

lemma ratio_spec {m n : T.log.M} (h : T.redM m = T.redM n) :
    m = n * T.twist (T.ratio h) :=
  (T.red_eq_iff_twist.mp h).choose_spec

lemma ratio_eq_iff {m n : T.log.M} (h : T.redM m = T.redM n) (δ) :
    T.ratio h = δ ↔ m = n * T.twist δ :=
  ⟨fun e => e ▸ T.ratio_spec h,
    fun e => T.twist_injective (mul_left_cancel ((T.ratio_spec h).symm.trans e))⟩

@[simp] lemma ratio_zero {m n : T.log.M} (h : T.redM m = T.redM n) :
    T.ratio h = 0 ↔ m = n := by simp [ratio_eq_iff]

@[simp] lemma ratio_refl (m : T.log.M) : T.ratio (m := m) rfl = 0 :=
  (T.ratio_zero _).mpr rfl

@[simp] lemma ratio_twist (n : T.log.M) (δ : T.J) :
    T.ratio (m := n * T.twist δ) (n := n) (by simp) = δ :=
  (T.ratio_eq_iff _ _).mpr rfl

/-- Shift a coordinate by a J-element. -/
def shift (z : T.src.Term) (δ : T.J) : T.src.Term :=
  z.map (· + (δ : T.deg0)) (· * T.twist δ)

@[simp] lemma shift_inl (x : T.deg0) (δ) :
    T.shift (@Sum.inl (no_index _) (no_index _) x) δ = .inl (x + δ) := by unfold shift; rfl

@[simp] lemma shift_inr (m : T.log.M) (δ) :
    T.shift (@Sum.inr (no_index _) (no_index _) m) δ = .inr (m * T.twist δ) := by unfold shift; rfl

@[simp] lemma shift_zero (z : T.src.Term) : T.shift z 0 = z := by
  cases z <;> simp

-- Help `simp` match even after projection reduction `T.src.A` ↦ `T.deg0`.
@[simp] lemma src_term_inl (f : T.src.Hom P) (x : T.deg0) :
    f.term (@Sum.inl (no_index _) (no_index _) x) = .inl (f.ring x) :=
  f.term_inl x

@[simp] lemma src_term_inr (f : T.src.Hom P) (m : T.log.M) :
    f.term (@Sum.inr (no_index _) (no_index _) m) = .inr (f.map m) :=
  f.term_inr m

@[simp] lemma red_shift (z : T.src.Term) (δ) :
    T.red.term (T.shift z δ) = T.red.term z := by
  cases z <;> simp

lemma shift_injective (z : T.src.Term) : Injective (T.shift z) := by
  intro δ ε e
  cases z with
  | inl =>
    rw [shift_inl, shift_inl] at e
    exact Subtype.ext (add_left_cancel (Sum.inl.inj e))
  | inr =>
    rw [shift_inr, shift_inr] at e
    exact T.twist_injective (mul_left_cancel (Sum.inr.inj e))

lemma exists_shift {z y : T.src.Term} (h : T.red.term z = T.red.term y) :
    ∃ δ, z = T.shift y δ := by
  cases z <;> cases y <;> simp at h
  · rename_i a b
    exact ⟨⟨_, T.red_eq.mp h⟩, by simp⟩
  · exact ⟨T.ratio h, (T.shift_inr ..).trans (congrArg Sum.inr (T.ratio_spec h).symm) |>.symm⟩

/-- J-element giving one lift from another. -/
def delta {z y : T.src.Term} (h : T.red.term z = T.red.term y) : T.J :=
  (T.exists_shift h).choose

lemma delta_spec {z y : T.src.Term} (h : T.red.term z = T.red.term y) :
    z = T.shift y (T.delta h) :=
  (T.exists_shift h).choose_spec

lemma delta_eq_iff {z y : T.src.Term} (h : T.red.term z = T.red.term y) (δ) :
    T.delta h = δ ↔ z = T.shift y δ :=
  ⟨fun e => e ▸ T.delta_spec h, fun e => T.shift_injective y ((T.delta_spec h).symm.trans e)⟩

@[simp] lemma delta_zero {z y : T.src.Term} (h : T.red.term z = T.red.term y) :
    T.delta h = 0 ↔ z = y := by simp [delta_eq_iff]

@[simp] lemma delta_shift (y : T.src.Term) (δ) :
    T.delta (T.red_shift y δ) = δ := (T.delta_eq_iff ..).mpr rfl

/-- Agreement with the thickening twist operation. -/
lemma twist_thick (h : T.red.IsThick) (δ : T.J) :
    h.twist ⟨δ.1, T.red_zero.mpr δ.2⟩ = T.twist δ :=
  T.eq_twist (h.α_twist _)

lemma shift_thick (h : T.red.IsThick) (y : T.src.Term) (δ : T.J) :
    h.shift y ⟨δ.1, T.red_zero.mpr δ.2⟩ = T.shift y δ := by
  cases y with
  | inl => rw [h.shift_inl, shift_inl]
  | inr => rw [h.shift_inr, shift_inr, twist_thick]

end

namespace Hom
variable (φ : T.Hom S)

lemma map_red_eq {m n} (h : T.redM m = T.redM n) :
    S.redM (φ.map m) = S.redM (φ.map n) := by
  rw [← res_red_map, h, res_red_map]

lemma term_red_eq {z y} (h : T.red.term z = T.red.term y) :
    S.red.term (φ.src.term z) = S.red.term (φ.src.term y) := by
  rw [← res_red_term, h, res_red_term]

@[simp] lemma map_twist (δ : T.J) : φ.map (T.twist δ) = S.twist (φ.j δ) :=
  S.eq_twist (by simp)

lemma map_ratio {m n} (h : T.redM m = T.redM n) :
    φ.j (T.ratio h) = S.ratio (φ.map_red_eq h) := by
  symm
  rw [ratio_eq_iff, ← map_twist, ← map_mul]
  exact congrArg φ.map (T.ratio_spec h)

@[simp] lemma map_shift (y : T.src.Term) (δ : T.J) :
    φ.src.term (T.shift y δ) = S.shift (φ.src.term y) (φ.j δ) := by
  cases y <;> simp

lemma map_delta {z y} (h : T.red.term z = T.red.term y) :
    φ.j (T.delta h) = S.delta (φ.term_red_eq h) := by
  symm
  rw [delta_eq_iff, ← map_shift]
  exact congrArg φ.src.term (T.delta_spec h)

variable {φ}

/-- If J maps injectively, then on each fiber of reduction the map on
terms (ring and monoid elements) is injective. -/
lemma term_inj (hj : Injective φ.j) {z y}
    (h : T.red.term z = T.red.term y) (e : φ.src.term z = φ.src.term y) : z = y := by
  rw [← delta_zero _ h, ← hj.eq_iff, map_zero, map_delta, delta_zero]
  exact e

/-- If J maps surjectively, the maps on terms in reduction fibers are surjective. -/
lemma term_surj (hj : Surjective φ.j) {x z}
    (h : S.red.term z = φ.res.term x) :
    ∃ y, T.red.term y = x ∧ φ.src.term y = z := by
  obtain ⟨y, rfl⟩ := T.red_term_surjective x
  rw [res_red_term] at h
  obtain ⟨δ, hδ⟩ := hj (S.delta h)
  exact ⟨T.shift y δ, T.red_shift y δ, by rw [map_shift, hδ]; exact (S.delta_spec h).symm⟩

lemma term_injective (hj : Injective φ.j) (hr : Injective φ.res.term) :
    Injective φ.src.term :=
  fun _ _ e => term_inj hj (hr (by simp [e])) e

lemma term_surjective (hj : Surjective φ.j) (hr : Surjective φ.res.term) :
    Surjective φ.src.term := by
  intro z
  obtain ⟨x, hx⟩ := hr (S.red.term z)
  obtain ⟨y, -, hy⟩ := term_surj hj hx.symm
  exact ⟨y, hy⟩

lemma src_isIso (hj : Bijective φ.j) (hr : φ.res.IsIso) : φ.src.IsIso :=
  PLRing.Hom.term_bijective_iff.mp
    ⟨term_injective hj.1 hr.term_bijective.1, term_surjective hj.2 hr.term_bijective.2⟩

end Hom

namespace Frame.Hom
variable {A B : Frame} {φ : A.Hom B}

lemma j_injective (h : Injective φ.f0) : Injective φ.j :=
  fun _ _ e => Subtype.ext (h (congrArg Subtype.val e))

lemma IsoFrame.j_bijective (h : φ.IsoFrame) : Bijective φ.j := by
  refine ⟨j_injective h.f0_bijective.injective, fun y => ?_⟩
  obtain ⟨x, hx⟩ := h.f0_bijective.surjective y
  exact ⟨⟨x, h.mem_J_iff.mp (hx ▸ y.property)⟩, Subtype.ext hx⟩

end Frame.Hom

lemma Hom.isIso_of_res {φ : T.Hom S} (h : φ.IsoFrame) (hr : φ.res.IsIso) : φ.IsIso :=
  ⟨h, (Hom.src_isIso h.j_bijective hr).map_bijective⟩

end
end OAI.NumberTheory.Transcendence.Tray
