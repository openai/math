module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import OAI.NumberTheory.Transcendence.Modularity.EC.Cursor

/-!
# Orders of rational functions on an elliptic curve

We use Mathlib's function field and vanishing order; to streamline
divisor calculations we even write the group of nonzero rational
functions additively.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter

namespace OAI.NumberTheory.Transcendence.Modularity.EC

variable {k : Type} [Field k] (E : EC k)

/-- The function field (type synonym for control of type classes). -/
def K : Type := E.scheme.X.functionField

instance : Field E.K := inferInstanceAs (Field E.scheme.X.functionField)

instance : Algebra k E.K := RingHom.toAlgebra (E.stalkBase E.generic)

def η : (E.map (algebraMap k E.K)).Pt := E.stalkPt E.generic

instance (x : E.scheme.X) : Algebra (E.scheme.X.Os x) E.K :=
  inferInstanceAs (Algebra (E.scheme.X.presheaf.stalk x) E.scheme.X.functionField)

instance (x : E.scheme.X) : IsFractionRing (E.scheme.X.Os x) E.K :=
  inferInstanceAs (IsFractionRing (E.scheme.X.presheaf.stalk x) E.scheme.X.functionField)

lemma spec_K (x : E.scheme.X) :
    E.SpecTo _ (E.stalkPt x) _ E.η (algebraMap (E.scheme.X.Os x) E.K) := by
  rw [SpecTo, E.lift_stalkPt]
  refine Eq.trans ?_ (E.lift_stalkPt E.generic).symm
  exact Scheme.pt.ext (Scheme.SpecMap_stalkSpecializes_fromSpecStalk
    (Scheme.le_iff_specializes.mp (E.le_generic x)))


lemma atPt_η : E.atPt _ E.η = E.generic := E.atPt_stalkPt _

lemma spec_K_unique {R : Type} [CommRing R] {i : k →+* R} {y : (E.map i).Pt} {a b}
    (ha : E.SpecTo _ E.η i y a) (hb : E.SpecTo _ E.η i y b) : a = b :=
  E.spec_unique E.generic ha hb

lemma spec_K_self (a : E.scheme.X.Os E.generic) :
    algebraMap _ E.K a = a := by
  have h : algebraMap (E.scheme.X.Os E.generic) E.K = RingHom.id _ :=
    E.spec_K_unique (E.spec_K E.generic) ((E.lift _ E.η).map_id)
  exact RingHom.congr_fun h a


private lemma germ_frac {U : E.scheme.X.Opens} {x : E.scheme.X} (hx : x ∈ U)
    (s : Γ(E.scheme.X, U)) [Nonempty U] :
    algebraMap _ E.K (E.scheme.X.germOs U x hx s) = E.scheme.X.germToFunctionField U s :=
  E.scheme.X.algebraMap_germ_eq_germToFunctionField hx s


lemma const_of_global (g : E.K)
    (h : ∀ x : E.scheme.X, ∃ a : E.scheme.X.Os x, algebraMap _ E.K a = g) :
    ∃ c : k, algebraMap k E.K c = g := by
  choose a ha using h
  have hr : E.scheme.X.RegOn Set.univ a := by
    intro x _
    obtain ⟨U,hx,s,hs⟩ := E.scheme.X.exists_germOs_eq (a x)
    have : Nonempty U := ⟨⟨x,hx⟩⟩
    refine ⟨U,hx,s,fun y hy => IsFractionRing.injective _ E.K ?_⟩
    rw [ha, E.germ_frac hy, ← E.germ_frac hx, hs, ha]
  obtain ⟨s,hs⟩ := Scheme.RegOn.exists_section (U := ⊤) hr
  obtain ⟨f,hf⟩ := constant_into_sp (S := Γ(E.scheme.X, ⊤)) E.scheme.X.toSpecΓ
  refine ⟨Sp.pre f s, ?_⟩
  rw [← Sp.map_pre f] at hf
  have e := hs E.generic trivial
  erw [← Scheme.Hom.spCoord_toSpecΓ, hf, Scheme.Hom.spCoord_comp_map,
    Scheme.Hom.spCoord_apply, ← E.lift_stalkPt, E.π_lift, Sp.toRingHom_pt] at e
  exact Eq.trans e ((E.spec_K_self _).symm.trans (ha E.generic))


/-- Nonzero rational functions in additive notation. -/
abbrev FK := Additive E.Kˣ

variable {E}

namespace FK

def val (g : E.FK) : E.K := g.toMul.val

def mk (a : E.K) (ha : a ≠ 0) : E.FK := .ofMul (Units.mk0 a ha)


lemma ext {g g' : E.FK} (h : g.val = g'.val) : g = g' :=
  Additive.toMul.injective (Units.ext h)

lemma ne (g : E.FK) : g.val ≠ 0 := g.toMul.ne_zero

@[simp] lemma val_mk (a : E.K) (h : a ≠ 0) : (mk a h).val = a := rfl
@[simp] lemma val_zero : (0 : E.FK).val = 1 := rfl
@[simp] lemma val_add (g h : E.FK) : (g+h).val = g.val * h.val := rfl
@[simp] lemma val_neg (g : E.FK) : (-g).val = g.val⁻¹ := Units.val_inv_eq_inv_val _
@[simp] lemma val_sub (g h : E.FK) : (g-h).val = g.val / h.val := Units.val_div_eq_div_val ..
@[simp] lemma val_zsmul (n : ℤ) (g : E.FK) : (n • g).val = g.val ^ n := Units.val_zpow_eq_zpow_val ..
@[simp] lemma val_nsmul (n : ℕ) (g : E.FK) : (n • g).val = g.val ^ n := Units.val_pow_eq_pow_val ..

end FK



/-- Divisor as integer coefficients (we needn't track finite support). -/
def divisor : E.FK →+ E.Pt → ℤ :=
  AddMonoidHom.mk' (fun g P => Scheme.ord g.val P.center)
    (fun g h => funext fun _ => Scheme.ord_mul (f := g.val) (g := h.val) g.ne h.ne)

namespace Pt

variable (P : E.Pt)

lemma coheight : Order.coheight P.center = 1 := by
  have hm : IsMin P.center := by
    intro y hy
    obtain rfl : y = P.center := (Scheme.le_iff_specializes.mp hy).mem_closed P.closed_center rfl
    exact le_rfl
  simpa [Order.height_eq_zero.mpr hm] using E.height P.center

abbrev incK := algebraMap P.O E.K

lemma incK_injective : Function.Injective P.incK := IsFractionRing.injective ..

lemma divisor_eq {g : E.FK} {n : ℤ} :
    divisor g P = n ↔ Ring.ordFrac P.O g.val = WithZero.exp n :=
  Scheme.ord_eq_iff P.coheight (f := g.val) g.ne


def unit (a : P.Oˣ) : E.FK := .ofMul (Units.map P.incK a)

def uniform : E.FK :=
  .mk (P.incK P.param) ((map_ne_zero_iff P.incK P.incK_injective).mpr P.param_irr.ne_zero)

lemma divisor_uniform : divisor P.uniform P = 1 :=
  P.divisor_eq.mpr (Ring.ordFrac_irreducible P.param_irr)

lemma divisor_zero {g : E.FK} {a : P.O} (ha : IsUnit a) (h : P.incK a = g.val) :
    divisor g P = 0 := by
  rw [P.divisor_eq, ← h, Ring.ordFrac_of_isUnit ha, WithZero.exp_zero]

lemma divisor_unit (a) : divisor (P.unit a) P = 0 := P.divisor_zero a.isUnit rfl

lemma isUnit {g : E.FK} (hg : divisor g P = 0) :
    ∃ a, g = P.unit a := by
  rw [P.divisor_eq, WithZero.exp_zero] at hg
  change g.val ∈ MonoidHom.mker (Ring.ordFrac P.O) at hg
  rw [Ring.mker_ordFrac_eq_isUnitSubmonoid] at hg
  obtain ⟨a,⟨a,rfl⟩,h⟩ := hg
  exact ⟨_,FK.ext h.symm⟩

lemma expand (g : E.FK) :
    ∃ a, g = P.unit a + divisor g P • P.uniform := by
  simp only [← sub_eq_iff_eq_add]
  exact P.isUnit (by simp [P.divisor_uniform])

lemma regular {g : E.FK} (hg : 0 ≤ divisor g P) :
    ∃ a, P.incK a = g.val := by
  obtain ⟨a,h⟩ := P.expand g
  lift divisor g P to ℕ using hg with n
  rw [natCast_zsmul] at h
  exact ⟨a.val * P.param ^ n, by rw [_root_.map_mul, _root_.map_pow, h, FK.val_add, FK.val_nsmul]; rfl⟩

lemma divisor_associated {a b : P.O} (hab : Associated a b) {g h : E.FK}
    (hg : P.incK a = g.val) (hh : P.incK b = h.val) :
    divisor g P = divisor h P := by
  obtain ⟨u,rfl⟩ := hab
  have e : h = g + P.unit u := FK.ext (by rw [← hh, _root_.map_mul, FK.val_add, hg]; rfl)
  simp [e, P.divisor_unit]

lemma divisor_pow {a : P.O} {g : E.FK} (hg : P.incK a = g.val)
    {n : ℕ} (ha : Associated a (P.param ^ n)) : divisor g P = n :=
  (P.divisor_associated ha hg (h := n • P.uniform)
    (by rw [_root_.map_pow, FK.val_nsmul]; rfl)).trans (by simp [P.divisor_uniform])


lemma divisor_add {f g h : E.FK} (eq : h.val = f.val + g.val) :
    min (divisor f P) (divisor g P) ≤ divisor h P := by
  have : IsDiscreteValuationRing (E.scheme.X.presheaf.stalk P.center) :=
    inferInstanceAs (IsDiscreteValuationRing P.O)
  change _ ≤ Scheme.ord h.val P.center
  erw [eq]
  exact Scheme.ord_add (eq ▸ h.ne)

end Pt


def constant (E : EC k) : Additive kˣ →+ E.FK :=
  (Units.map (algebraMap k E.K)).toAdditive

lemma constant_injective : Function.Injective E.constant :=
  fun _ _ e => Additive.toMul.injective
    (Units.ext ((algebraMap k E.K).injective (congrArg FK.val e)))


lemma Pt.incK_inc (P : E.Pt) (a : k) : P.incK (P.inc a) = algebraMap k E.K a :=
  RingHom.congr_fun (E.spec_K P.center).base a

@[simp] lemma divisor_constant (a) : divisor (E.constant a) = 0 :=
  funext fun P => P.divisor_zero (a.toMul.isUnit.map P.inc) (P.incK_inc _)

lemma constant_of_divisor [IsAlgClosed k] {g : E.FK} (h : 0 ≤ divisor g) :
    ∃ a, g = E.constant a := by
  obtain ⟨c,hc⟩ := E.const_of_global g.val (by
    intro x
    obtain rfl|hx := eq_or_ne x E.generic
    · exact ⟨g.val, E.spec_K_self _⟩
    obtain ⟨P,rfl⟩ := exists_center x hx
    exact P.regular (h P))
  have ne : c ≠ 0 := fun e => g.ne (by rw [← hc, e, map_zero])
  exact ⟨.ofMul (Units.mk0 _ ne), FK.ext hc.symm⟩

lemma divisor_nonneg [IsAlgClosed k] {g : E.FK} (h : 0 ≤ divisor g) : divisor g = 0 := by
  obtain ⟨_,rfl⟩ := constant_of_divisor h
  simp


/-! ### Pullback and translation -/

variable {F : EC k}

def ofAlg (f : F.K →ₐ[k] E.K) : F.FK →+ E.FK :=
  (Units.map f).toAdditive

private lemma ofAlg_const (f : F.K →ₐ[k] E.K) (a) :
    ofAlg f (F.constant a) = E.constant a := FK.ext (f.commutes _)


private lemma divisor_ofAlg (f : F.K →ₐ[k] E.K) (P : E.Pt) (Q : F.Pt)
    (l : Q.O →+* P.O) (hl : ∀ a, P.incK (l a) = f (Q.incK a)) {n : ℕ}
    (hn : Associated (l Q.param) (P.param ^ n)) (g : F.FK) :
    divisor (ofAlg f g) P = divisor g Q * n := by
  obtain ⟨a,ha⟩ := Q.expand g
  have e : divisor (ofAlg f (Q.unit a)) P = 0 :=
    P.divisor_zero (a.isUnit.map l) (hl _)
  have e' : divisor (ofAlg f Q.uniform) P = n := P.divisor_pow (hl _) hn
  conv_lhs => rw [ha]
  simp [e, e']


namespace Hom

variable {f : E.Hom F} (hf : f ≠ 0)

def pullK (hf : f ≠ 0) : F.K →ₐ[k] E.K :=
  ⟨f.mor.hom.mapOs' _ _ (maps_generic hf),
   fun _ => RingHom.congr_fun (spec_stalk_map f _ _ (maps_generic hf)).base _⟩

def pull (hf : f ≠ 0) : F.FK →+ E.FK := ofAlg (pullK hf)

lemma pullK_spec :
    F.SpecTo _ F.η _ (f.act _ E.η) (pullK hf).toRingHom :=
  spec_stalk_map f _ _ (maps_generic hf)


@[simp] lemma pull_const (a) : pull hf (F.constant a) = E.constant a :=
  ofAlg_const ..

lemma divisor_pull (g : F.FK) (P : E.Pt) :
    divisor (pull hf g) P = divisor g (f.pt P) * f.ram :=
  divisor_ofAlg _ _ _ (f.localPull P)
    (RingHom.congr_fun (F.spec_unique _
      ((spec_stalk_map f _ _ (f.mor_center P)).trans ((E.spec_K P.center).act f))
      ((F.spec_K _).trans (pullK_spec hf))))
    (pull_ram hf P) _

end Hom


section

variable [IsAlgClosed k] (P : E.Pt)

lemma η_add_center :
    E.atPt _ (E.η + P.map _) = E.generic := by
  by_contra h
  obtain ⟨Q,hQ⟩ := exists_center _ h
  apply (Q - P).ne_generic
  rw [← E.atPt_η, eq_comm, Pt.center_iff, Pt.map_sub, sub_sub_eq_add_sub]
  exact (Q.center_iff ..).mp hQ.symm

def tauK : E.K →ₐ[k] E.K :=
  ⟨(E.lift _ _).evalOs' E.generic (η_add_center P),
   fun _ => RingHom.congr_fun (E.spec_stalk _ (η_add_center P)).base _⟩

lemma tauK_spec : E.SpecTo _ E.η _ (E.η + P.map _) (tauK P).toRingHom :=
  E.spec_stalk _ (η_add_center P)

def τ : E.FK →+ E.FK := ofAlg (tauK P)


@[simp] lemma τ_const (a) : τ P (E.constant a) = E.constant a := ofAlg_const ..

@[simp] lemma τ_zero (g : E.FK) : τ 0 g = g := by
  have h := tauK_spec (0 : E.Pt)
  rw [Pt.map_zero, add_zero] at h
  exact FK.ext (RingHom.congr_fun (E.spec_K_unique h (b := RingHom.id _) (Scheme.pt.map_id _)) _)

lemma τ_add (Q : E.Pt) (g : E.FK) : τ (P+Q) g = τ P (τ Q g) := by
  have h := tauK_spec (P+Q)
  rw [Pt.map_add, ← add_assoc] at h
  exact FK.ext (RingHom.congr_fun (E.spec_K_unique h
    ((tauK_spec Q).trans ((tauK_spec P).add (.const Q (tauK_spec P).base)))) _)

lemma τ_pull {f : E.Hom F} (hf : f ≠ 0) (g : F.FK) :
    τ P (Hom.pull hf g) = Hom.pull hf (τ (f.pt P) g) := by
  have h := (Hom.pullK_spec hf).trans ((tauK_spec P).act f)
  rw [map_add, ← f.map_pt] at h
  exact FK.ext (RingHom.congr_fun (F.spec_K_unique h
    ((tauK_spec (f.pt P)).trans ((Hom.pullK_spec hf).add (.const _ (Hom.pullK_spec hf).base)))) _)


private lemma local_τ (Q : E.Pt) :
    ∃ l : (Q+P).O →+* Q.O, (∀ a, Q.incK (l a) = tauK P ((Q+P).incK a)) ∧
      (∀ a, Q.reduce (l a) = (Q+P).reduce a) ∧ l (Q+P).param = Q.param := by
  have hc : E.atPt _ (Q.localPt + P.map _) = (Q+P).center := by
    rw [Pt.center_iff, Pt.map_add, add_sub_add_right_eq_sub]
    exact Q.delta_na
  have hl := E.spec_stalk _ hc
  refine ⟨_,RingHom.congr_fun (E.spec_unique _
    (hl.trans ((E.spec_K Q.center).add (.const P (E.spec_K _).base)))
    ((E.spec_K _).trans (tauK_spec P))),?_,?_⟩
  · have e := hl.trans (Q.spec_reduce.add (.const P Q.spec_reduce.base))
    rw [Pt.map_id] at e
    exact RingHom.congr_fun (E.spec_unique _ e (Q+P).spec_reduce)
  · have e := (Q+P).delta_spec hl
    rw [Pt.map_add, add_sub_add_right_eq_sub] at e
    exact e.t (Q+P).delta_y

@[simp] lemma divisor_τ (g : E.FK) (Q : E.Pt) :
    divisor (τ P g) Q = divisor g (Q+P) := by
  obtain ⟨l,hl,-,he⟩ := local_τ P Q
  simpa [τ] using divisor_ofAlg (tauK P) Q _ l hl (n := 1) (by rw [he,pow_one]) g

end


/-! ### Values -/

lemma unit_cofinite (g : E.FK) :
    ∀ᶠ P : E.Pt in cofinite, ∃ a : P.Oˣ, P.incK a = g.val := by
  obtain ⟨U,-,s,hU,hs,u,hu⟩ := exists_isUnit_germ_eq E.scheme.X g.val g.ne
  subst s
  have h : ∀ᶠ P : E.Pt in cofinite, P.center ∈ U := by
    have : (↑U : Set E.scheme.X)ᶜ.Finite :=
      finite_of_closed U.isOpen.isClosed_compl (not_not.mpr
        ((Scheme.le_iff_specializes.mp (E.le_generic hU.some.val)).mem_open U.isOpen hU.some.property))
    exact this.preimage Pt.center_injective.injOn
  filter_upwards [h] with P hP
  exact ⟨Units.map (E.scheme.X.germOs U P.center hP).toMonoidHom u, (E.germ_frac hP _).trans hs⟩


def Values (g : E.FK) (v : E.Pt → k) : Prop :=
  ∀ᶠ P : E.Pt in cofinite, ∃ a, P.incK a = g.val ∧ P.reduce a = v P

namespace Values

variable {g g' : E.FK} {v v' : E.Pt → k}

lemma unique (h : Values g v) (h' : Values g v') :
    ∀ᶠ P in cofinite, v P = v' P := by
  filter_upwards [h,h'] with P ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
  rw [← ha', ← hb', P.incK_injective (ha.trans hb.symm)]

lemma const (a) : Values (E.constant a) (fun _ => a.toMul.val) :=
  Eventually.of_forall fun P => ⟨_,P.incK_inc _,RingHom.congr_fun P.spec_reduce.base _⟩

lemma zero : Values (0 : E.FK) (fun _ => 1) := (map_zero E.constant) ▸ const 0

lemma add (h : Values g v) (h' : Values g' v') : Values (g+g') (fun P => v P * v' P) := by
  filter_upwards [h,h'] with P ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
  exact ⟨a*b, by simp [ha,hb], by simp [ha',hb']⟩


lemma neg (h : Values g v) : Values (-g) (fun P => (v P)⁻¹) := by
  filter_upwards [h,unit_cofinite g] with P ⟨a,ha,ha'⟩ ⟨b,hb⟩
  obtain rfl := P.incK_injective (ha.trans hb.symm)
  exact ⟨(b⁻¹).val, by simp [hb], by simp [ha']⟩

lemma sub (h : Values g v) (h' : Values g' v') : Values (g-g') (fun P => v P / v' P) := by
  simpa [sub_eq_add_neg, div_eq_mul_inv] using h.add h'.neg

lemma translate [IsAlgClosed k] (h : Values g v) (P : E.Pt) :
    Values (τ P g) (fun Q => v (Q+P)) := by
  filter_upwards [(add_left_injective P).tendsto_cofinite.eventually h] with Q ⟨a,ha,ha'⟩
  obtain ⟨l,hl,hr,-⟩ := local_τ P Q
  exact ⟨l a, by rw [hl,ha]; rfl, (hr _).trans ha'⟩

end Values

end OAI.NumberTheory.Transcendence.Modularity.EC
