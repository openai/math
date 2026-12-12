module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormFun
public import OAI.NumberTheory.Transcendence.Deep.CDGA.Cx

/-! # The complex of smooth forms

Each term is the piece of the appropriate degree in the same ambient
space `Form X U`. Use `Form.val` to do calculations in that space,
avoiding dependent rewrites. For cohomology classes use
`Form.cls i α` (automatically projects to degree i; assumes α closed
for correctness).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

namespace Form

open scoped ComplexConjugate

variable {X : Type*} [TopologicalSpace X] [Plots X]
  {Y : Type*} [TopologicalSpace Y] [Plots Y]
  {Z : Type*} [TopologicalSpace Z] [Plots Z]
  {U U' : Opens X} {V : Opens Y} {W : Opens Z} {i j k : ℤ} {α β : Form X U}

theorem HasDeg.sign_even (h : α.HasDeg i) (hi : Even i) : Form.sign α = α := by
  rw [h.sign_eq, hi.neg_one_zpow, one_smul]

theorem HasDeg.sign_odd (h : α.HasDeg i) (hi : Odd i) : Form.sign α = -α := by
  rw [h.sign_eq, hi.neg_one_zpow, neg_one_smul]

theorem HasDeg.comm_even (h : α.HasDeg i) (hi : Even i) (β : Form X U) :
    α * β = β * α := by rw [h.comm_right, hi.neg_one_zpow, scale_one]

theorem HasDeg.comm_odd (h : α.HasDeg i) (hi : Odd i) (β : Form X U) :
    α * β = Form.sign β * α := by rw [h.comm_right, hi.neg_one_zpow, Form.sign]

section
variable (X)

/-- Smooth forms on an open set as a CDGA. -/
@[implicit_reducible] def cdga (U : Opens X := ⊤) : CDGA where
  carrier := Form X U
  deg i := (piece i).toAddSubgroup
  sign := sign.toRingHom
  sign_sign := sign_sign
  one_mem := hasDeg_one
  mul_mem := HasDeg.mul
  sign_even hi h := HasDeg.sign_even h hi
  sign_odd hi h := HasDeg.sign_odd h hi
  comm_even hi h := HasDeg.comm_even h hi
  comm_odd hi h := HasDeg.comm_odd h hi
  mul_self_odd hi h := HasDeg.mul_self_odd h hi
  d := d.toAddMonoidHom
  d_mem := HasDeg.d
  d_mul := d_mul
  d_sign := d_sign
  d_d := d_d

/-- The cochain complex. -/
abbrev cx (U : Opens X := ⊤) := (cdga X U).cx

/-- Wedge product on the complex. -/
abbrev cup (U : Opens X := ⊤) := (cdga X U).cup

/-- Complex constants. -/
def const (U : Opens X := ⊤) : ℂ →+* (cdga X U).constants :=
  ((cdga X U).toDeg0 (algebraMap ℂ (Form X U)) hasDeg_algebraMap).codRestrict _
    d_algebraMap

theorem const_val (U : Opens X) (c : ℂ) :
    (const X U c).val.val = algebraMap ℂ (Form X U) c := rfl

end

instance : (cx X U).Scalar ℂ := (cdga X U).scalar (const X U)

theorem cdga_nonneg : (cdga X U).Nonneg :=
  fun _ hi => bot_unique fun _ h => HasDeg.eq_zero_of_neg h hi

theorem cx_isGE : (cx X U).IsGE 0 := (cdga X U).isGE_zero cdga_nonneg


/-- The actual form represented by a cochain. -/
def val : (cx X U).E i →ₗ[ℂ] Form X U where
  toFun := GA.Piece.val
  map_add' _ _ := rfl
  map_smul' c x := (Algebra.smul_def (A := Form X U) c (x.val : Form X U)).symm

theorem val_injective : Function.Injective (val : (cx X U).E i →ₗ[ℂ] Form X U) :=
  GA.Piece.val_injective

@[simp] theorem val_mk (α : Form X U) (h : α.HasDeg i) :
    val (⟨α,h⟩ : (cx X U).E i) = α := rfl

theorem val_inj {x y : (cx X U).E i} : val x = val y ↔ x = y := val_injective.eq_iff

theorem val_eq_zero {x : (cx X U).E i} : val x = 0 ↔ x = 0 :=
  val_inj (y := 0)

theorem hasDeg_val (x : (cx X U).E i) : (val x).HasDeg i := x.property

/-- Equivalence with homogeneous piece. -/
def pieceEquiv : (cx X U).E i ≃ₗ[ℂ] piece (X := X) (U := U) i where
  __ := val.codRestrict (piece i) hasDeg_val
  invFun x := ⟨(show (cdga X U).carrier from x.val), x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Project to a complex term. -/
def term (i : ℤ) : Form X U →ₗ[ℂ] (cx X U).E i :=
  pieceEquiv.symm.toLinearMap ∘ₗ (proj i).codRestrict (piece i) (hasDeg_proj i)

@[simp] theorem val_term (i : ℤ) (α : Form X U) : val (term i α) = proj i α := rfl

theorem HasDeg.val_term (h : α.HasDeg i) : val (term i α) = α := h.proj_self

@[simp] theorem term_val (x : (cx X U).E i) : term i (val x) = x :=
  val_injective (hasDeg_val x).val_term

@[simp] theorem val_one : val (1 : (cx X U).E 0) = 1 := rfl

@[simp] theorem val_cup (h : i + j = k) (x : (cx X U).E i) (y : (cx X U).E j) :
    val ((cup X U).f h x y) = val x * val y := rfl

@[simp] theorem val_mul (x y : (cx X U).E 0) :
    val (x * y) = val x * val y := rfl

@[simp] theorem val_d (h : i + 1 = j) (x : (cx X U).E i) :
    val ((cx X U).d h x) = d (val x) := rfl

theorem cycle_iff (x : (cx X U).E i) :
    (cx X U).Cycle x ↔ d (val x) = 0 := CDGA.cycle_iff _

theorem bdry_iff (x : (cx X U).E i) :
    (cx X U).Bdry x ↔ ∃ α : Form X U, α.HasDeg (i - 1) ∧ d α = val x :=
  CDGA.bdry_iff _

theorem bdry_iff' (x : (cx X U).E i) :
    (cx X U).Bdry x ↔ ∃ α : Form X U, d α = val x := by
  rw [bdry_iff]
  refine ⟨fun ⟨α,_,h⟩ => ⟨α,h⟩, ?_⟩
  rintro ⟨α,h⟩
  exact ⟨_, hasDeg_proj _ α, by rw [← proj_d, h, (hasDeg_val _).proj_self]⟩

theorem cup_dga : (cup X U).DGA 1 := (cdga X U).cup_DGA

theorem cup_bilinear : (cup X U).Bilinear ℂ := (cdga X U).cup_bilinear _

theorem d_term (h : i + 1 = j) (α : Form X U) :
    (cx X U).d h (term i α) = term j (d α) :=
  val_injective (by subst j; rw [val_d, val_term, val_term, d_proj])

theorem cycle_term (i : ℤ) (h : d α = 0) : (cx X U).Cycle (term i α) :=
  (cx X U).cycle_iff rfl _ |>.mpr (by rw [d_term, h, map_zero])

theorem HasDeg.term_mul_right (h : α.HasDeg i) (e : i + j = k) (β : Form X U) :
    term k (α * β) = (cup X U).f e (term i α) (term j β) := by
  apply val_injective
  rw [val_cup, h.val_term, Form.val_term, Form.val_term, h.proj_mul_right, show k-i=j by omega]

theorem HasDeg.term_mul_left (h : β.HasDeg j) (e : i + j = k) (α : Form X U) :
    term k (α * β) = (cup X U).f e (term i α) (term j β) := by
  apply val_injective
  rw [val_cup, h.val_term, Form.val_term, Form.val_term, h.proj_mul_left, show k-j=i by omega]

/-! ## Classes of forms -/

/-- Class in cohomology (of the degree-`i` component).
Meaningful for closed forms. -/
def cls (i : ℤ) (α : Form X U) : (cx X U).H i :=
  (cx X U).cl (term i α)

@[simp] theorem cls_val (x : (cx X U).E i) :
    cls i (val x) = (cx X U).cl x := by rw [cls, term_val]

@[simp] theorem cls_proj (i : ℤ) (α : Form X U) :
    cls i (proj i α) = cls i α := cls_val (term i α)

theorem cls_surj (a : (cx X U).H i) :
    ∃ α : Form X U, α.HasDeg i ∧ d α = 0 ∧ cls i α = a := by
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj a
  exact ⟨_, hasDeg_val x, (cycle_iff _).mp hx, cls_val x⟩

@[simp] theorem cls_zero (i : ℤ) : cls i (0 : Form X U) = 0 := by simp [cls]

theorem cls_one : cls 0 (1 : Form X U) = (cx X U).cl 1 := cls_val 1

@[simp] theorem cls_d (i : ℤ) (α : Form X U) : cls i (d α) = 0 := by
  rw [cls, ← d_term (sub_add_cancel ..), Cx.cl_d]

@[simp] theorem cls_add (i : ℤ) (h : d α = 0) (h' : d β = 0) :
    cls i (α + β) = cls i α + cls i β := by
  rw [cls, map_add]
  exact Cx.cl_add (cycle_term i h) (cycle_term i h')

@[simp] theorem cls_sub (i : ℤ) (h : d α = 0) (h' : d β = 0) :
    cls i (α - β) = cls i α - cls i β := by
  rw [cls, map_sub]
  exact Cx.cl_sub (cycle_term i h) (cycle_term i h')

@[simp] theorem cls_neg (i : ℤ) (h : d α = 0) :
    cls i (-α) = - cls i α := by
  rw [cls, map_neg]
  exact Cx.cl_neg (cycle_term i h)

@[simp] theorem cls_smul (i : ℤ) (c : ℂ) (h : d α = 0) :
    cls i (c • α) = c • cls i α := by
  rw [cls, map_smul]
  exact Cx.cl_smul c (cycle_term i h)

theorem cls_eq_zero (ha : α.HasDeg i) (h : d α = 0) :
    cls i α = 0 ↔ ∃ β : Form X U, β.HasDeg (i - 1) ∧ d β = α := by
  rw [cls, Cx.cl_eq_zero (cycle_term i h), bdry_iff, ha.val_term]

theorem cls_eq_zero' (ha : α.HasDeg i) (h : d α = 0) :
    cls i α = 0 ↔ ∃ β : Form X U, d β = α := by
  rw [cls, Cx.cl_eq_zero (cycle_term i h), bdry_iff', ha.val_term]

theorem cls_eq_cls (ha : α.HasDeg i) (hb : β.HasDeg i) (h : d α = 0) (h' : d β = 0) :
    cls i α = cls i β ↔ ∃ γ : Form X U, γ.HasDeg (i - 1) ∧ d γ = α - β := by
  rw [← sub_eq_zero, ← cls_sub i h h', cls_eq_zero (ha.sub hb) (by simp [h,h'])]

theorem cup_cls (e : i + j = k) (ha : α.HasDeg i)
    (h : d α = 0) (h' : d β = 0) :
    (cup X U).H e (cls i α) (cls j β) = cls k (α * β) := by
  unfold cls
  rw [Cx.Pairing.H_cl _ _ (cycle_term i h) (cycle_term j h'), ha.term_mul_right e]

theorem cup_cls' (e : i + j = k) (hb : β.HasDeg j)
    (h : d α = 0) (h' : d β = 0) :
    (cup X U).H e (cls i α) (cls j β) = cls k (α * β) := by
  unfold cls
  rw [Cx.Pairing.H_cl _ _ (cycle_term i h) (cycle_term j h'), hb.term_mul_left e]

def clsLinear (i : ℤ) :
    LinearMap.ker (d (X := X) (U := U)) →ₗ[ℂ] (cx X U).H i where
  toFun x := cls i x
  map_add' x y := cls_add _ x.2 y.2
  map_smul' c x := cls_smul _ c x.2

@[simp] theorem clsLinear_apply (i : ℤ) (x : LinearMap.ker (d (X := X) (U := U))) :
    clsLinear i x = cls i (x : Form X U) := rfl

theorem cls_sum {I : Type*} (i : ℤ) (s : Finset I) (a : I → Form X U)
    (h : ∀ j ∈ s, d (a j) = 0) :
    cls i (∑ j ∈ s, a j) = ∑ j ∈ s, cls i (a j) := by
  rw [← Finset.sum_attach, ← Finset.sum_attach s (fun j => cls i (a j))]
  simpa only [clsLinear_apply, Submodule.coe_sum] using
    map_sum (clsLinear i) (fun j : s => ⟨a j, h j j.2⟩) s.attach

/-! ## Pullback -/

section
variable (f : X → Y) (hf : SmoothOn f U) (mf : MapsTo f U V)

def pullHom : (cdga Y V).Hom (cdga X U) where
  f := (pull f hf mf).toRingHom
  map_mem h := HasDeg.pull h hf mf
  map_sign b := (sign_pull b).symm
  map_d b := (d_pull b).symm

theorem pullHom_f (b : Form Y V) :
    (pullHom f hf mf).f b = pull f hf mf b := rfl

theorem pullHom_const (c : ℂ) :
    (pullHom f hf mf).constants (const Y V c) = const X U c :=
  Subtype.ext (GA.Piece.ext ((pull f hf mf).commutes c))

def pullCx : cx Y V ⟶ₖ cx X U := (pullHom f hf mf).cx

@[simp] theorem val_pullCx (b : (cx Y V).E i) :
    val ((pullCx f hf mf).f i b) = pull f hf mf (val b) := rfl

theorem pullCx_linear : (pullCx f hf mf).Linear ℂ :=
  (pullHom f hf mf).linear (pullHom_const f hf mf)

theorem pullCx_cup : (cup Y V).Maps (cup X U)
    (pullCx f hf mf) (pullCx f hf mf) (pullCx f hf mf) :=
  (pullHom f hf mf).cup

@[simp] theorem pullCx_one : (pullCx f hf mf).f 0 1 = 1 :=
  (pullHom f hf mf).cx_one

@[simp] theorem pullCx_term (i : ℤ) (b : Form Y V) :
    (pullCx f hf mf).f i (term i b) = term i (pull f hf mf b) :=
  val_injective (proj_pull i b).symm

@[simp] theorem pullCx_cls (i : ℤ) {b : Form Y V} (h : d b = 0) :
    (pullCx f hf mf).H i (cls i b) = cls i (pull f hf mf b) := by
  rw [cls, cls, Cx.Hom.H_cl _ (cycle_term i h), pullCx_term]

end

@[simp] theorem pullHom_id :
    pullHom id regOn_id (mapsTo_id (U : Set X)) = .id (cdga X U) :=
  CDGA.Hom.ext pull_id

@[simp] theorem pullCx_id :
    pullCx id regOn_id (mapsTo_id (U : Set X)) = .id (cx X U) := by
  simp [pullCx]

section
variable (g : Y → Z) (hg : SmoothOn g V) (mg : MapsTo g V W)
  (f : X → Y) (hf : SmoothOn f U) (mf : MapsTo f U V)

theorem pullHom_comp :
    pullHom (g ∘ f) (hg.comp hf mf) (mg.comp mf) =
      (pullHom f hf mf).comp (pullHom g hg mg) :=
  CDGA.Hom.ext (pull_comp g hg mg f hf mf)

theorem pullCx_comp :
    pullCx (g ∘ f) (hg.comp hf mf) (mg.comp mf) =
      (pullCx f hf mf).comp (pullCx g hg mg) :=
  congrArg CDGA.Hom.cx (pullHom_comp g hg mg f hf mf)

end

theorem pullHom_congr {f g : X → Y} {hf : SmoothOn f U} {hg : SmoothOn g U}
    {mf : MapsTo f U V} {mg : MapsTo g U V} (h : EqOn f g U) :
    pullHom f hf mf = pullHom g hg mg :=
  CDGA.Hom.ext (pull_congr h)

theorem pullCx_congr {f g : X → Y} {hf : SmoothOn f U} {hg : SmoothOn g U}
    {mf : MapsTo f U V} {mg : MapsTo g U V} (h : EqOn f g U) :
    pullCx f hf mf = pullCx g hg mg :=
  congrArg CDGA.Hom.cx (pullHom_congr h)

def restrHom (h : U ≤ U') : (cdga X U').Hom (cdga X U) := pullHom id regOn_id h

def restrCx (h : U ≤ U') : cx X U' ⟶ₖ cx X U := pullCx id regOn_id h

@[simp] theorem val_restrCx (h : U ≤ U') (x : (cx X U').E i) :
    val ((restrCx h).f i x) = restr h (val x) := rfl

theorem restrCx_linear (h : U ≤ U') : (restrCx h).Linear ℂ := pullCx_linear _ _ _

@[simp] theorem restrCx_term (h : U ≤ U') (i : ℤ) (b : Form X U') :
    (restrCx h).f i (term i b) = term i (restr h b) :=
  pullCx_term id regOn_id h i b

@[simp] theorem restrCx_cls (h : U ≤ U') (i : ℤ) {b : Form X U'} (hb : d b = 0) :
    (restrCx h).H i (cls i b) = cls i (restr h b) :=
  pullCx_cls id regOn_id h i hb

@[simp] theorem restrCx_refl : restrCx (U := U) le_rfl = .id _ := pullCx_id

@[simp] theorem restrCx_comp {U'' : Opens X} (h : U ≤ U') (h' : U' ≤ U'') :
    (restrCx h).comp (restrCx h') = restrCx (h.trans h') :=
  (pullCx_comp id regOn_id h' id regOn_id h).symm

/-! ## Conjugation -/

def barHom : (cdga X U).Hom (cdga X U) where
  f := bar.toRingHom
  map_mem := HasDeg.bar
  map_sign := bar_sign
  map_d α := (d_bar α).symm

theorem barHom_const (c : ℂ) :
    barHom.constants (const X U c) = const X U (conj c) :=
  Subtype.ext (GA.Piece.ext (bar_algebraMap c))

def barCx : cx X U ⟶ₖ cx X U := barHom.cx

theorem barCx_semilinear : (barCx (X := X) (U := U)).Semilinear (starRingEnd ℂ) :=
  barHom.semilinear _ barHom_const

@[simp] theorem val_barCx (x : (cx X U).E i) :
    val (barCx.f i x) = bar (val x) := rfl

theorem barCx_cup : (cup X U).Maps (cup X U) barCx barCx barCx := barHom.cup

@[simp] theorem barCx_one : barCx.f 0 (1 : (cx X U).E 0) = 1 := barHom.cx_one

@[simp] theorem barCx_term (i : ℤ) (α : Form X U) :
    barCx.f i (term i α) = term i (bar α) :=
  val_injective (proj_bar i α).symm

@[simp] theorem barCx_cls (i : ℤ) (h : d α = 0) :
    barCx.H i (cls i α) = cls i (bar α) := by
  rw [cls, cls, Cx.Hom.H_cl _ (cycle_term i h), barCx_term]

@[simp] theorem barHom_twice : barHom.comp barHom = .id (cdga X U) :=
  CDGA.Hom.ext bar_bar

@[simp] theorem barCx_twice : barCx.comp barCx = .id (cx X U) :=
  congrArg CDGA.Hom.cx barHom_twice

theorem barHom_pull (f : X → Y) (hf : SmoothOn f U) (mf : MapsTo f U V) :
    barHom.comp (pullHom f hf mf) = (pullHom f hf mf).comp barHom :=
  CDGA.Hom.ext bar_pull

theorem barCx_pull (f : X → Y) (hf : SmoothOn f U) (mf : MapsTo f U V) :
    barCx.comp (pullCx f hf mf) = (pullCx f hf mf).comp barCx :=
  congrArg CDGA.Hom.cx (barHom_pull f hf mf)

/-! ## Constants -/

variable (X) in
def constCx (U : Opens X := ⊤) : Cx.single 0 ℂ ⟶ₖ cx X U :=
  (cdga X U).singleMap (const X U)

theorem constCx_linear : (constCx X U).Linear ℂ :=
  CDGA.singleMap_linear_base _

theorem constCx_cup :
    (Cx.single.mul ℂ).Maps (cup X U) (constCx X U) (constCx X U) (constCx X U) :=
  CDGA.singleMap_cup _

@[simp] theorem val_constCx (a : (Cx.single 0 ℂ).E i) :
    val ((constCx X U).f i a) = algebraMap ℂ _ (Cx.single.val a) := rfl

theorem constCx_mk (c : ℂ) :
    (constCx X U).f 0 (Cx.single.mk 0 c) = c • 1 :=
  val_injective (by rw [map_smul, val_one, val_constCx, Cx.single.val_mk, Algebra.smul_def, mul_one])

@[simp] theorem constCx_one :
    (constCx X U).f 0 (Cx.single.mk 0 1) = 1 := by rw [constCx_mk, one_smul]

@[simp] theorem pullCx_const (f : X → Y) (hf : SmoothOn f U) (mf : MapsTo f U V) :
    (pullCx f hf mf).comp (constCx Y V) = constCx X U :=
  CDGA.singleMap_naturality (pullHom f hf mf) (.id _) (pullHom_const f hf mf)

theorem barCx_const :
    barCx.comp (constCx X U) =
      (constCx X U).comp (Cx.single.map 0 (starRingEnd ℂ).toAddMonoidHom) :=
  CDGA.singleMap_naturality barHom _ barHom_const

end Form
end OAI.NumberTheory.Transcendence.Analytic
