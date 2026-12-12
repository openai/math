module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormCx
public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Cx
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Local
import OAI.NumberTheory.Transcendence.Deep.CDGASh.Assoc

/-! # Sheaf of smooth forms

`Form.sh X` has stalks the germs of smooth forms.
We show here that the sections really are the original forms.

* `Form.stalk x` abbreviates `(Form.sh X).stalk x`, also used as a type
* `Form.germ hx α` is the image in the stalk, at a point `x` in the
  domain. To avoid awkward dependent rewrites there is also
  `Form.raw α x`, extending by zero outside
* `Form.germ_eq`, `Form.germ_surj` and `Form.good_iff` etc. characterize
  the sheaf

-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

namespace Form

variable {X : Type} [TopologicalSpace X] [Plots X] {U V : Opens X} {x : X}

variable (X) in
private abbrev model : CDGAPresheaf (TopSite X) where
  obj U := cdga X U
  res i := restrHom i.le
  res_id _ := pullHom_id
  res_comp i j := CDGA.Hom.ext fun _ => (restr_restr i.le j.le _).symm

variable (X) in
/-- The CDGA sheaf of smooth forms. -/
def sh : CDGASh (TopSite X) := (model X).assoc

abbrev stalk (x : X) := (sh X).stalk x

/-- To the stalk. -/
def germHom (hx : x ∈ U) : (cdga X U).Hom (stalk x) :=
  (model X).germ ⟨hx⟩

theorem germHom_restr (le : U ≤ V) (hx : x ∈ U) :
    (germHom hx).comp (restrHom le) = germHom (le hx) :=
  CDGA.Hom.ext ((model X).germ_res le.hom ⟨hx⟩)

theorem good_germHom (a : cdga X U) :
    (sh X).sheets.Good (U := U) (fun _ h => (germHom h.down).f a) :=
  (model X).germ_good a

theorem global_germHom (a : cdga X) :
    (sh X).sheets.Global (fun x => (germHom (show x ∈ (⊤ : Opens X) from trivial)).f a) :=
  fun U => (good_germHom a).res (le_top (a := U)).hom

variable (X) in
/-- Scalar structure from `ℂ`. -/
@[expose] def shConst : (sh X).ConstMap ℂ where
  app x := (germHom (show x ∈ (⊤ : Opens X) from trivial)).constants.comp (const X)
  global c U := global_germHom ((const X ⊤ c).val.val) U

theorem germHom_const (hx : x ∈ U) (c : ℂ) :
    (germHom hx).constants (const X U c) = (shConst X).app x c := by
  rw [← pullHom_const id regOn_id (show U ≤ ⊤ from le_top) c]
  change ((germHom hx).comp (restrHom le_top)).constants _ = _
  rw [germHom_restr]
  rfl

instance : Algebra ℂ (stalk x) :=
  ((stalk x).incl0.comp ((stalk x).constants.subtype.comp ((shConst X).app x))).toAlgebra'
    (fun _ => (stalk x).comm_deg0 _)
instance : (sh X).cx.Scalar ℂ := (shConst X).scalar
instance : (stalk x).cx.Scalar ℂ := (stalk x).scalar ((shConst X).app x)

theorem shConst_val (c : ℂ) :
    ((shConst X).app x c).val.val = algebraMap ℂ (stalk x) c := rfl

theorem germHom_linear (hx : x ∈ U) :
    (germHom hx).cx.Linear ℂ :=
  CDGA.Hom.linear _ (germHom_const hx)

/-- Germ of a smooth form. -/
@[expose] def germ (hx : x ∈ U) : Form X U →ₐ[ℂ] stalk x where
  __ := (germHom hx).f
  commutes' c := congrArg (fun z : (stalk x).constants => z.val.val)
    (germHom_const hx c)

theorem germHom_f (hx : x ∈ U) (α : Form X U) :
    (germHom hx).f α = germ hx α := rfl

variable {α : Form X U} {i : ℤ}

@[simp] theorem germ_restr (le : U ≤ V) (hx : x ∈ U) (β : Form X V) :
    germ hx (restr le β) = germ (le hx) β :=
  CDGA.Hom.congr_f (germHom_restr le hx) β

theorem germ_d (hx : x ∈ U) (α : Form X U) :
    germ hx (d α) = (stalk x).d (germ hx α) :=
  (germHom hx).map_d _

theorem germ_sign (hx : x ∈ U) (α : Form X U) :
    germ hx (sign α) = (stalk x).sign (germ hx α) :=
  (germHom hx).map_sign _

theorem HasDeg.germ (h : α.HasDeg i) (hx : x ∈ U) :
    germ hx α ∈ (stalk x).deg i :=
  (germHom hx).map_mem h

theorem germ_surj (a : stalk x) :
    ∃ (U : Opens X) (hx : x ∈ U) (α : Form X U), germ hx α = a := by
  obtain ⟨U,hx,α,e⟩ := (model X).germ_surj a
  exact ⟨U,hx.down,α,e⟩

theorem germ_surj₂ (a b : stalk x) :
    ∃ (U : Opens X) (hx : x ∈ U) (α β : Form X U), germ hx α = a ∧ germ hx β = b := by
  obtain ⟨U,hx,α,β,e,e'⟩ := (model X).germ_surj₂ a b
  exact ⟨U,hx.down,α,β,e,e'⟩

theorem germ_surj_deg {a : stalk x} (h : a ∈ (stalk x).deg i) :
    ∃ (U : Opens X) (hx : x ∈ U) (α : Form X U), α.HasDeg i ∧ germ hx α = a := by
  obtain ⟨U,hx,α,e,e'⟩ := (model X).germ_surj_deg h
  exact ⟨U,hx.down,α,e,e'⟩

theorem germ_eq_zero (hx : x ∈ U) :
    germ hx α = 0 ↔ ∃ (V : Opens X) (_ : x ∈ V) (le : V ≤ U), restr le α = 0 := by
  refine ((model X).germ_eq_zero ⟨hx⟩ α).trans ?_
  exact ⟨fun ⟨V,h,i,_,e⟩ => ⟨V,h.down,i.le,e⟩, fun ⟨V,h,le,e⟩ => ⟨V,⟨h⟩,le.hom,rfl,e⟩⟩

theorem germ_eq_restr {β : Form X V} (hx : x ∈ U) (hx' : x ∈ V) :
    germ hx α = germ hx' β ↔
      ∃ (W : Opens X) (_ : x ∈ W) (l : W ≤ U) (r : W ≤ V), restr l α = restr r β := by
  constructor
  · intro e
    have h : x ∈ U ⊓ V := ⟨hx,hx'⟩
    rw [← germ_restr inf_le_left h, ← germ_restr inf_le_right h,
      ← sub_eq_zero, ← map_sub, germ_eq_zero] at e
    obtain ⟨W,hW,le,e⟩ := e
    rw [map_sub, sub_eq_zero, restr_restr, restr_restr] at e
    exact ⟨W,hW,_,_,e⟩
  · rintro ⟨W,h,l,r,e⟩
    rw [← germ_restr l h, e, germ_restr]

theorem germ_eq {β : Form X V} (hx : x ∈ U) (hx' : x ∈ V) :
    germ hx α = germ hx' β ↔ ∀ᶠ y in 𝓝 x, α.EqAt β y := by
  rw [germ_eq_restr]
  constructor
  · rintro ⟨W,h,l,r,e⟩
    exact (TopSite.eventually_mem h).mono ((restr_eq_restr l r).mp e)
  · intro e
    obtain ⟨W,h,hW⟩ := TopSite.exists_open_forall e
    exact ⟨W ⊓ (U ⊓ V),⟨h,hx,hx'⟩, inf_le_right.trans inf_le_left,
      inf_le_right.trans inf_le_right, (restr_eq_restr ..).mpr fun y hy => hW y hy.1⟩

theorem eqAt_of_germ_eq {hx : x ∈ U} {hx' : x ∈ V} {β : Form X V}
    (h : germ hx α = germ hx' β) : α.EqAt β x :=
  ((germ_eq _ _).mp h).self_of_nhds

theorem ext_germ {α β : Form X U} (h : ∀ x (hx : x ∈ U), germ hx α = germ hx β) :
    α = β :=
  ext_of_eqAt fun x hx => eqAt_of_germ_eq (h x hx)

theorem germ_mem_deg (hx : x ∈ U) :
    germ hx α ∈ (stalk x).deg i ↔
      ∃ (V : Opens X) (_ : x ∈ V) (le : V ≤ U), (restr le α).HasDeg i := by
  refine ((model X).germ_mem_deg ⟨hx⟩ α i).trans ?_
  exact ⟨fun ⟨V,h,j,_,e⟩ => ⟨V,h.down,j.le,e⟩, fun ⟨V,h,le,e⟩ => ⟨V,⟨h⟩,le.hom,rfl,e⟩⟩

theorem hasDeg_of_germ (h : ∀ x (hx : x ∈ U), germ hx α ∈ (stalk x).deg i) :
    α.HasDeg i := by
  refine proj_eq_self_iff.mp (ext_restr fun x hx => ?_)
  obtain ⟨V,v,l,t⟩ := (germ_mem_deg hx).mp (h _ hx)
  exact ⟨V,v,l,by rw [← proj_restr, t.proj_self]⟩

theorem stalk_nonneg : (stalk x).Nonneg := by
  refine fun i hi => bot_unique fun a ha => ?_
  obtain ⟨U,hx,α,h,rfl⟩ := germ_surj_deg ha
  rw [h.eq_zero_of_neg hi, map_zero]
  exact zero_mem _

instance : Nontrivial (stalk x) := by
  refine ⟨1,0,fun e => ?_⟩
  have hx : x ∈ (⊤ : Opens X) := trivial
  obtain ⟨V,hV,l,h⟩ := (germ_eq_zero hx).mp ((map_one (germ hx)).trans e)
  have : Nonempty V := ⟨⟨x,hV⟩⟩
  rw [map_one] at h
  exact one_ne_zero h

/-! ## Sections -/

theorem good_germ (α : Form X U) :
    (sh X).sheets.Good (U := U) (fun _ h => germ h.down α) :=
  good_germHom α

theorem good_iff {s : (TopSite X).Fam (fun x => stalk x) U} :
    (sh X).sheets.Good s ↔
      ∃ α : Form X U, ∀ x h, germ h.down α = s x h := by
  constructor
  · intro hs
    have loc (x : U) : ∃ (V : Opens X) (le : V ≤ U), (x : X) ∈ V ∧
        ∃ α : Form X V, ∀ y (hy : y ∈ V), germ hy α = s y ⟨le hy⟩ := by
      obtain ⟨W,hW,α,e⟩ := germ_surj (s x ⟨x.2⟩)
      have he := (good_germ α).eventuallyEq hs (hx := ⟨hW⟩) e
      obtain ⟨V,hV,l⟩ := TopSite.exists_open_forall he
      refine ⟨V ⊓ (W ⊓ U), inf_le_right.trans inf_le_right, ⟨hV,hW,x.2⟩,
        restr (inf_le_right.trans inf_le_left) α, fun y hy => ?_⟩
      rw [germ_restr]
      exact l y hy.1 ⟨hy.2.1⟩ _
    choose V le hx a ha using loc
    have ag (x y : U) :
        restr inf_le_left (a x) = restr inf_le_right (a y) := by
      refine ext_germ fun p h => ?_
      rw [germ_restr, germ_restr, ha, ha]
    obtain ⟨α,h⟩ := gluing_restr a le (fun x hx' => ⟨⟨x,hx'⟩,hx _⟩) ag
    refine ⟨α,fun x h' => ?_⟩
    let i : U := ⟨x,h'.down⟩
    exact (germ_restr (le i) (hx i) α).symm.trans
      (by rw [h]; exact ha i x (hx i))
  · rintro ⟨α,h⟩
    exact (good_germ α).congr h

open Classical in
/-- Family of germs, extending by zero outside domain. -/
def raw (α : Form X U) (x : X) : stalk x :=
  if h : x ∈ U then germ h α else 0

theorem raw_of_mem (α : Form X U) (h : x ∈ U) : α.raw x = germ h α := dite_eq_left h

theorem raw_of_notMem (α : Form X U) (h : x ∉ U) : α.raw x = 0 := dite_eq_right h

theorem raw_top (α : Form X) (x : X) :
    α.raw x = germ (show x ∈ (⊤ : Opens X) from trivial) α :=
  raw_of_mem _ _

theorem raw_injective :
    Function.Injective (raw : Form X U → ∀ x, stalk x) := by
  intro α β e
  refine ext_germ fun x h => ?_
  rw [← raw_of_mem, e, raw_of_mem _ h]

theorem regOn_raw (α : Form X U) : (sh X).sheets.RegOn U α.raw :=
  ((good_germ α).congr (fun _ h => (raw_of_mem α h.down).symm)).regOn

theorem global_raw (α : Form X) : (sh X).sheets.Global α.raw :=
  Sheets.regOn_univ.mp (regOn_raw α)

theorem regOn_iff {s : ∀ x, stalk x} :
    (sh X).sheets.RegOn U s ↔
      ∃ α : Form X U, ∀ x ∈ U, α.raw x = s x := by
  rw [Sheets.regOn_iff_good, good_iff]
  constructor
  · rintro ⟨α,h⟩
    exact ⟨α,fun x hx => (raw_of_mem α hx).trans (h x ⟨hx⟩)⟩
  · rintro ⟨α,h⟩
    exact ⟨α,fun x hx => (raw_of_mem α hx.down).symm.trans (h x hx.down)⟩

theorem global_iff {s : ∀ x, stalk x} :
    (sh X).sheets.Global s ↔ ∃ α : Form X, α.raw = s := by
  constructor
  · intro h
    obtain ⟨α,e⟩ := regOn_iff.mp (h.regOn (⊤ : Opens X))
    exact ⟨α,funext fun x => e x trivial⟩
  · rintro ⟨α,rfl⟩
    exact global_raw α

@[simp] theorem raw_zero (x : X) : raw (0 : Form X U) x = 0 := by simp [raw]

@[simp] theorem raw_add (α β : Form X U) (x : X) :
    raw (α + β) x = α.raw x + β.raw x := by
  by_cases h : x ∈ U <;> simp [raw,h]

@[simp] theorem raw_neg (α : Form X U) (x : X) :
    raw (-α) x = -α.raw x := by
  by_cases h : x ∈ U <;> simp [raw,h]

@[simp] theorem raw_sub (α β : Form X U) (x : X) :
    raw (α - β) x = α.raw x - β.raw x := by
  by_cases h : x ∈ U <;> simp [raw,h]

@[simp] theorem raw_mul (α β : Form X U) (x : X) :
    raw (α * β) x = α.raw x * β.raw x := by
  by_cases h : x ∈ U <;> simp [raw,h]

@[simp] theorem raw_smul (c : ℂ) (α : Form X U) (x : X) :
    raw (c • α) x = c • α.raw x := by
  by_cases h : x ∈ U <;> simp [raw,h]

theorem raw_d (α : Form X U) (x : X) :
    raw (d α) x = (stalk x).d (α.raw x) := by
  by_cases h : x ∈ U <;> simp [raw,h,germ_d]

theorem raw_restr (le : U ≤ V) (β : Form X V) (hx : x ∈ U) :
    raw (restr le β) x = β.raw x := by
  rw [raw_of_mem _ hx, germ_restr, raw_of_mem _ (le hx)]

/-! ## Lifting out of germs -/

section
variable {B : Type*} (m : ∀ U : Opens X, x ∈ U → Form X U → B)
  (h : ∀ ⦃U V⦄ (le : U ≤ V) hx β, m U hx (restr le β) = m V (le hx) β)

def germLift : stalk x → B :=
  (model X).germLift (fun U hx => m U hx.down)
    (fun _ _ i hx β => h i.le hx.down β)

theorem germLift_germ (hx : x ∈ U) (α : Form X U) :
    germLift m h (germ hx α) = m U hx α :=
  (model X).germLift_germ (fun U hx => m U hx.down)
    (fun _ _ i hx β => h i.le hx.down β) ⟨hx⟩ α

end

section
variable {B : CDGA} (m : ∀ U : Opens X, x ∈ U → (cdga X U).Hom B)
  (h : ∀ ⦃U V⦄ (le : U ≤ V) hx β, (m U hx).f (restr le β) = (m V (le hx)).f β)

def germLiftHom : (stalk x).Hom B :=
  (model X).germLiftHom (fun U hx => m U hx.down)
    (fun _ _ i hx β => h i.le hx.down β)

theorem germLiftHom_germ (hx : x ∈ U) (α : Form X U) :
    (germLiftHom m h).f (germ hx α) = (m U hx).f α :=
  (model X).germLiftHom_germ (fun U hx => m U hx.down)
    (fun _ _ i hx β => h i.le hx.down β) ⟨hx⟩ α

end

end Form
end OAI.NumberTheory.Transcendence.Analytic
