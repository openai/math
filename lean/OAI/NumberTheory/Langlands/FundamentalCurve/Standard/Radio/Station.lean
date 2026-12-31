module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio.Socket
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio.Aerial
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag.Approval
public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Tune.Sound

/-!
# Reception across base field identifications
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio

open CategoryTheory Sites Shape


open Monitor Forms
variable {k l : Type} [Field k] [Field l]
  {e : Retag k l} {X : Clock k} {Y : Clock l}

variable [HaveComponent k] [HaveComponent l]

open Markings in
theorem native_position (M : Markings Y.site) :
    (e.markings M).native True = e.family (M.native True) := by
  refine e.marking_family M True fun X => Submonoid.ext fun _ => ?_
  constructor
  · rintro ⟨V,o,h⟩
    have p : ∃ W, Omission M W ∧ W.view (e.visit _) = V := by
      clear h
      induction o with
      | top => exact ⟨_,.top,rfl⟩
      | one i => exact ⟨_,.one i,rfl⟩
      | inf _ _ u v =>
        obtain ⟨_,i,rfl⟩ := u
        obtain ⟨_,j,rfl⟩ := v
        exact ⟨_,.inf i j,rfl⟩
    obtain ⟨W,p,rfl⟩ := p
    exact ⟨_,p,h⟩
  · rintro ⟨V,o,h⟩
    refine ⟨V.view (e.visit _),?_,h⟩
    clear h
    induction o with
    | top => exact .top
    | one i => exact .one i
    | inf _ _ u v => exact .inf u v

open Retune
variable [Points k] [Points l]

/-- Identification of forms. -/
def tuner (v : Voice e false) {R} (d : Deco (e.al R)) : (e.deco d).O ≃ₗ[ℂ] d.O where
  __ := v.omega d
  map_smul' z x := v.smul d z x

omit [HaveComponent k] [HaveComponent l] in
lemma tuner_eq (v : Voice e false) {R} (d : Deco (e.al R)) (x) :
    v.omega d ((tuner v d).symm x) = x :=
  (tuner v d).apply_symm_apply x

def aerial (v : Voice e false) (q : Link e X Y) (V : Deco.Family Y.site) :
    Aerial q ((e.family V).restrict q.top.position) V where
  reach A := (tuner v (V.dec (q.top.obj A))).symm
  small A x := (v.small _ _).trans (iff_of_eq (congrArg _ (funext fun _ => tuner_eq ..)))
  act A c x := by
    refine (LinearEquiv.symm_apply_eq ..).mpr ?_
    have h := v.act _ (a := c) (b := c) (fun _ => rfl) ((tuner v _).symm x)
    erw [tuner_eq] at h
    exact h.symm
  travel {A B} f h := by
    refine ⟨e.deco_hom.mpr h, fun x => ?_⟩
    refine (LinearEquiv.symm_apply_eq ..).mpr ?_
    have i := v.natural (f := f.unop) (e.deco_hom.mpr h) ((tuner v _).symm x)
    erw [tuner_eq] at i
    exact i.symm

/-- PickUp for compatible elliptic parameters. -/
theorem tune_pickUp [HaveOmega k] [HaveOmega l] (t : Tune e false) :
    PickUp e := by
  intro X Y q h M he i _ _ W c a s
  have p := (aerial t.sound q _).transmit h he W s
  have : IsDenseView q.top := h
  rw [← native_position,native_restrict] at p
  exact p

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio
