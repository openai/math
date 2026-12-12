module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Subcomplex

/-!
# Quotient of a subcomplex by another

`A.subquot A'`, `A.πsq A'`, `f.subquot`, `shortExact_subquot`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx} {Y : Cx} {Z : Cx}

variable {K : Type*} {L : Type*} [Ring K] [Ring L]

namespace Subcomplex

variable (A A' : X.Subcomplex)

/-- `A.subquot A'` is `A/A'` when `A' ≤ A`, and `A/(A'∩A)` in general. -/
abbrev subquot := (A'.comap A.ι).quot

abbrev πsq : A.cx.Hom (A.subquot A') := (A'.comap A.ι).π

instance [X.Scalar K] [A.Stable K] [A'.Stable K] : (A'.comap A.ι).Stable K :=
  A'.stable_comap A.linear_ι.semi

lemma linear_πsq [X.Scalar K] [A.Stable K] [A'.Stable K] :
    (A.πsq A').Linear K := linear_π _

lemma πsq_eq_zero {i : ℤ} (x : A.cx.E i) :
    (A.πsq A').f i x = 0 ↔ A.val x ∈ A' i :=
  (A'.comap A.ι).π_eq_zero x

lemma πsq_surjective (i : ℤ) : Function.Surjective ((A.πsq A').f i) :=
  π_surjective _

variable {A A'}

lemma shortExact_subquot (h : A' ≤ A) :
    ShortExact (inclusion h) (A.πsq A') where
  inj _ := inclusion_injective h
  surj _ := πsq_surjective _ _ _
  exact i x := (πsq_eq_zero _ _ _).trans (by
    constructor
    · exact fun hx => ⟨A'.sub _ hx,rfl⟩
    · rintro ⟨y,rfl⟩
      exact A'.val_mem y)

end Subcomplex

namespace Hom

variable {A A' : X.Subcomplex} {B B' : Y.Subcomplex} {C C' : Z.Subcomplex}
  {f : X.Hom Y} {g : Y.Hom Z}

lemma MapsTo.comap_ι (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (f.restrict m).MapsTo (A'.comap A.ι) (B'.comap B.ι) :=
  fun _ _ hx => m' hx

@[implicit_reducible]
def subquot (f : X.Hom Y) (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (A.subquot A').Hom (B.subquot B') :=
  (f.restrict m).mapQuot (m.comap_ι m')

lemma subquot_id :
    (id X).subquot (mapsTo_id.mpr (le_refl A)) (mapsTo_id.mpr (le_refl A')) = id _ :=
  mapQuot_id

lemma subquot_comp (n : g.MapsTo B C) (n' : g.MapsTo B' C')
    (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (g.subquot n n').comp (f.subquot m m') =
      (g.comp f).subquot (n.comp m) (n'.comp m') :=
  mapQuot_comp (n.comap_ι n') (m.comap_ι m')

lemma subquot_πsq (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (f.subquot m m').comp (A.πsq A') = (B.πsq B').comp (f.restrict m) :=
  mapQuot_π _ _

variable [X.Scalar K] [A.Stable K] [A'.Stable K]

lemma Semilinear.subquot [Y.Scalar L] [B.Stable L] [B'.Stable L] {σ : K →+* L}
    (hf : f.Semilinear σ) (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (f.subquot m m').Semilinear σ :=
  (hf.restrict m).mapQuot (m.comap_ι m')

lemma Linear.subquot [Y.Scalar K] [B.Stable K] [B'.Stable K]
    (hf : f.Linear K) (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (f.subquot m m').Linear K :=
  (hf.restrict m).mapQuot (m.comap_ι m')

end Hom

lemma Hom.qiso_subquot {f : X.Hom Y}
    {A A' : X.Subcomplex} {B B' : Y.Subcomplex}
    {m : f.MapsTo A B} {m' : f.MapsTo A' B'}
    (a : A' ≤ A) (b : B' ≤ B)
    (h : (f.restrict m).Qiso) (h' : (f.restrict m').Qiso) :
    (f.subquot m m').Qiso :=
  ((Subcomplex.shortExact_subquot a).maps (Subcomplex.shortExact_subquot b)
    (f.restrict m') (f.restrict m) (f.subquot m m') rfl rfl).right h' h

end OAI.NumberTheory.Transcendence.Cx
