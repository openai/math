module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormSh
public import OAI.NumberTheory.Transcendence.Geo.Analytic.PlotCat
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Diagram

/-! # Smooth forms as sheaf coefficients

Contravariant functoriality, including a local pullback of germs for
maps smooth on some neighborhood (`stalkPull`). And the conjugation
automorphism over conjugation on the constants.

-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

open scoped ComplexConjugate

namespace Form

variable {X : Type} [TopologicalSpace X] [Plots X]
  {Y : Type} [TopologicalSpace Y] [Plots Y]
  {Z : Type} [TopologicalSpace Z] [Plots Z] {x : X} {y : Y} {z : Z}
  {U U' : Opens X} {V : Opens Y} {W : Opens Z}

/-! ## Pullback on stalks -/

theorem exists_pull_open {f : X → Y} (hf : SmoothAt f x) (hy : f x ∈ V) :
    ∃ U : Opens X, x ∈ U ∧ SmoothOn f U ∧ MapsTo f U V := by
  obtain ⟨U,hx,h⟩ := TopSite.exists_open_forall (Tests.eventually ⟨hf,hy⟩)
  exact ⟨U,hx,fun x hx => (h x hx).smoothAt,fun x hx => (h x hx).mem⟩

theorem germ_pull_congr {f g : X → Y} {hf : SmoothOn f U} {hg : SmoothOn g U'}
    {mf : MapsTo f U V} {mg : MapsTo g U' V}
    (hx : x ∈ U) (hx' : x ∈ U') (e : f =ᶠ[𝓝 x] g) (β : Form Y V) :
    germ hx (pull f hf mf β) = germ hx' (pull g hg mg β) := by
  rw [germ_eq]
  filter_upwards [TopSite.eventually_mem hx, TopSite.eventually_mem hx',
    e.eventuallyEq_nhds] with _ h h' e'
  exact (EqAt.refl _ _).pull h h' e'

private theorem exists_stalkPull (f : X → Y) (hf : SmoothAt f x) (e : f x = y) :
    ∃ φ : (stalk y).Hom (stalk x), ∀ {U : Opens X} {V : Opens Y}
      (hx : x ∈ U) (hy : y ∈ V) (h : SmoothOn f U) (m : MapsTo f U V) (β : Form Y V),
        φ.f (germ hy β) = germ hx (pull f h m β) := by
  subst y
  choose S s h m using fun (V : Opens Y) (hy : f x ∈ V) => exists_pull_open hf hy
  refine ⟨germLiftHom (fun V hy => (germHom (s V hy)).comp
    (pullHom f (h V hy) (m V hy))) ?_, ?_⟩
  · intro V W le hy β
    change germ (s V hy) (pull _ _ _ (restr le β)) = _
    rw [pull_restr]
    exact germ_pull_congr (s V hy) (s W (le hy)) .rfl β
  · intro U V hx hy h' m' β
    rw [germLiftHom_germ]
    exact germ_pull_congr (s V hy) hx .rfl β

def stalkPull (f : X → Y) (hf : SmoothAt f x) (e : f x = y) :
    (stalk y).Hom (stalk x) :=
  (exists_stalkPull f hf e).choose

theorem stalkPull_germ {f : X → Y} {hf : SmoothAt f x} {e : f x = y}
    (hx : x ∈ U) (hy : y ∈ V) (h : SmoothOn f U) (m : MapsTo f U V) (β : Form Y V) :
    (stalkPull f hf e).f (germ hy β) = germ hx (pull f h m β) :=
  (exists_stalkPull f hf e).choose_spec hx hy h m β

theorem stalkPull_algebraMap (f : X → Y) (hf : SmoothAt f x) (e : f x = y) (c : ℂ) :
    (stalkPull f hf e).f (algebraMap ℂ (stalk y) c) = algebraMap ℂ (stalk x) c := by
  have hy : y ∈ (⊤ : Opens Y) := trivial
  obtain ⟨U,hx,h,m⟩ := exists_pull_open hf (e.symm ▸ hy)
  rw [← (germ hy).commutes, stalkPull_germ hx hy h m]
  simp

theorem stalkPull_const (f : X → Y) (hf : SmoothAt f x) (e : f x = y) (c : ℂ) :
    (stalkPull f hf e).constants ((shConst Y).app y c) = (shConst X).app x c :=
  Subtype.ext (GA.Piece.ext (stalkPull_algebraMap ..))

theorem stalkPull_congr {f g : X → Y} {hf : SmoothAt f x} {hg : SmoothAt g x}
    {e : f x = y} {e' : g x = y} (h : f =ᶠ[𝓝 x] g) :
    stalkPull f hf e = stalkPull g hg e' := by
  apply CDGA.Hom.ext
  intro a
  obtain ⟨V,hy,β,rfl⟩ := germ_surj a
  obtain ⟨U,hx,f₁,f₂⟩ := exists_pull_open hf (e.symm ▸ hy)
  obtain ⟨U',hx',g₁,g₂⟩ := exists_pull_open hg (e'.symm ▸ hy)
  rw [stalkPull_germ hx hy f₁ f₂, stalkPull_germ hx' hy g₁ g₂]
  exact germ_pull_congr _ _ h β

@[simp] theorem stalkPull_id :
    stalkPull (x := x) (y := x) id regAt_id rfl = .id (stalk x) := by
  apply CDGA.Hom.ext
  intro a
  obtain ⟨U,hx,α,rfl⟩ := germ_surj a
  rw [stalkPull_germ hx hx regOn_id (mapsTo_id _), pull_id]
  rfl

theorem stalkPull_comp (g : Y → Z) (hg : SmoothAt g y) (e : g y = z)
    (f : X → Y) (hf : SmoothAt f x) (e' : f x = y) :
    stalkPull (g ∘ f) (show SmoothAt (g ∘ f) x from
      (show SmoothAt g (f x) from e'.symm ▸ hg).comp hf)
      ((congrArg g e').trans e) =
    (stalkPull f hf e').comp (stalkPull g hg e) := by
  subst z y
  apply CDGA.Hom.ext
  intro a
  obtain ⟨W,hz,γ,rfl⟩ := germ_surj a
  obtain ⟨V,hy,g₁,g₂⟩ := exists_pull_open hg hz
  obtain ⟨U,hx,f₁,f₂⟩ := exists_pull_open hf hy
  change _ = (stalkPull f hf rfl).f ((stalkPull g hg rfl).f _)
  rw [stalkPull_germ hy hz g₁ g₂, stalkPull_germ hx hy f₁ f₂,
    stalkPull_germ hx hz (g₁.comp f₁ f₂) (g₂.comp f₂), pull_comp _ g₁ g₂ _ f₁ f₂]

theorem stalkPull_inverse (f : X → Y) (hf : SmoothAt f x) (e : f x = y)
    (g : Y → X) (hg : SmoothAt g y) (e' : g y = x) (h : g ∘ f =ᶠ[𝓝 x] id) :
    (stalkPull f hf e).comp (stalkPull g hg e') = .id _ := by
  rw [← stalkPull_comp, ← stalkPull_id]
  exact stalkPull_congr h

/-! ## Conjugation -/

def stalkBar (x : X) : (stalk x).Hom (stalk x) :=
  germLiftHom (fun _ hx => (germHom hx).comp barHom)
    (by
      intro U V le hx β
      change germ hx (bar (restr le β)) = _
      rw [bar_restr, germ_restr]
      rfl)

@[simp] theorem stalkBar_germ (hx : x ∈ U) (α : Form X U) :
    (stalkBar x).f (germ hx α) = germ hx (bar α) := by
  rw [stalkBar, germLiftHom_germ]
  rfl

theorem stalkBar_algebraMap (x : X) (c : ℂ) :
    (stalkBar x).f (algebraMap ℂ (stalk x) c) = algebraMap ℂ (stalk x) (conj c) := by
  have hx : x ∈ (⊤ : Opens X) := trivial
  rw [← (germ hx).commutes c, stalkBar_germ, bar_algebraMap, AlgHom.commutes]

@[simp] theorem stalkBar_twice (x : X) :
    (stalkBar x).comp (stalkBar x) = .id _ := by
  apply CDGA.Hom.ext
  intro a
  obtain ⟨U,hx,α,rfl⟩ := germ_surj a
  change (stalkBar x).f ((stalkBar x).f _) = germ hx α
  simp

theorem stalkBar_pull (f : X → Y) (hf : SmoothAt f x) (e : f x = y) :
    (stalkBar x).comp (stalkPull f hf e) = (stalkPull f hf e).comp (stalkBar y) := by
  apply CDGA.Hom.ext
  intro a
  change (stalkBar x).f ((stalkPull f hf e).f a) =
    (stalkPull f hf e).f ((stalkBar y).f a)
  obtain ⟨V,hy,β,rfl⟩ := germ_surj a
  obtain ⟨U,hx,h,m⟩ := exists_pull_open hf (e.symm ▸ hy)
  rw [stalkPull_germ hx hy h m, stalkBar_germ, bar_pull, stalkBar_germ, stalkPull_germ hx hy h m]

/-! ## Sheaf morphisms -/

section
variable (f : C(X,Y)) (hf : ∀ x, SmoothAt f x)

@[expose] def shMap : CDGASh.Map (TopSite.map f) (sh Y) (sh X) where
  app x := stalkPull f (hf x) rfl
  map := Sheets.map_pull_iff_good.mpr (by
    intro V s hs
    obtain ⟨β,e⟩ := good_iff.mp hs
    let U := Opens.comap f V
    have h : SmoothOn f U := fun x _ => hf x
    have m : MapsTo f U V := fun _ hx => hx
    refine good_iff.mpr ⟨pull f h m β,fun x hx => ?_⟩
    exact (stalkPull_germ hx.down (m hx.down) h m β).symm.trans (congrArg _ (e _ _)))

theorem shMap_const :
    (shConst Y).Maps (shConst X) (.id ℂ) (shMap f hf).arrow :=
  CDGASh.ConstMap.maps_iff.mpr fun x => stalkPull_const f (hf x) rfl

end

@[expose] def shBar : (sh X).Hom (sh X) where
  app x := stalkBar x
  map := by
    rw [Geom.pull_id]
    intro U s hs
    obtain ⟨α,e⟩ := good_iff.mp hs
    exact good_iff.mpr ⟨bar α, fun x h =>
      (stalkBar_germ h.down α).symm.trans (congrArg _ (e x h))⟩

theorem shBar_const :
    (shConst X).Maps (shConst X) (starRingEnd ℂ) shBar.arrow :=
  CDGASh.ConstMap.maps_iff.mpr fun x c =>
    Subtype.ext (GA.Piece.ext (stalkBar_algebraMap x c))

end Form

open CategoryTheory

namespace PlotCat

variable (k : Reg)

abbrev sites : Sites (PlotCat.{0} k) := topSites.pre (forgetTop k)

/-- Sheaf coefficients in smooth differential forms. -/
@[expose, implicit_reducible] def smoothForms : CDGACoeffs (sites k) where
  obj X := Form.sh X
  move f := Form.shMap f.toContinuousMap fun x => (f.regAt x).smoothAt
  move_id X := CDGASh.Arrow.ext ((sites k).map_id X) fun _ =>
    heq_of_eq Form.stalkPull_id
  move_comp f g := CDGASh.Arrow.ext ((sites k).map_comp f g) fun _ =>
    heq_of_eq (Form.stalkPull_comp g (g.regAt _).smoothAt rfl f (f.regAt _).smoothAt rfl)

abbrev smoothCoeffs := (smoothForms k).cx

@[expose, implicit_reducible] def smoothConst : (smoothForms k).ConstMap ℂ where
  app X := Form.shConst X
  naturality _ := Form.shMap_const _ _

instance : (smoothCoeffs k).Scalar ℂ := (smoothConst k).scalar

@[expose] def smoothBar : (smoothForms k).Hom (smoothForms k) :=
  CDGACoeffs.vertical (fun _ => Form.shBar)
    (fun f x => (Form.stalkBar_pull f (f.regAt x).smoothAt rfl).symm)

theorem smoothBar_const :
    (smoothConst k).Maps (smoothConst k) (starRingEnd ℂ) (smoothBar k).arrow :=
  CDGACoeffs.ConstMap.maps_iff.mpr fun _ => Form.shBar_const

@[simp] theorem smoothBar_twice : (smoothBar k).post (smoothBar k) = .id _ :=
  CDGACoeffs.Map.ext (funext fun _ => CDGASh.Map.ext fun _ => Form.stalkBar_twice _)

end PlotCat
end OAI.NumberTheory.Transcendence.Analytic
