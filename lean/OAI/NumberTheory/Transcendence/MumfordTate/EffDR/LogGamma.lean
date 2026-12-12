module

public import OAI.NumberTheory.Transcendence.Geo.Log.Chart

/-! # Identify global pre-log rings -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.LogSch

open PLRingSh.Chart (sectionsChart)

variable (S : LogSch)

abbrev glob := S.PL.sections

abbrev chartGlob := sectionsChart S.PL

abbrev evGlob (x : S.X) : S.glob.A →+* S.X.Os x :=
  (S.chartGlob.stalk x).ring

lemma glob_ext {a b : S.glob.A} (h : ∀ x, S.evGlob x a = S.evGlob x b) : a = b :=
  Sheets.Hom.ext (funext fun x => funext fun _ => h x)

lemma glob_regOn (a : S.glob.A) :
    S.X.RegOn (⊤ : S.X.Opens) (fun x => S.evGlob x a) :=
  S.X.regOn_𝒪.mp ((S.chartGlob.global_ring a).regOn _)

/-- Global sections as a ring of functions. -/
def gamma : Γ(S.X, ⊤) ≃+* S.glob.A where
  toFun a := S.X.𝒪.sheets.mkGlobal (fun x => S.X.germOs ⊤ x trivial a)
    (Sheets.global_of_regAt (by
      rw [show (fun x => S.X.germOs ⊤ x trivial a) = S.X.rawOf ⊤ a
        from funext fun _ => (S.X.rawOf_apply a trivial).symm]
      exact fun _ => (S.X.regOn_rawOf ⊤ a).to𝒪 trivial))
  invFun a := (S.glob_regOn a).sectionOf
  left_inv _ := S.X.germOs_ext (S.glob_regOn _).germOs_sectionOf
  right_inv a := S.glob_ext (fun x => (S.glob_regOn a).germOs_sectionOf x trivial)
  map_add' _ _ := S.glob_ext (fun x => map_add (S.X.germOs ⊤ x trivial) _ _)
  map_mul' _ _ := S.glob_ext (fun x => map_mul (S.X.germOs ⊤ x trivial) _ _)

lemma evGlob_gamma (x : S.X) (a) :
    S.evGlob x (S.gamma a) = S.X.germOs ⊤ x trivial a := rfl

lemma germ_gamma (x : S.X) (a) :
    S.X.germOs ⊤ x trivial (S.gamma.symm a) = S.evGlob x a := by
  rw [← evGlob_gamma, RingEquiv.apply_symm_apply]

lemma geom_glob :
    S.chartGlob.geom = S.X.toSpecΓ ≫ Sp.map S.gamma.symm.toRingHom := by
  refine Scheme.Hom.ext_spCoord _ _ (fun a => ?_)
  rw [PLRingSh.Chart.spCoord_geom, Scheme.Hom.spCoord_comp_map]
  exact funext fun x => ((Scheme.Hom.spCoord_toSpecΓ _ x).trans (S.germ_gamma _ _)).symm

lemma isIso_geom_glob [IsAffine S.X] : IsIso S.chartGlob.geom := by
  rw [geom_glob]
  exact (S.X.isoSpec ≪≫
    Scheme.Spec.mapIso S.gamma.symm.toCommRingCatIso.op).isIso_hom

variable {S} {T : LogSch}

abbrev Hom.globMap (f : S ⟶ T) : T.glob.Hom S.glob := f.pl.sections

lemma glob_natural (f : S ⟶ T) (a) :
    f.globMap.ring (T.gamma a) = S.gamma (f.hom.appTop a) :=
  S.glob_ext (fun x => f.hom.mapOs_germOs ⊤ x trivial a)

lemma glob_natural_symm (f : S ⟶ T) (a) :
    S.gamma.symm (f.globMap.ring a) = f.hom.appTop (T.gamma.symm a) := by
  rw [RingEquiv.symm_apply_eq, ← glob_natural, RingEquiv.apply_symm_apply]

lemma evGlob_map (f : S ⟶ T) (a) (x : S.X) :
    S.evGlob x (f.globMap.ring a) = f.hom.mapOs x (T.evGlob (f.hom x) a) := rfl

variable (S)

lemma isUnit_glob (a) : IsUnit a ↔ ∀ x, IsUnit (S.evGlob x a) := by
  refine ⟨fun h x => h.map _, fun h => ?_⟩
  have g := S.X.toRingedSpace.isUnit_of_isUnit_germ ⊤ (S.gamma.symm a) (fun x _ => by
    change IsUnit (S.X.germOs _ _ _ _)
    rw [germ_gamma]
    exact h x)
  exact (S.gamma.apply_symm_apply a) ▸ g.map S.gamma

lemma glob_log : S.glob.log.IsLog :=
  S.isLog.over _

lemma evGlob_alpha (m : S.glob.M) (x : S.X) :
    S.evGlob x (S.glob.α m) = S.α x ((S.chartGlob.stalk x).map m) := rfl

lemma glob_inj (i : S.log.Injective) : Function.Injective S.glob.α :=
  fun _ _ e => Sheets.Hom.ext (funext fun x => funext fun _ =>
    i x (congrArg (S.evGlob x) e))

lemma mem_glob (i : S.log.Injective) (a : S.glob.A) :
    a ∈ Set.range S.glob.α ↔ ∀ x, S.evGlob x a ∈ Set.range (S.α x) := by
  refine ⟨?_,fun h => ?_⟩
  · rintro ⟨m,rfl⟩ x
    exact ⟨_,(S.evGlob_alpha m x).symm⟩
  choose m hm using h
  have e : S.log.raw m = fun x => S.evGlob x a := funext hm
  exact ⟨S.log.sheets.mkGlobal m
    (Sheets.global_of_regAt (fun x => i.regAt_iff.mpr (by
      rw [e]
      exact (S.glob_regOn a).to𝒪 trivial))), S.glob_ext hm⟩

variable (X : Scheme.{0})

lemma mem_units_glob (a : (units X).glob.A) :
    a ∈ Set.range (units X).glob.α ↔ IsUnit a := by
  rw [(units X).mem_glob (units_injective X), (units X).isUnit_glob]
  exact forall_congr' (fun _ => Iff.rfl)

lemma mem_divisorial_glob (U : Set X) (a : (divisorial X U).glob.A) :
    a ∈ Set.range (divisorial X U).glob.α ↔
      ∀ x ∈ U, IsUnit ((divisorial X U).evGlob x a) := by
  rw [mem_glob _ (divisorial_injective X U)]
  refine ⟨fun h x hx => ?_,fun h x => ?_⟩
  · obtain ⟨m,e⟩ := h x
    rw [← e]
    exact trivialAt_divisorial X hx m
  · have hr := (divisorial X U).glob_regOn a (x := x) trivial
    exact ⟨⟨_,(mem_divisorialSub X U hr).mpr (Filter.Eventually.of_forall h)⟩, rfl⟩

lemma mem_divisorial_glob_range {Y : Scheme} (f : Y ⟶ X)
    (a : (divisorial X (Set.range f)).glob.A) :
    a ∈ Set.range (divisorial X (Set.range f)).glob.α ↔
      IsUnit (f.appTop ((divisorial X (Set.range f)).gamma.symm a)) := by
  rw [mem_divisorial_glob, Set.forall_mem_range]
  rw [← isUnit_map_iff (units Y).gamma, isUnit_glob]
  refine forall_congr' fun y => ?_
  rw [← isUnit_map_iff (f.mapOs y), ← germ_gamma]
  exact iff_of_eq (congrArg IsUnit (f.mapOs_germOs ⊤ y trivial _))

end OAI.NumberTheory.Transcendence.LogSch
