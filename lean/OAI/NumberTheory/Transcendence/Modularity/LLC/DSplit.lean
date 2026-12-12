module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.BAPI
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
public import Mathlib.AlgebraicGeometry.Morphisms.Integral


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Split

open Arith Arith.Local

/-! ## The volume index scheme -/

variable (q : Nat.Primes) (m : Lvl) (R : Type) [CommRing R]

abbrev Index := ∐ fun _ : Vol m (OBar q) => Sp R

namespace Index

def π : Index q m R ⟶ Sp R := Sigma.desc (fun _ => 𝟙 _)

variable {q m R}

@[reassoc (attr := simp)] lemma ι_π (ε : Vol m (OBar q)) :
    Sigma.ι _ ε ≫ π q m R = 𝟙 _ := Sigma.ι_comp_desc _ _

instance : Etale (π q m R) := by
  have : IsZariskiLocalAtSource @Etale.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun _ => inferInstance

instance : IsFinite (π q m R) := by
  classical
  let A := Vol m (OBar q) → R
  have he : π q m R = sigmaSpec (fun _ => .of R) ≫ Sp.map (algebraMap R A) := by
    apply Sigma.hom_ext
    intro i
    rw [ι_π, ι_sigmaSpec_assoc]
    change _ = Sp.map _ ≫ _
    rw [← Sp.map_comp]
    exact Sp.map_id.symm
  rw [he]
  have : IsFinite (Sp.map (algebraMap R A)) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  infer_instance

def eps (x : Index q m R) : Vol m (OBar q) := ((sigmaMk _).symm x).fst

@[simp] lemma eps_ι (ε : Vol m (OBar q)) (x : Sp R) :
    eps (Sigma.ι (fun _ => Sp R) ε x) = ε := by
  rw [eps, ← sigmaMk_mk, Homeomorph.symm_apply_apply]

lemma exists_ι (x : Index q m R) :
    ∃ ε y, Sigma.ι (fun _ => Sp R) ε y = x :=
  (sigmaOpenCover _).exists_eq x

section
variable {A : Type} [CommRing A] [IsLocalRing A]

lemma pt_eq (x : (Index q m R).pt A) :
    (Sigma.ι (fun _ => Sp R) (eps x.support)).pt ((π q m R).pt x) = x := by
  obtain ⟨ε, he⟩ := exists_ι x.support
  have : IsOpenImmersion (Sigma.ι (fun _ => Sp R) ε) :=
    (sigmaOpenCover (fun _ : Vol m (OBar q) => Sp R)).map_prop ε
  obtain ⟨y, rfl⟩ := (Scheme.pt.mem_range_pt_iff (Sigma.ι _ ε) x).mpr he
  rw [Scheme.pt.support_pt, eps_ι, ← Scheme.pt.pt_comp _ (π ..), ι_π, Scheme.pt.pt_id]

lemma pt_ext {x y : (Index q m R).pt A}
    (hπ : (π q m R).pt x = (π q m R).pt y)
    (h : eps x.support = eps y.support) : x = y :=
  (pt_eq x).symm.trans (by rw [hπ, h, pt_eq])

end

lemma hom_ext {T : Scheme.{0}} {f g : T ⟶ Index q m R}
    (hπ : f ≫ π q m R = g ≫ π q m R)
    (h : ∀ x, eps (f x) = eps (g x)) : f = g := by
  refine Scheme.Hom.ext_ptOs _ _ fun x => pt_ext ?_ ?_
  · rw [← Scheme.pt.pt_comp, hπ, Scheme.pt.pt_comp]
  · simp [h]

section
variable {n : Lvl} {S : Type} [CommRing S]
  (θ : Vol m (OBar q) → Vol n (OBar q)) (g : S →+* R)

def map : Index q m R ⟶ Index q n S :=
  Sigma.desc fun ε => Sp.map g ≫ Sigma.ι (fun _ => Sp S) (θ ε)

@[reassoc (attr := simp)] lemma ι_map (ε) :
    Sigma.ι _ ε ≫ map θ g = Sp.map g ≫ Sigma.ι (fun _ => Sp S) (θ ε) := Sigma.ι_comp_desc _ _

@[reassoc (attr := simp)] lemma map_π :
    map θ g ≫ π q n S = π q m R ≫ Sp.map g := by apply Sigma.hom_ext; simp

@[simp] lemma eps_map (x : Index q m R) : eps (map θ g x) = θ (eps x) := by
  obtain ⟨_,_,rfl⟩ := exists_ι x
  rw [eps_ι, ← Scheme.Hom.comp_apply, ι_map, Scheme.Hom.comp_apply, eps_ι]

lemma isPullback_map :
    IsPullback (map id g) (π q m R) (π q m S) (Sp.map g) := by
  refine IsPullback.flip (IsPullback.of_localPt (map_π ..).symm ?_ ?_)
  · intro A _ _ x y hπ hm
    refine pt_ext hπ ?_
    simpa using congrArg (fun z => eps z.support) hm
  · intro A _ _ x y h
    refine ⟨(Sigma.ι (fun _ => Sp R) (eps y.support)).pt x, ?_, ?_⟩
    · rw [← Scheme.pt.pt_comp, ι_π, Scheme.pt.pt_id]
    · rw [← Scheme.pt.pt_comp, ι_map, Scheme.pt.pt_comp, h, id_eq, pt_eq]

end

variable (q m R) [Algebra (OBar q) R]

variable {q m} in
def leg (ε : Vol m (OBar q)) : Sp R ⟶ Fiber (Sp (Cyclo m)) R :=
  (Fiber.point (ε.map (algebraMap _ R)).pt (.id _)).hom

def chart : Index q m R ⟶ Fiber (Sp (Cyclo m)) R :=
  Sigma.desc (leg R)

@[reassoc (attr := simp)] lemma chart_snd :
    chart q m R ≫ Fiber.snd _ _ = π q m R := by
  apply Sigma.hom_ext
  intro ε
  simp only [chart, Sigma.ι_comp_desc_assoc, leg, Fiber.point_id_snd, ι_π]

instance : IsFinite (chart q m R) :=
  have : IsFinite (chart q m R ≫ Fiber.snd _ _) := by rw [chart_snd]; infer_instance
  IsFinite.of_comp _ (Fiber.snd _ _)

def vol : Index q m R ⟶ Sp (Cyclo m) := chart q m R ≫ Fiber.fst _ _

variable {q m}

@[reassoc] lemma ι_vol (ε : Vol m (OBar q)) :
    Sigma.ι _ ε ≫ vol q m R = (ε.map (algebraMap _ R)).pt.hom := by
  rw [vol, chart, Sigma.ι_comp_desc_assoc]
  exact congrArg Scheme.pt.hom (Fiber.fst_point ..)

lemma vol_K_surj :
    Function.Surjective (Vol.map (n := m.val) (algebraMap (OBar q) (Qpbar q))) := by
  intro ε
  have h : ‖ε.val‖ ≤ 1 := by
    by_contra! h
    have hf := one_lt_pow₀ h (NeZero.ne m.val)
    rw [← norm_pow, ε.pow_order, norm_one] at hf
    exact lt_irrefl _ hf
  refine ⟨⟨⟨_, h⟩, ?_⟩, Vol.ext rfl⟩
  refine Polynomial.IsRoot.of_map (f := algebraMap (OBar q) (Qpbar q)) ?_
    Subtype.val_injective
  rw [Polynomial.map_cyclotomic]
  exact ε.root

instance : IsIso (chart q m (Qpbar q)) := by
  have : Etale (Fiber.snd (Sp (Cyclo m)) (Qpbar q)) :=
    Vol.etale (isUnit_iff_ne_zero.mpr (NeZero.ne _))
  have (ε : Vol m (OBar q)) : IsOpenImmersion (leg (Qpbar q) ε) := by
    have : MorphismProperty.HasOfPostcompProperty @IsOpenImmersion.{0} @Etale :=
      (MorphismProperty.hasOfPostcompProperty_iff_le_diagonal
        (P := @IsOpenImmersion.{0}) (Q := @Etale.{0})).mpr
        (fun _ _ f _ => inferInstanceAs (IsOpenImmersion (pullback.diagonal f)))
    refine MorphismProperty.of_postcomp @IsOpenImmersion (W' := @Etale) _ (Fiber.snd _ _) inferInstance ?_
    rw [leg, Fiber.point_id_snd]
    infer_instance
  rw [isIso_iff_isOpenImmersion_and_surjective]
  constructor
  · refine isOpenImmersion_sigmaDesc _ _ ?_
    intro ε ε' hne
    refine Set.disjoint_iff_forall_ne.mpr ?_
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
    apply hne
    apply Vol.map_injective (algebraMap (OBar q) (Qpbar q))
    apply Vol.ofVol_injective
    rw [Subsingleton.elim x (IsLocalRing.closedPoint _),
      Subsingleton.elim y (IsLocalRing.closedPoint _)] at he
    exact he
  · refine ⟨fun x => ?_⟩
    obtain ⟨v, rfl⟩ := Vol.ofVol_surjective x
    obtain ⟨ε, rfl⟩ := vol_K_surj v
    refine ⟨Sigma.ι (fun _ => Sp _) ε (IsLocalRing.closedPoint _), ?_⟩
    change (Sigma.ι (fun _ : Vol m (OBar q) => Sp (Qpbar q)) ε ≫ chart q m (Qpbar q))
      (IsLocalRing.closedPoint (Qpbar q) : Sp (Qpbar q)) = _
    rw [chart, Sigma.ι_comp_desc]
    rfl

end Index

/-! ## Split model -/

variable [Algebra (OBar q) R]

/-- Model split according to integral volumes. -/
def Z := pullback (volume m) (Index.vol q m R)

def fst : Z q m R ⟶ X m := pullback.fst _ _
def idx : Z q m R ⟶ Index q m R := pullback.snd _ _
def π : Z q m R ⟶ Sp R := idx q m R ≫ Index.π q m R

lemma sq : IsPullback (fst q m R) (idx q m R) (volume m) (Index.vol q m R) :=
  .of_hasPullback _ _

instance : IsProper (π q m R) :=
  have : IsProper (idx q m R) := MorphismProperty.of_isPullback (P := @IsProper) (sq ..) inferInstance
  inferInstanceAs (IsProper (_ ≫ _))

def forget : Z q m R ⟶ Fiber (X m) R := Fiber.lift (fst q m R) (π q m R)

@[reassoc (attr := simp)] lemma forget_fst : forget q m R ≫ Fiber.fst _ _ = fst q m R :=
  Fiber.lift_fst _ _

@[reassoc (attr := simp)] lemma forget_snd : forget q m R ≫ Fiber.snd _ _ = π q m R :=
  Fiber.lift_snd _ _

lemma forget_sq : IsPullback (forget q m R) (idx q m R) (Fiber.xmap R (volume m)) (Index.chart q m R) := by
  refine IsPullback.of_right ?_ (Fiber.hom_ext ?_ ?_) (Fiber.isPullback_xmap ..).flip
  · rw [forget_fst]
    exact sq ..
  · simpa [Fiber.xmap, Index.vol] using (sq q m R).w
  · simp [Fiber.xmap, π]

instance : IsFinite (forget q m R) :=
  MorphismProperty.of_isPullback (P := @IsFinite) (forget_sq ..).flip inferInstance

instance : IsIso (forget q m (Qpbar q)) :=
  MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms _) (forget_sq ..).flip
    (inferInstanceAs (IsIso _))

variable {q m R}

def eps (x : Z q m R) := Index.eps (idx _ _ _ x)

lemma hom_ext {T : Scheme.{0}} {f g : T ⟶ Z q m R}
    (hf : f ≫ fst q m R = g ≫ fst q m R)
    (hπ : f ≫ π q m R = g ≫ π q m R)
    (h : ∀ x, eps (f x) = eps (g x)) : f = g :=
  (sq ..).hom_ext hf (Index.hom_ext (by simpa [π] using hπ)
    (fun x => by rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]; exact h x))

/-! ## Maps -/

section

variable {n : Lvl} {S : Type} [CommRing S] [Algebra (OBar q) S]

structure ArrowData (q : Nat.Primes) (m n : Lvl) (R S : Type) [CommRing R] [CommRing S]
    [Algebra (OBar q) R] [Algebra (OBar q) S] where
  f : X m ⟶ X n
  θ : Vol m (OBar q) → Vol n (OBar q)
  g : S →+* R
  c : Sp (Cyclo m) ⟶ Sp (Cyclo n)
  wf : f ≫ volume n = volume m ≫ c
  wg (ε : Vol m (OBar q)) :
    Sp.map g ≫ ((θ ε).map (algebraMap _ S)).pt.hom =
    (ε.map (algebraMap _ R)).pt.hom ≫ c

namespace ArrowData

variable (d : ArrowData q m n R S)

lemma wi : Index.map d.θ d.g ≫ Index.vol q n S = Index.vol q m R ≫ d.c := by
  apply Sigma.hom_ext
  simp [Index.ι_vol, Index.ι_vol_assoc, d.wg]

include d

def map : Z q m R ⟶ Z q n S :=
  (sq ..).lift (fst q m R ≫ d.f) (idx q m R ≫ Index.map d.θ d.g)
    (by rw [Category.assoc, d.wf, Category.assoc, d.wi, (sq ..).w_assoc])

@[reassoc] lemma map_fst : d.map ≫ fst q n S = fst q m R ≫ d.f := (sq ..).lift_fst ..

@[reassoc] lemma map_idx : d.map ≫ idx q n S = idx q m R ≫ Index.map d.θ d.g :=
  (sq ..).lift_snd ..

@[reassoc] lemma map_π : d.map ≫ π q n S = π q m R ≫ Sp.map d.g := by
  simp [π, d.map_idx_assoc]

lemma eps_map (x) : eps (d.map x) = d.θ (eps x) := by
  rw [eps, ← Scheme.Hom.comp_apply, d.map_idx, Scheme.Hom.comp_apply, Index.eps_map, eps]

lemma map_forget : d.map ≫ forget q n S = forget q m R ≫ Fiber.map d.f d.g := by
  apply Fiber.hom_ext <;> simp [d.map_fst, d.map_π]

end ArrowData

end

section
variable (q m R)

def baseData : ArrowData q m m R (OBar q) where
  f := 𝟙 _
  θ := id
  g := algebraMap _ _
  c := 𝟙 _
  wf := by simp
  wg ε := by
    rw [Category.comp_id, id_eq, show algebraMap (OBar q) (OBar q) = RingHom.id _ from rfl, Vol.map_id, ← Vol.pt_map]; rfl

def base : Z q m R ⟶ Z q m (OBar q) := (baseData q m R).map

@[reassoc (attr := simp)] lemma base_fst : base q m R ≫ fst _ _ _ = fst _ _ _ :=
  ((baseData q m R).map_fst).trans (Category.comp_id _)

@[reassoc (attr := simp)] lemma base_π :
    base q m R ≫ π _ _ _ = π _ _ _ ≫ Sp.map (algebraMap _ _) :=
  (baseData q m R).map_π

@[simp] lemma eps_base (x) : eps (base q m R x) = eps x :=
  (baseData q m R).eps_map x

@[reassoc] lemma base_forget : base q m R ≫ forget _ _ _ = forget _ _ _ ≫ Fiber.base _ _ _ :=
  (baseData q m R).map_forget

lemma base_sq : IsPullback (base q m R) (π _ _ _) (π _ _ _) (Sp.map (algebraMap _ _)) := by
  have h : IsPullback (base q m R) (idx _ _ _) (idx _ _ _) (Index.map id (algebraMap _ _)) := by
    refine IsPullback.of_right ?_ (baseData q m R).map_idx (sq ..)
    have e : Index.map id (algebraMap _ R) ≫ Index.vol q m (OBar q) = Index.vol q m R :=
      (baseData q m R).wi.trans (Category.comp_id _)
    rw [base_fst, e]
    exact sq ..
  exact h.paste_vert (Index.isPullback_map _)

end

variable {n l : Lvl} {g g' : GLAd}

section
variable (q R)

def moveData (h : Dom m n g) : ArrowData q n m R R where
  f := move h
  θ ε := angle m g • ε.reduce h.le
  g := .id _
  c := Vol.power h.le (angle m g)
  wf := move_volume h
  wg ε := by
    rw [Vol.map_smul, Vol.map_reduce, Sp.map_id, Category.id_comp, ← Vol.power_pt]; rfl

def mv (h : Dom m n g) : Z q n R ⟶ Z q m R := (moveData q R h).map

@[reassoc (attr := simp)] lemma mv_fst (h : Dom m n g) :
    mv q R h ≫ fst _ _ _ = fst _ _ _ ≫ move h :=
  (moveData q R h).map_fst

@[reassoc (attr := simp)] lemma mv_π (h : Dom m n g) : mv q R h ≫ π _ _ _ = π _ _ _ :=
  (moveData q R h).map_π.trans (by simp [moveData])

@[simp] lemma eps_mv (h : Dom m n g) (x) :
    eps (mv q R h x) = angle m g • (eps x).reduce h.le := (moveData q R h).eps_map x

@[reassoc] lemma mv_forget (h : Dom m n g) :
    mv q R h ≫ forget _ _ _ = forget _ _ _ ≫ Fiber.xmap _ (move h) :=
  (moveData q R h).map_forget

@[reassoc] lemma mv_base (h : Dom m n g) :
    mv q R h ≫ base q m R = base q n R ≫ mv _ _ h := by
  apply hom_ext <;> simp

@[reassoc] lemma mv_comp (h : Dom m n g) (h' : Dom l m g') :
    mv q R h ≫ mv q R h' = mv q R (h.mul h') := by
  apply hom_ext
  · simp [move_comp]
  · simp
  · simp [Vol.reduce_smul, reduce_angle, mul_comm (angle l g), mul_smul]

lemma mv_trivial (h : Dom m m g) (hk : g ∈ K m) : mv q R h = 𝟙 _ := by
  apply hom_ext
  · simp [move_trivial h hk]
  · simp
  · simp [angle_Kp hk]

end

instance (priority := low) compatSelf :
    GMapCompatible q (OBar q) (OBar q) := ⟨fun _ _ => rfl⟩

section
variable (m R) [MulSemiringAction (GQp q) R] [GMapCompatible q (OBar q) R]

def galData (σ : GQp q) : ArrowData q m m R R where
  f := 𝟙 _
  θ ε := ε.map (gMap _ σ⁻¹)
  g := gMap R σ
  c := 𝟙 _
  wf := by simp
  wg ε := by
    rw [Category.comp_id]
    change (Scheme.pt.map _ (gMap R σ)).hom = _
    rw [Vol.pt_map, Vol.map_map, Vol.map_map, ← algebraMap_gMap, RingHom.comp_assoc,
      ← gMap_mul, mul_inv_cancel, gMap_one, RingHom.comp_id]

def gal (σ : GQp q) : Z q m R ⟶ Z q m R := (galData m R σ).map

@[reassoc (attr := simp)] lemma gal_fst (σ : GQp q) : gal m R σ ≫ fst _ _ _ = fst _ _ _ :=
  (galData m R σ).map_fst.trans (Category.comp_id _)

@[reassoc (attr := simp)] lemma gal_π (σ : GQp q) :
    gal m R σ ≫ π _ _ _ = π _ _ _ ≫ Sp.map (gMap R σ) :=
  (galData m R σ).map_π

@[simp] lemma eps_gal (σ : GQp q) (x) :
    eps (gal m R σ x) = (eps x).map (gMap _ σ⁻¹) := (galData m R σ).eps_map x

@[reassoc] lemma gal_forget (σ : GQp q) :
    gal m R σ ≫ forget _ _ _ = forget _ _ _ ≫ Fiber.gal _ _ σ :=
  (galData m R σ).map_forget

@[reassoc] lemma gal_base (σ : GQp q) :
    gal m R σ ≫ base q m R = base q m R ≫ gal _ _ σ := by
  apply hom_ext
  · simp
  · simp only [Category.assoc, gal_π, base_π, gal_π_assoc, base_π_assoc]
    rw [← Sp.map_comp, ← Sp.map_comp, algebraMap_gMap]
  · simp

end

/-! ## Generic fiber -/

variable (q m)

abbrev ZO := Z q m (OBar q)
abbrev Zk := Z q m (kBar q)
abbrev U := Fiber (X m) (Qpbar q)

def j : U q m ⟶ ZO q m := inv (forget q m (Qpbar q)) ≫ base _ _ _

@[reassoc] lemma forget_j : forget q m (Qpbar q) ≫ j q m = base _ _ _ := by simp [j]

@[reassoc] lemma j_forget : j q m ≫ forget _ _ _ = Fiber.base _ _ _ := by
  rw [j, Category.assoc, base_forget, IsIso.inv_hom_id_assoc]

lemma j_sq : IsPullback (j q m) (Fiber.snd _ _) (π _ _ _) (Sp.map (algebraMap _ _)) := by
  refine (base_sq q m (Qpbar q)).of_iso (asIso (forget q m _)) (.refl _) (.refl _) (.refl _) ?_ ?_ ?_ ?_
  · simp [forget_j]
  all_goals simp

instance : IsOpenImmersion (j q m) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (j_sq ..).flip inferInstance

@[reassoc] lemma j_mv (h : Dom m n g) :
    Fiber.xmap _ (move h) ≫ j q m = j q n ≫ mv _ _ h := by
  rw [← cancel_epi (forget q n (Qpbar q)), ← mv_forget_assoc, forget_j, forget_j_assoc, mv_base]

@[reassoc] lemma j_gal (σ : GQp q) :
    Fiber.gal _ _ σ ≫ j q m = j q m ≫ gal _ _ σ := by
  rw [← cancel_epi (forget q m (Qpbar q)), ← gal_forget_assoc, forget_j, forget_j_assoc, gal_base]

def project : ZO q m ⟶ whole q m :=
  forget _ _ _ ≫ Fiber.base _ _ _

instance : IsIntegralHom (project q m) :=
  have : IsIntegralHom (Fiber.base (X m) (UR q) (OBar q)) :=
    Fiber.bmap_property @IsIntegralHom _ _ (IsIntegralHom.SpecMap_iff.mpr
      (algebraMap_isIntegral_iff.mpr inferInstance))
  inferInstanceAs (IsIntegralHom (_ ≫ _))

@[reassoc] lemma j_project : j q m ≫ project q m = Fiber.base _ _ _ := by
  rw [project, j_forget_assoc, Fiber.base_base]

@[reassoc] lemma mv_project (h : Dom m n g) :
    mv _ _ h ≫ project q m = project q n ≫ wholeMove q h := by
  rw [project, project, mv_forget_assoc, Fiber.xmap_base, Category.assoc]

/-- Smooth outside the SS set. -/
lemma smoothAt [Strata] (hm : Safe q m) {x : ZO q m}
    (hx : project q m x ∉ wholeSS q m) :
    (π q m (OBar q)).SmoothAt x := by
  have h := (forget_sq q m (OBar q)).paste_horiz
    (Fiber.isPullback_both (volume m) (algebraMap (UR q) (OBar q))).flip
  exact (Scheme.Hom.SmoothAt.baseChange h (smooth_whole hm (.inr hx))).comp (by exact Scheme.Hom.smoothAt ..)

end OAI.NumberTheory.Transcendence.Modularity.LLC.Split
