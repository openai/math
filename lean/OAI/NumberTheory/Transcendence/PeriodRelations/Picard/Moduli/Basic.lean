module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.NeronSeveri
public import OAI.NumberTheory.Transcendence.Geo.QC.CohBC
public import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC

/-!
# A few tools

Work over the given field (`Base`), varying the base of a family.
The family lives on `prod X T`. We use a neighborhood filter to
implement "after shrinking".
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
open CategoryTheory Limits AlgebraicGeometry

variable {k : Type} [Field k]

variable {T U V : Base k} (X : SchFT k)

abbrev Point := star k ⟶ base X.π

@[simp, reassoc] theorem act_fst (f : T ⟶ U) :
    act X f ≫ fst X U = fst X T := pullback.lift_fst ..

@[simp, reassoc] theorem act_snd (f : T ⟶ U) :
    act X f ≫ snd X U = snd X T ≫ f.left := pullback.lift_snd ..

@[simp] theorem act_id : act X (𝟙 T) = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [act_fst, Category.id_comp]
  · rw [act_snd, Category.id_comp, Over.id_left, Category.comp_id]

theorem act_comp (f : T ⟶ U) (g : U ⟶ V) :
    act X (f ≫ g) = act X f ≫ act X g := by
  apply pullback.hom_ext
  · rw [Category.assoc, act_fst, act_fst, act_fst]
  · rw [Category.assoc, act_snd, act_snd, act_snd_assoc, Over.comp_left]

theorem act_pb (f : T ⟶ U) : IsPullback (act X f) (snd X T) (snd X U) f.left :=
  IsPullback.of_right (by
    rw [act_fst, Over.w]
    exact .of_hasPullback ..) (act_snd ..) (.of_hasPullback ..)

variable {X}

/-- Constant section at a point of X. -/
def sec (y : Point X) (T : Base k) : T.left ⟶ prod X T :=
  pullback.lift (T.hom ≫ y.left) (𝟙 _) (by
    rw [Category.assoc, Category.id_comp, show y.left ≫ X.π = _ from Over.w y]
    exact Category.comp_id _)

@[simp] theorem sec_fst (y : Point X) : sec y T ≫ fst X T = T.hom ≫ y.left :=
  pullback.lift_fst ..

@[simp] theorem sec_snd (y : Point X) : sec y T ≫ snd X T = 𝟙 _ :=
  pullback.lift_snd ..

theorem sec_act (y : Point X) (f : T ⟶ U) :
    sec y T ≫ act X f = f.left ≫ sec y U := by
  apply pullback.hom_ext
  · rw [Category.assoc, act_fst, sec_fst, Category.assoc, sec_fst, Over.w_assoc]
  · rw [Category.assoc, act_snd, ← Category.assoc, sec_snd, Category.id_comp,
      Category.assoc, sec_snd, Category.comp_id]

theorem openLift (g : U ⟶ T) [IsOpenImmersion g.left] (f : V ⟶ T)
    (h : Set.range f.left ⊆ Set.range g.left) : ∃ i : V ⟶ U, i ≫ g = f :=
  ⟨Over.homMk (IsOpenImmersion.lift _ _ h) (by
    rw [← Over.w g, IsOpenImmersion.lift_fac_assoc, Over.w]), by
      ext : 1; exact IsOpenImmersion.lift_fac ..⟩

/-- Zariski neighborhood, presented as a spectrum. -/
structure Nbd (T : Base k) (x : T.left) where
  R : Type
  [inst : CommRing R]
  p : Sp R ⟶ Sp k
  j : base p ⟶ T
  [isOpenImmersion : IsOpenImmersion j.left]
  mem : x ∈ Set.range j.left

namespace Nbd

attribute [instance] inst isOpenImmersion

variable {x : T.left}

instance : Preorder (Nbd T x) where
  le n m := Set.range m.j.left ⊆ Set.range n.j.left
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h g := Set.Subset.trans g h

theorem small (W : T.left.Opens) (hx : x ∈ W) :
    ∃ n : Nbd T x, Set.range n.j.left ⊆ W := by
  obtain ⟨A,hA,hxA,h⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.left.isBasis_affineOpens hx
  change IsAffineOpen A at hA
  let j : base (hA.fromSpec ≫ T.hom) ⟶ T := Over.homMk hA.fromSpec rfl
  have hj : j.left = hA.fromSpec := rfl
  have : IsOpenImmersion j.left := by rw [hj]; infer_instance
  have hr : Set.range j.left = A := hA.range_fromSpec
  exact ⟨{ R := Γ(T.left, A), p := _, j := j, mem := hr.symm ▸ hxA },
    show Set.range j.left ⊆ W by rw [hr]; exact h⟩

instance : Nonempty (Nbd T x) := ⟨(small ⊤ (x:=x) trivial).choose⟩
instance : IsDirectedOrder (Nbd T x) := ⟨by
  intro n m
  obtain ⟨l,hl⟩ := small (n.j.left.opensRange ⊓ m.j.left.opensRange) ⟨n.mem,m.mem⟩
  exact ⟨l, fun _ h => (hl h).1, fun _ h => (hl h).2⟩⟩

theorem lift {n m : Nbd T x} (h : n ≤ m) :
    ∃ i : base m.p ⟶ base n.p, i ≫ n.j = m.j := openLift _ _ h

open Filter

theorem eventually_lift (n : Nbd T x) :
    ∀ᶠ m : Nbd T x in atTop, ∃ i : base m.p ⟶ base n.p, i ≫ n.j = m.j :=
  (eventually_ge_atTop n).mono fun _ h => lift h

theorem shrink (f : U ⟶ T) [IsOpenImmersion f.left] (V : Set U.left) (h : IsOpen V)
    (hx : x ∈ f.left '' V) :
    ∀ᶠ m : Nbd T x in atTop, ∃ i : base m.p ⟶ U, i ≫ f = m.j ∧ Set.range i.left ⊆ V := by
  obtain ⟨n,hn⟩ := small ⟨_,f.left.isOpenEmbedding.isOpenMap _ h⟩ hx
  filter_upwards [eventually_ge_atTop n] with m hm
  have hv : Set.range m.j.left ⊆ f.left '' V := Set.Subset.trans hm hn
  obtain ⟨i, hi⟩ := openLift f m.j (hv.trans (Set.image_subset_range ..))
  refine ⟨i, hi, ?_⟩
  rw [← hi] at hv
  rintro _ ⟨z,rfl⟩
  obtain ⟨_, ha, e⟩ := hv (Set.mem_range_self z)
  rw [Over.comp_left, Scheme.Hom.comp_apply] at e
  exact f.left.isOpenEmbedding.injective e ▸ ha

end Nbd

variable {K : Type} [Field K] {s : Sp K ⟶ Sp k}

def center (t : base s ⟶ T) : T.left := t.left (default : Sp K)

theorem center_comp (t : base s ⟶ T) (f : T ⟶ U) : center (t ≫ f) = f.left (center t) := rfl

theorem range_center (t : base s ⟶ T) : Set.range t.left = {center t} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨_,rfl⟩)
  rintro _ ⟨a,rfl⟩
  exact congrArg t.left (Subsingleton.elim _ _)

theorem Nbd.liftPt {t : base s ⟶ T} (n : Nbd T (center t)) :
    ∃ i : base s ⟶ base n.p, i ≫ n.j = t :=
  openLift _ _ (by rw [range_center]; exact Set.singleton_subset_iff.mpr n.mem)

instance [IsLocallyNoetherian T.left] {x} (n : Nbd T x) : IsNoetherianRing n.R :=
  (@isLocallyNoetherian_Spec (.of n.R)).mp (isLocallyNoetherian_of_isOpenImmersion n.j.left)

variable {A B : Type} [CommRing A] [CommRing B] {a : Sp A ⟶ Sp k} {b : Sp B ⟶ Sp k}

/-- Ring map corresponding to the morphism. -/
abbrev coeff (i : base b ⟶ base a) : A →+* B := Sp.pre i.left

def basic (x : A) : (Sp A).Opens := PrimeSpectrum.basicOpen x

theorem range_basic (i : base b ⟶ base a) (x : A) :
    (Set.range i.left ⊆ (basic x : Set (Sp A))) ↔ IsUnit (coeff i x) := by
  have e : Sp.map (coeff i) = i.left := Sp.map_pre _
  rw [← e, Set.range_subset_iff]
  change (∀ p : PrimeSpectrum B, coeff i x ∉ p.asIdeal) ↔ _
  constructor
  · rintro h
    contrapose! h
    obtain ⟨I,hI,hx⟩ := exists_max_ideal_of_mem_nonunits (show coeff i x ∈ nonunits B from h)
    exact ⟨⟨I,hI.isPrime⟩,hx⟩
  · exact fun h p hmem => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem h)

open Filter in
theorem Nbd.shrink_basic {t : base s ⟶ T} (n : Nbd T (center t))
    (l : base s ⟶ base n.p) (hl : l ≫ n.j = t) (x : n.R) (hx : coeff l x ≠ 0) :
    ∀ᶠ m : Nbd T (center t) in atTop,
      ∃ i : base m.p ⟶ base n.p, i ≫ n.j = m.j ∧ IsUnit (coeff i x) := by
  have w : center t ∈ n.j.left '' basic x :=
    ⟨center l, (range_basic l x).mpr (isUnit_iff_ne_zero.mpr hx) ⟨_,rfl⟩, by
      rw [← center_comp]; exact congrArg center hl⟩
  filter_upwards [shrink _ _ (basic x).isOpen w] with m hm
  obtain ⟨i,h,e⟩ := hm
  exact ⟨i,h,(range_basic i _).mp e⟩

/-! ### Linear algebra of shrinking -/
namespace Linear

open Function
variable {M N M' N' : Type}
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup M'] [AddCommGroup N']

theorem killed [Module.Finite A M] [Module K M']
    {σ : A →+* K} {i : M → M'} (h : IsBC σ i) (h' : Subsingleton M') :
    ∃ x, σ x ≠ 0 ∧ ∀ m : M, x • m = 0 := by
  let := σ.toAlgebra
  let p : PrimeSpectrum A := ⟨RingHom.ker σ, RingHom.ker_isPrime _⟩
  have : p.asIdeal.IsPrime := p.isPrime
  have : ¬Module.annihilator A M ≤ p.asIdeal := by
    rw [← Module.mem_support_iff_of_finite,
      Module.mem_support_iff_nontrivial_residueField_tensorProduct]
    let := (Ideal.ResidueField.lift p.asIdeal σ le_rfl
      (fun _ ha => isUnit_iff_ne_zero.mpr ha)).toAlgebra
    have : IsScalarTower A p.asIdeal.ResidueField K :=
      IsScalarTower.of_algebraMap_eq (fun _ => (Ideal.ResidueField.lift_algebraMap ..).symm)
    intro hw
    have bc : IsBC (algebraMap A K) i := h
    have : Nontrivial M' := ((TensorProduct.AlgebraTensorModule.cancelBaseChange
      A p.asIdeal.ResidueField K K M).trans bc.equiv).nontrivial_congr.mp inferInstance
    exact (not_nontrivial_iff_subsingleton.mpr h') this
  obtain ⟨x,hx,hp⟩ := Set.not_subset.mp this
  exact ⟨x,hp,Module.mem_annihilator.mp hx⟩

theorem vanishes [Module B M'] {σ : A →+* B} {i : M → M'} (h : IsBC σ i)
    {x} (hx : ∀ m : M, x • m = 0) (h' : IsUnit (σ x)) : Subsingleton M' := by
  refine subsingleton_of_forall_eq 0 (fun m => ?_)
  induction m using h.induction with
  | add _ _ a b => rw [a,b,add_zero]
  | smul s m =>
    have : i m = 0 := h'.smul_bijective.1 (by dsimp; rw [smul_zero, ← h.map_smul, hx, h.map_zero])
    rw [this,smul_zero]

/-- An isomorphism after inverting x, evidenced by an approximate inverse. -/
def IsoAfter (f : M →ₗ[A] N) (x : A) : Prop :=
  ∃ g : N →ₗ[A] M, (∀ n, f (g n) = x • n) ∧ ∀ m, g (f m) = x • m

section
variable {f : M →ₗ[A] N} [Module B M'] [Module B N']
  {σ : A →+* B} {i : M → M'} {j : N → N'}
  (hi : IsBC σ i) (hj : IsBC σ j)
  {f' : M' →ₗ[B] N'} (sq : ∀ m, f' (i m) = j (f m))
include hi hj sq

theorem base_inverse {x} (g : N →ₗ[A] M) (hg : ∀ n, f (g n) = x • n) :
    ∃ g' : N' →ₗ[B] M', (∀ n, g' (j n) = i (g n)) ∧ ∀ n, f' (g' n) = σ x • n := by
  let g' := hj.lift (hi.linearMap.comp g)
  have sg (n) : g' (j n) = i (g n) := hj.lift_apply _ _
  have e : f'.comp g' = σ x • LinearMap.id :=
    hj.ext (fun n => by rw [LinearMap.comp_apply, sg, sq, hg, hj.map_smul]; rfl)
  exact ⟨g', sg, DFunLike.congr_fun e⟩

theorem IsoAfter.bijective {x} (h : IsoAfter f x) (hx : IsUnit (σ x)) : Bijective f' := by
  obtain ⟨g,hr,hl⟩ := h
  obtain ⟨g',sg,rg⟩ := base_inverse hi hj sq g hr
  have e : g'.comp f' = σ x • LinearMap.id :=
    hi.ext (fun m => by rw [LinearMap.comp_apply, sq, sg, hl, hi.map_smul]; rfl)
  refine ⟨Injective.of_comp (f := g') (show Injective (g'.comp f') from ?_), ?_⟩
  · rw [e]
    exact hx.smul_bijective.1
  · intro n
    obtain ⟨n,rfl⟩ := hx.smul_bijective.2 n
    exact ⟨_,rg n⟩

theorem bijective_map (h : Bijective f) : Bijective f' := by
  let e := LinearEquiv.ofBijective f h
  have : IsoAfter f 1 :=
    ⟨e.symm.toLinearMap, fun n => (e.apply_symm_apply n).trans (one_smul _ _).symm,
      fun m => (e.symm_apply_apply m).trans (one_smul _ _).symm⟩
  exact this.bijective hi hj sq ((isUnit_one).map σ)
end

variable {f : M →ₗ[A] N} [Module K M'] [Module K N']
  {σ : A →+* K} {i : M → M'} {j : N → N'}
  (hi : IsBC σ i) (hj : IsBC σ j)
  {f' : M' →ₗ[K] N'} (sq : ∀ m, f' (i m) = j (f m)) [Module.Finite A N]
include hi hj sq

theorem approx_surjective (hf : Surjective f') :
    ∃ x, σ x ≠ 0 ∧ ∀ n, ∃ m, f m = x • n := by
  have h := IsBC.of_right_exact f f.range.mkQ f' (0 : N' →ₗ[K] Unit)
    hi.linearMap hj.linearMap 0 sq (fun _ => rfl)
    f.exact_map_mkQ_range f.range.mkQ_surjective
    (fun n => ⟨fun _ => hf n, fun _ => rfl⟩) (fun _ => ⟨0,rfl⟩) hi hj
  obtain ⟨x,hx,hc⟩ := killed h inferInstance
  refine ⟨x, hx, fun n => (f.exact_map_mkQ_range _).mp ?_⟩
  rw [map_smul,hc]

theorem isIsoAfter [Module.Finite A M] [Module.Projective A N] (hf : Bijective f') :
    ∃ x, σ x ≠ 0 ∧ IsoAfter f x := by
  obtain ⟨x, hx, hr⟩ := approx_surjective hi hj sq hf.2
  let e : N →ₗ[A] f.range := (x • (LinearMap.id : N →ₗ[A] N)).codRestrict _ hr
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f.rangeRestrict e
    (LinearMap.range_eq_top.mp f.range_rangeRestrict)
  have rg (n) : f (g n) = x • n := congrArg Subtype.val (DFunLike.congr_fun hg n)
  obtain ⟨g',sg,rg'⟩ := base_inverse hi hj sq g rg
  have sur : Surjective g' := by
    intro m
    obtain ⟨n,hn⟩ := (isUnit_iff_ne_zero.mpr hx).smul_bijective.2 (f' m)
    exact ⟨n, hf.1 ((rg' n).trans hn)⟩
  obtain ⟨y,hy,h⟩ := approx_surjective hj hi sg sur
  refine ⟨x*y, by rw [map_mul]; exact mul_ne_zero hx hy, y • g, ?_, ?_⟩
  · intro n
    rw [LinearMap.smul_apply, map_smul, rg, mul_smul, smul_comm]
  · intro m
    obtain ⟨n,hn⟩ := h m
    rw [LinearMap.smul_apply, ← map_smul, ← map_smul, ← hn, rg, map_smul, hn, mul_smul]

end Linear

variable {Y Z : Scheme.{0}}

/-- Sections of a line, as module over a given ring. -/
def S (_p : Y ⟶ Sp A) (L : Y.Line) := L.toMod.Sections

namespace S
variable {p : Y ⟶ Sp A} {L : Y.Line} {q : Z ⟶ Sp B} {M : Z.Line}

instance : AddCommGroup (S p L) := inferInstanceAs (AddCommGroup L.toMod.Sections)
instance : Module A (S p L) := Module.compHom L.toMod.Sections p.spSections

def raw : S p L →+ Y.Raw :=
  ⟨⟨fun (s : L.toMod.Sections) x => s x (), rfl⟩, fun _ _ => rfl⟩

theorem ext {s t : S p L} (h : raw s = raw t) : s = t :=
  Sheets.Hom.ext (funext fun x => funext fun _ => congrFun h x)

def mk (s : Y.Raw) (hs : L.Reg s) : S p L :=
  L.toMod.sheets.mkGlobal s (LineBundle.toMod_global.mpr hs)

theorem reg (s : S p L) : L.Reg (raw s) :=
  LineBundle.toMod_global.mp (Sheets.Hom.isGlobal s)

theorem raw_smul (x) (s : S p L) :
    raw (x • s) = p.spCoord x * raw s := rfl

@[simp] theorem raw_mk {s : Y.Raw} (hs : L.Reg s) :
    raw (mk (p:=p) s hs) = s := rfl

def pull (f : Z ⟶ Y) (e : f.lineMap L = M) : S p L → S q M :=
  (f.map𝒪.mapLineOfEq e).sections

@[simp] theorem raw_pull (f : Z ⟶ Y) (e : f.lineMap L = M) (s : S p L) :
    raw (pull (q:=q) f e s) = f.rawMap (raw s) := rfl

def pullLinear {q : Z ⟶ Sp A} (f : Z ⟶ Y)
    (w : f ≫ p = q) (e : f.lineMap L = M) : S p L →ₗ[A] S q M where
  toFun := pull f e
  map_add' := fun _ _ => ext (by rw [map_add, raw_pull, raw_pull, raw_pull, map_add, map_add])
  map_smul' := fun x _ => ext (by
    rw [RingHom.id_apply, raw_smul, raw_pull, raw_pull, raw_smul, map_mul,
      ← Scheme.Hom.comp_spCoord, w])

theorem pull_flat [CompactSpace Y] [QuasiSeparatedSpace Y]
    (f : Z ⟶ Y) {σ : A →+* B} (hσ : σ.Flat) (h : IsPullback f q p (Sp.map σ))
    (e : f.lineMap L = M) :
    IsBC σ (pull (p:=p) (q:=q) f e) :=
  (f.map𝒪.mapLineOfEq e).isBC_sections_flat h hσ L.qc (f.map𝒪.isBC_mapLineOfEq e)

instance [QC.CohFinite.{0}] [IsNoetherianRing A] [IsProjective p] :
    Module.Finite A (S p L) :=
  QC.FiniteFor.sections (QC.CohFinite.projective p) L.fp

instance [IsAffine Y] [Flat p] : Module.Flat A (S p L) := by
  let := Module.compHom (L.toMod.Sec ⊤) (p.spSec ⊤)
  have hFlat : Module.Flat A (L.toMod.Sec ⊤) :=
    (L.vb.flatOver p).flat_sec L.qc (isAffineOpen_top _)
  let := L.toMod.scalar p.spSections
  exact @Module.Flat.of_linearEquiv _ (L.toMod.Sec ⊤) _ _ _ _ _ _ hFlat (QC.MV.all A L.toMod.ab)

instance [IsAffine Y] [Flat p] [IsProjective p]
    [QC.CohFinite.{0}] [IsNoetherianRing A] : Module.Projective A (S p L) :=
  letI := Module.finitePresentation_of_finite A (S p L)
  Module.Flat.projective_of_finitePresentation

end S

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
