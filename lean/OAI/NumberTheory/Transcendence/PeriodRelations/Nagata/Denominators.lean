module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Ideal

/-!
# Opening up a morphism: affine denominator lemma

Let f : Y → X between affines, finite type, with f an open immersion over
a qc open U. We build a blowing-up ideal on X (unit over U) such that after
principalizing it, one can lift locally to Y wherever there is a point on
the strict transform. This uses denominators d cutting out opens over which
f is an isomorphism, along with numerators expressing generators of Γ(Y).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits Filter Topology
open AlgebraicGeometry.Scheme IdealSheafData

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing

noncomputable section

variable {X Y Z T : Scheme.{0}}

def pr (a : Γ(X, ⊤)) : X.IdealSheafData := ofIdealTop (Ideal.span {a})

lemma pr_fg (a : Γ(X, ⊤)) : (pr a).FG :=
  fun _ => Ideal.FG.map (Submodule.fg_span_singleton a) _

lemma pr_stalk (a : Γ(X, ⊤)) (x : X) :
    (pr a).stalk x = Ideal.span {X.germOs ⊤ x trivial a} := by
  obtain ⟨U,hx⟩ := IdealSheafData.exists_mem_affine x
  rw [← map_germOs_ideal _ U x hx, pr, ofIdealTop_ideal, map_germOs_res,
    Ideal.map_span, Set.image_singleton]

lemma pr_comap (a : Γ(X, ⊤)) (f : Y ⟶ X) :
    (pr a).comap f = pr (f.appTop a) := by
  refine ext_stalk fun y => ?_
  erw [stalk_comap, pr_stalk, Ideal.map_span, Set.image_singleton,
    f.mapOs_germOs, pr_stalk]
  rfl

lemma D_pr (a : Γ(X, ⊤)) : D (pr a) = X.basicOpen a := by
  ext x
  change x ∈ D (pr a) ↔ x ∈ X.basicOpen a
  rw [mem_D, pr_stalk, Ideal.span_singleton_eq_top]
  exact (X.mem_basicOpen a x trivial).symm

lemma pr_le_iff [IsAffine X] (a b : Γ(X, ⊤)) : pr a ≤ pr b ↔ b ∣ a := by
  change equivOfIsAffine.symm (Ideal.span {a}) ≤ equivOfIsAffine.symm (Ideal.span {b}) ↔ _
  exact (equivOfIsAffine (X := X)).symm.map_le_map_iff'.trans Ideal.span_singleton_le_span_singleton

lemma fg_iSup {ι : Type} [Finite ι] {I : ι → X.IdealSheafData}
    (h : ∀ i, (I i).FG) : (⨆ i, I i).FG := by
  let := Fintype.ofFinite ι
  rw [← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction fg_bot (fun _ h _ => FG.sup h) (fun i _ => h i)

lemma pull_iSup {ι : Type} (I : ι → X.IdealSheafData) (f : Y ⟶ X) :
    (⨆ i, I i).comap f = ⨆ i, (I i).comap f :=
  (show GaloisConnection (IdealSheafData.comap · f) (IdealSheafData.map · f) from fun _ _ =>
    le_map_iff_comap_le.symm).l_iSup

lemma numerator [IsAffine X] [IsAffine Y] (f : Y ⟶ X)
    {d : Γ(X, ⊤)} (h : IsIso (f ∣_ X.basicOpen d)) (z : Γ(Y, ⊤)) :
    ∃ (a : Γ(X, ⊤)) (n : ℕ), f.appTop a = f.appTop d ^ n * z := by
  have happ := (isIso_morphismRestrict_iff_isIso_app f ((isAffineOpen_top X).basicOpen d)).mp h
  have hw := (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _)
    ((isAffineOpen_top X).appBasicOpenIsoAwayMap f (isAffineOpen_top Y) d)).mp happ
  change IsIso _ at hw
  exact (IsLocalization.Away.map_surjective_iff (S := Γ(X, X.basicOpen d))
    (Q := Γ(Y, Y.basicOpen (f.appTop d))) f.appTop.hom d).mp
    ((ConcreteCategory.isIso_iff_bijective _).mp hw).2 z

lemma factor (p : Y ⟶ X) (j : Z ⟶ X) [IsOpenImmersion j]
    (h : ∀ y, p y ∈ j.opensRange) : ∃ g : Y ⟶ Z, g ≫ j = p :=
  ⟨_, IsOpenImmersion.lift_fac j p (by rintro _ ⟨y,rfl⟩; exact h y)⟩

lemma factor_open (p : Y ⟶ X) (U : X.Opens) (h : ∀ y, p y ∈ U) :
    ∃ g : Y ⟶ U, g ≫ U.ι = p :=
  factor _ _ (by rwa [Opens.opensRange_ι])

lemma oi (i : Z ⟶ Y) (f : Y ⟶ X) [IsOpenImmersion f] (h : IsOpenImmersion (i ≫ f)) :
    IsOpenImmersion i :=
  .of_comp i f

/-- Open immersion over an open. -/
def OpenOver (f : Y ⟶ X) (U : X.Opens) : Prop :=
  IsOpenImmersion ((f ⁻¹ᵁ U).ι ≫ f)

lemma OpenOver.apply {f : Y ⟶ X} {U : X.Opens} (h : OpenOver f U)
    (i : Z ⟶ Y) [IsOpenImmersion i] (hi : ∀ z, f (i z) ∈ U) :
    IsOpenImmersion (i ≫ f) := by
  obtain ⟨g,e⟩ := factor_open i (f ⁻¹ᵁ U) hi
  have := oi g (f ⁻¹ᵁ U).ι (by rw [e]; infer_instance)
  unfold OpenOver at h
  rw [← e, Category.assoc]
  infer_instance

lemma OpenOver.iso {f : Y ⟶ X} {U V : X.Opens} (h : OpenOver f U) (le : V ≤ U)
    (hs : ∀ x ∈ V, x ∈ Set.range f) : IsIso (f ∣_ V) := by
  rw [isIso_iff_isOpenImmersion_and_surjective]
  constructor
  · exact oi _ V.ι (by rw [morphismRestrict_ι]; exact h.apply _ (fun z => le z.2))
  · constructor
    rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := hs x hx
    refine ⟨⟨y,hx⟩, V.ι.isEmbedding.injective ?_⟩
    change ((f ∣_ V) ≫ V.ι) ⟨y,hx⟩ = f y
    rw [morphismRestrict_ι]
    rfl

section

variable {J : Type}

structure Den (f : Y ⟶ X) (z : J → Γ(Y, ⊤)) where
  d : Γ(X, ⊤)
  iso : IsIso (f ∣_ X.basicOpen d)
  num : J → Γ(X, ⊤)
  eqn j : f.appTop (num j) = f.appTop d * z j

lemma exists_den [Finite J] [IsAffine X] [IsAffine Y] {f : Y ⟶ X} {U : X.Opens}
    (h : OpenOver f U) (z : J → Γ(Y, ⊤)) (y : Y) (hy : f y ∈ U) :
    ∃ g : Den f z, f y ∈ X.basicOpen g.d := by
  let i := (f ⁻¹ᵁ U).ι
  have : IsOpenImmersion (i ≫ f) := h
  obtain ⟨r,le,hyr⟩ := (isAffineOpen_top X).exists_basicOpen_le
    (V := (i ≫ f).opensRange) ⟨f y, ⟨⟨y,hy⟩, rfl⟩⟩ trivial
  have iso : IsIso (f ∣_ X.basicOpen r) := by
    apply h.iso
    · intro x hx
      obtain ⟨s,rfl⟩ := le hx
      exact s.2
    · intro x hx
      obtain ⟨s,rfl⟩ := le hx
      exact ⟨i s,rfl⟩
  let := Fintype.ofFinite J
  choose a n e using fun j => numerator f iso (z j)
  let m := Finset.univ.sup n + 1
  have eU := X.basicOpen_pow r (show 0 < m by exact Nat.succ_pos _)
  refine ⟨⟨r ^ m, by rwa [eU], (fun j => r ^ (m - n j) * a j), ?_⟩, eU.ge hyr⟩
  intro j
  have le : n j ≤ m := Nat.le_succ_of_le (Finset.le_sup (Finset.mem_univ j))
  rw [map_mul, map_pow, map_pow, e, ← mul_assoc, ← pow_add, Nat.sub_add_cancel le]

lemma enlarge_admissible [CompactSpace X] [QuasiSeparatedSpace X]
    {U : X.Opens} (hc : IsCompact (U : Set X)) (f : Y ⟶ X) [QuasiCompact f]
    {I : X.IdealSheafData} (fg : I.FG) (h : f ⁻¹ᵁ U ≤ D (I.comap f)) :
    ∃ K : X.IdealSheafData, K.FG ∧ U ≤ D K ∧ I ≤ K ∧ K.comap f = I.comap f := by
  have hu : U ≤ D ((I.comap f).map f) := by
    exact admiss_map f h
  obtain ⟨L, le, fg', e⟩ := shrink hc ((I.comap f).map f) (fun x hx => fgAt_of_mem_D _ _ (hu hx))
  have le' : U ≤ D L := fun x hx => mem_D.mpr ((e x hx).trans (mem_D.mp (hu hx)))
  exact ⟨I ⊔ L, fg.sup fg', le'.trans (D_mono le_sup_right), le_sup_left,
    (IdealSheafData.comap_sup ..).trans (sup_eq_left.mpr (le_map_iff_comap_le.mp le))⟩

def Den.ideal {f : Y ⟶ X} {z : J → Γ(Y, ⊤)} (g : Den f z) : X.IdealSheafData :=
  pr g.d ⊔ ⨆ j, pr (g.num j)

lemma Den.comap_ideal [IsAffine Y] {f : Y ⟶ X} {z : J → Γ(Y, ⊤)} (g : Den f z) :
    g.ideal.comap f = (pr g.d).comap f := by
  rw [Den.ideal, IdealSheafData.comap_sup, pull_iSup]
  refine sup_eq_left.mpr (iSup_le fun j => ?_)
  rw [pr_comap, pr_comap, g.eqn, pr_le_iff]
  exact dvd_mul_right _ _

/-- Build K containing finitely many denominator + numerator ideals.
It is generated after pullback by just those denominators. -/
lemma den_ideal [Finite J] [IsAffine X] [IsAffine Y] {f : Y ⟶ X} {U : X.Opens}
    (hc : IsCompact (U : Set X)) (h : OpenOver f U) (z : J → Γ(Y, ⊤)) :
    ∃ (K : X.IdealSheafData) (F : Finset (Den f z)), K.FG ∧ U ≤ D K ∧
      (∀ g : F, g.val.ideal ≤ K) ∧ K.comap f = ⨆ g : F, (pr g.val.d).comap f := by
  obtain ⟨F, hF⟩ := (f.isCompact_preimage hc).elim_finite_subcover
    (fun g : Den f z => (f ⁻¹ᵁ X.basicOpen g.d : Y.Opens)) (fun _ => TopologicalSpace.Opens.isOpen _)
    (fun y hy => Set.mem_iUnion.mpr (exists_den h z y hy))
  let I := ⨆ g : F, g.val.ideal
  have fg : I.FG := fg_iSup fun _ => (pr_fg _).sup (fg_iSup fun _ => pr_fg _)
  have le : f ⁻¹ᵁ U ≤ D (I.comap f) := by
    rw [D_comap]
    intro y hy
    obtain ⟨g,hg,hyg⟩ := Set.mem_iUnion₂.mp (hF hy)
    have p : pr g.d ≤ I := le_iSup_of_le ⟨g,hg⟩ le_sup_left
    exact D_mono p ((D_pr g.d).ge hyg)
  obtain ⟨K, fg', hu, l, e⟩ := enlarge_admissible hc f fg le
  refine ⟨K, F, fg', hu, fun g => (le_iSup _ g).trans l, ?_⟩
  rw [e, pull_iSup]
  exact iSup_congr fun g => g.val.comap_ideal

def Generates (f : Y ⟶ X) (z : J → Γ(Y, ⊤)) : Prop :=
  ∀ R : Subring Γ(Y, ⊤), (∀ j, z j ∈ R) → (∀ a, f.appTop a ∈ R) → ∀ b, b ∈ R

lemma generators [IsAffine X] [IsAffine Y] (f : Y ⟶ X) [LocallyOfFiniteType f] :
    ∃ S : Finset Γ(Y, ⊤), Generates f (fun j : S => j.val) := by
  have h := f.finiteType_appLE (isAffineOpen_top _) (isAffineOpen_top _) (by simp)
  rw [Hom.appLE_top] at h
  let := f.appTop.hom.toAlgebra
  change Algebra.FiniteType Γ(X, ⊤) Γ(Y, ⊤) at h
  obtain ⟨⟨S,hS⟩⟩ := h
  refine ⟨S, fun R hs ha b => ?_⟩
  have hb : b ∈ Algebra.adjoin Γ(X, ⊤) (S : Set Γ(Y, ⊤)) := hS.ge Algebra.mem_top
  exact Algebra.adjoin_induction (p := fun x _ => x ∈ R) (fun x hx => hs ⟨x,hx⟩)
    ha (fun _ _ _ _ => R.add_mem) (fun _ _ _ _ => R.mul_mem) hb

lemma lift_range {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    (φ : R →+* A) (j : S →+* A) (inj : Function.Injective j) (h : ∀ a, φ a ∈ j.range) :
    ∃ ψ : R →+* S, ∀ a, j (ψ a) = φ a := by
  let e := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ h => inj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  exact ⟨e.symm.toRingHom.comp (φ.codRestrict _ h), fun a =>
    congrArg Subtype.val (e.apply_symm_apply ((φ.codRestrict _ h) a))⟩

lemma comm_app {f : Y ⟶ X} {p : T ⟶ X} {j : Z ⟶ T} {q : Z ⟶ Y}
    (e : j ≫ p = q ≫ f) (a : Γ(X, ⊤)) :
    j.appTop (p.appTop a) = q.appTop (f.appTop a) :=
  congr($(congrArg Hom.appTop e) a)

lemma extend_lift [IsAffine X] [IsAffine Y] [IsAffine T] {f : Y ⟶ X}
    {z : J → Γ(Y, ⊤)} (hz : Generates f z)
    (p : T ⟶ X) (j : Z ⟶ T) [QuasiCompact j] [IsSchemeTheoreticallyDominant j]
    (q : Z ⟶ Y) (e : j ≫ p = q ≫ f) (h : ∀ i, q.appTop (z i) ∈ j.appTop.hom.range) :
    ∃ s : T ⟶ Y, s ≫ f = p := by
  have le := hz (j.appTop.hom.range.comap q.appTop.hom) h (fun a => ⟨_, comm_app e a⟩)
  obtain ⟨s,hs⟩ := lift_range q.appTop.hom j.appTop.hom (j.app_injective ⊤) le
  have e' : f.appTop ≫ CommRingCat.ofHom s = p.appTop :=
    ConcreteCategory.hom_ext _ _ fun a => j.app_injective ⊤ ((hs _).trans (comm_app e a).symm)
  refine ⟨T.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom s) ≫ Y.isoSpec.inv, ?_⟩
  rw [Category.assoc, Category.assoc, ← isoSpec_inv_naturality,
    ← Spec.map_comp_assoc, e', isoSpec_inv_naturality, Iso.hom_inv_id_assoc]

lemma lift_iso {f : Y ⟶ X} {U : X.Opens} (h : IsIso (f ∣_ U))
    (p : T ⟶ X) (hp : ∀ t, p t ∈ U) : ∃ q : T ⟶ Y, p = q ≫ f := by
  obtain ⟨i,e⟩ := factor_open p U hp
  exact ⟨i ≫ inv (f ∣_ U) ≫ (f ⁻¹ᵁ U).ι, by
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc, e]⟩

lemma Den.lift [IsAffine X] [IsAffine Y] [IsAffine T] {f : Y ⟶ X}
    {z : J → Γ(Y, ⊤)} (hz : Generates f z) (g : Den f z) (p : T ⟶ X)
    (hc : ((pr g.d).comap p).IsCartier)
    (hle : g.ideal.comap p ≤ (pr g.d).comap p) :
    ∃ s : T ⟶ Y, s ≫ f = p := by
  let V := D ((pr g.d).comap p)
  obtain ⟨q,e⟩ := lift_iso g.iso (V.ι ≫ p) (fun t => by
    have : V = p ⁻¹ᵁ X.basicOpen g.d := by rw [← D_pr, ← D_comap]
    exact this.le t.2)
  have eV : V = T.basicOpen (p.appTop g.d) := by unfold V; rw [pr_comap, D_pr]
  have : IsAffine (V : Scheme) := by
    rw [eV]; exact (isAffineOpen_top T).basicOpen _
  have : IsSchemeTheoreticallyDominant V.ι := dense_D hc
  refine extend_lift hz p V.ι q e (fun j => ?_)
  have le : ((pr (g.num j)).comap p) ≤ (pr g.d).comap p :=
    (IdealSheafData.comap_mono p (show pr (g.num j) ≤ g.ideal from
      le_sup_of_le_right (le_iSup (fun j => pr (g.num j)) j))).trans hle
  rw [pr_comap, pr_comap, pr_le_iff] at le
  have unit : IsUnit (V.ι.appTop (p.appTop g.d)) := by
    rw [isUnit_iff_dvd_one, ← pr_le_iff, ← pr_comap, ← pr_comap,
      comap_top_of_maps ((pr g.d).comap p) V.ι (fun t => t.2)]
    exact le_top
  obtain ⟨b,hb⟩ := le
  refine ⟨b, ?_⟩
  change V.ι.appTop b = _
  apply unit.mul_right_inj.mp
  rw [← map_mul, ← hb, comm_app e, comm_app e, g.eqn, map_mul]

end

/-- Neighborhood lift to Y. -/
def LocalLift (f : Y ⟶ X) (p : T ⟶ X) (t : T) : Prop :=
  ∃ (W : Scheme) (i : W ⟶ T) (_ : IsOpenImmersion i), t ∈ i.opensRange ∧
    ∃ s : W ⟶ Y, s ≫ f = i ≫ p

/-- Principalizing K suffices to lift locally under a point of the
strict transform over y. -/
def GoodAt (f : Y ⟶ X) (K : X.IdealSheafData) (y : Y) : Prop :=
  ∀ {T Z : Scheme} (p : T ⟶ X) (v : Z ⟶ T) (q : Z ⟶ Y), v ≫ p = q ≫ f →
    (K.comap p).IsCartier → (K.comap (v ≫ p)).IsCartier →
    ∀ z, q z = y → LocalLift f p (v z)

lemma near_eq {I J : X.IdealSheafData} {x : X} (hi : I.FG) (hj : J.FG)
    (e : I.stalk x = J.stalk x) :
    ∃ U : X.affineOpens, x ∈ U.1.ι.opensRange ∧ I.comap U.1.ι = J.comap U.1.ι := by
  obtain ⟨U,hx,h⟩ := IdealSheafData.exists_affine_nhds (hi.eventually_stalk_eq hj e)
  refine ⟨U, by rwa [Opens.opensRange_ι], ext_stalk fun y => ?_⟩
  rw [stalk_comap, stalk_comap, h (U.1.ι y) y.2]

lemma pick_factor {F : Type} {I : X.IdealSheafData} (J : F → X.IdealSheafData)
    (le : ∀ g, J g ≤ I) (v : Z ⟶ X) (h : I.IsCartier) (h' : (I.comap v).IsCartier)
    (he : I.comap v = ⨆ g, (J g).comap v) (z : Z) :
    ∃ g, (J g).stalk (v z) = I.stalk (v z) := by
  obtain ⟨g,hg⟩ := (h'.principal z).le_of_iSup
    (fun g => ((J g).comap v).stalk z) (by rw [he, stalk_iSup])
  have l := stalk_mono (le g) (v z)
  refine ⟨g, l.antisymm (((h.principal (v z)).le_iff_map l (v.mapOs z)
    (by rw [← stalk_comap]; exact h'.principal z)).mpr ?_)⟩
  rwa [← stalk_comap, ← stalk_comap]

lemma good_affine [IsAffine X] [IsAffine Y] (f : Y ⟶ X) [LocallyOfFiniteType f]
    {U : X.Opens} (hc : IsCompact (U : Set X)) (h : OpenOver f U) :
    ∃ K : X.IdealSheafData, K.FG ∧ U ≤ D K ∧ ∀ y, GoodAt f K y := by
  obtain ⟨S,hS⟩ := generators f
  obtain ⟨K,F,hK,le,l,e⟩ := den_ideal hc h (fun j : S => j.val)
  refine ⟨K,hK,le, ?_⟩
  intro y T Z p v q w h h' z _
  rw [IdealSheafData.comap_comp] at h'
  have he : (K.comap p).comap v = ⨆ g : F, ((pr g.val.d).comap p).comap v := by
    simp only [← IdealSheafData.comap_comp, w]
    simp only [IdealSheafData.comap_comp, e, pull_iSup]
  obtain ⟨g,hg⟩ := pick_factor (fun g : F => (pr g.val.d).comap p)
    (fun g => IdealSheafData.comap_mono p
      ((show pr g.val.d ≤ g.val.ideal from le_sup_left).trans (l g))) v h h' he z
  obtain ⟨W,hz,eW⟩ := near_eq ((pr_fg _).comap p) h.fg hg
  refine ⟨_, W.1.ι, inferInstance, hz, g.val.lift hS _ ?_ ?_⟩
  · rw [IdealSheafData.comap_comp, eW]
    exact h.comap _
  · simp only [IdealSheafData.comap_comp, eW]
    exact IdealSheafData.comap_mono _ (IdealSheafData.comap_mono _ (l g))

end
end OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing
