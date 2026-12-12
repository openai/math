module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.TestCharts.Existence.SimpleRoots

/-!
# Spreading a principal fibre with prescribed model

Tool for constructing radius certificates (see Universal). We can spread
out an affine scheme with a principal fibre admitting a retraction to it,
when we're given *any* model of that fibre. The spread will provide the
equation (rescaled by a denominator), the retraction and the exact
identification with that chosen model — no flatness, Noetherianity,
smoothness or similar required.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.TestCharts.Scale

open CategoryTheory Limits AlgebraicGeometry SFT

namespace Dilate

variable {W V U : Type} [CommRing W] [CommRing V] [CommRing U]
  [Algebra W V] [Algebra V U] (s : Submonoid W)

structure Model (b : U →ₐ[V] V) (t : U) where
  B : Type
  [ring : CommRing B]
  [alg : Algebra W B]
  ft : Algebra.FiniteType W B
  pi : B →ₐ[W] W
  h : B
  zero : pi h = 0
  kernel (x : B) : pi x = 0 → h ∣ x
  f : B →+* U
  po : IsPushout (CommRingCat.ofHom (algebraMap W V)) (CommRingCat.ofHom (algebraMap W B))
    (CommRingCat.ofHom (algebraMap V U)) (CommRingCat.ofHom f)
  comm (x : B) : algebraMap W V (pi x) = b (f x)
  d : s
  relation : algebraMap V U (algebraMap W V d) * f h = t

attribute [instance] Model.ring Model.alg

private lemma gens (b : U →ₐ[V] V) [Algebra.FiniteType V U] :
    ∃ y : Set U, y.Finite ∧ Algebra.adjoin V y = ⊤ ∧ ∀ x ∈ y, b x = 0 := by
  obtain ⟨y,hy⟩ := Algebra.FiniteType.out (R := V) (A := U)
  refine ⟨_, y.finite_toSet.image (fun x => x - algebraMap V U (b x)), ?_, ?_⟩
  · rw [eq_top_iff, ← hy, Algebra.adjoin_le_iff]
    intro x hx
    rw [← sub_add_cancel x (algebraMap V U (b x))]
    exact add_mem (Algebra.subset_adjoin ⟨x,hx,rfl⟩) (Subalgebra.algebraMap_mem ..)
  · rintro _ ⟨x,-,rfl⟩
    simp

section
variable [Algebra W U] (y : Set U)

variable (W) in
private def adj : Subalgebra W (U × W) :=
  Algebra.adjoin W ((fun x => (x,0)) '' y)
variable (W) in
private def fst : adj W y →ₐ[W] U := (AlgHom.fst ..).comp (adj W y).val
variable (W) in
private def snd : adj W y →ₐ[W] W := (AlgHom.snd ..).comp (adj W y).val

variable (W) in
private def gen (x : U) (hx : x ∈ y) : adj W y :=
  ⟨(x,0), Algebra.subset_adjoin ⟨_,hx,rfl⟩⟩

private lemma ind {p : adj W y → Prop} (mem : ∀ x hx, p (gen W y x hx))
    (base : ∀ w, p (algebraMap W _ w))
    (add : ∀ x z, p x → p z → p (x+z)) (mul : ∀ x z, p x → p z → p (x*z))
    (x) : p x := by
  rcases x with ⟨x,hx⟩
  exact Algebra.adjoin_induction (p := fun x hx => p ⟨x,hx⟩)
    (by rintro _ ⟨x,h,rfl⟩; exact mem x h)
    base (fun _ _ _ _ => add _ _) (fun _ _ _ _ => mul _ _) hx

private lemma kernel (h : adj W y) (hh : ∀ x hx, h ∣ gen W y x hx)
    (x : adj W y) (hx : snd W y x = 0) : h ∣ x := by
  suffices ∀ z, h ∣ z - algebraMap W _ (snd W y z) from by simpa [hx] using this x
  apply ind
  · intro x hx
    rw [show snd W y (gen W y x hx) = 0 from rfl, map_zero, sub_zero]
    exact hh ..
  · simp
  · intro x z h1 h2
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add h1 h2
  · intro x z h1 h2
    rw [map_mul,map_mul,
      show ∀ a b, x*z-a*b=x*(z-b)+(x-a)*b by intros; ring]
    exact dvd_add (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_left h1 _)

variable [IsScalarTower W V U] [IsLocalization s V]

private lemma compat (b : U →ₐ[V] V) (hy : ∀ x ∈ y, b x = 0)
    (x : adj W y) : algebraMap W V (snd W y x) = b (fst W y x) := by
  revert x; apply ind
  · intro x hx
    change algebraMap W V 0 = b x
    rw [map_zero,hy x hx]
  · intro w; simp [IsScalarTower.algebraMap_apply W V U]
  · intro x z p q; simp [p,q]
  · intro x z p q; simp [p,q]

private lemma num (hy : Algebra.adjoin V y = ⊤) (x : U) :
    ∃ d : s, ∃ z : adj W y, x * algebraMap W U d = fst W y z := by
  have hx : x ∈ Algebra.adjoin V y := by rw [hy]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    exact ⟨1, gen W y x h, by rw [Submonoid.coe_one,map_one,mul_one]; rfl⟩
  | algebraMap v =>
    obtain ⟨⟨w,d⟩,hd⟩ := IsLocalization.surj s v
    exact ⟨d, algebraMap W _ w, by
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply W V U,
        ← map_mul, hd, ← IsScalarTower.algebraMap_apply]⟩
  | add x z _ _ p q =>
    obtain ⟨d,a,e⟩ := p
    obtain ⟨f,c,g⟩ := q
    refine ⟨d*f, a * algebraMap W _ f + c * algebraMap W _ d, ?_⟩
    simp [← e,← g]; ring
  | mul x z _ _ p q =>
    obtain ⟨d,a,e⟩ := p
    obtain ⟨f,c,g⟩ := q
    refine ⟨d*f, a*c, ?_⟩
    simp [← e,← g]; ring

include s in
private lemma pushout (b : U →ₐ[V] V)
    (hy : Algebra.adjoin V y = ⊤) (by' : ∀ x ∈ y, b x = 0) :
    IsPushout (CommRingCat.ofHom (algebraMap W V))
      (CommRingCat.ofHom (algebraMap W (adj W y)))
      (CommRingCat.ofHom (algebraMap V U))
      (CommRingCat.ofHom (fst W y).toRingHom) := by
  let := (fst W y).toRingHom.toAlgebra
  let a := algebraMap W (adj W y)
  have loc : IsLocalization (s.map a) U := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨_,d,hd,rfl⟩
      change IsUnit (fst W y (algebraMap W _ d))
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply W V U]
      exact (IsLocalization.map_units V (⟨d,hd⟩ : s)).map _
    · intro x
      obtain ⟨d,z,e⟩ := num s y hy x
      refine ⟨⟨z, a d, _, d.2, rfl⟩, ?_⟩
      change x * fst W y (algebraMap W _ d) = _
      rw [AlgHom.commutes]; exact e
    · intro x z h
      change fst W y x = fst W y z at h
      have k : algebraMap W V (snd W y x) = algebraMap W V (snd W y z) := by
        rw [compat y b by', compat y b by', h]
      obtain ⟨d,e⟩ := IsLocalization.exists_of_eq (M := s) k
      refine ⟨⟨a d, _, d.2, rfl⟩,Subtype.ext (Prod.ext ?_ e)⟩
      exact congrArg (_ * ·) h
  refine (CommRingCat.isPushout_of_isLocalization a (algebraMap V U) ?_ s).flip
  exact RingHom.ext fun d =>
    (IsScalarTower.algebraMap_apply W V U d).symm.trans ((fst W y).commutes d).symm

private lemma pivot (hy : Algebra.adjoin V y = ⊤) (fy : y.Finite)
    (t : U) (dvd : ∀ x ∈ y, t ∣ x) :
    ∃ (d : s) (h : U), algebraMap W U d * h = t ∧
      ∀ x ∈ y, ∃ z : adj W y, h * fst W y z = x := by
  let := fy.fintype
  choose c hc using fun x : y => dvd x x.2
  choose ds zs hz using fun x : y => num s y hy (c x)
  let d := ∏ x : y, ds x
  have un : IsUnit (algebraMap W U d) := by
    rw [IsScalarTower.algebraMap_apply W V U]
    exact (IsLocalization.map_units V d).map _
  obtain ⟨h,hh⟩ := un.dvd (a := t)
  refine ⟨d,h,hh.symm, fun x hx => ?_⟩
  let i : y := ⟨x,hx⟩
  obtain ⟨e,he⟩ : ds i ∣ d := Finset.dvd_prod_of_mem ds (Finset.mem_univ i)
  refine ⟨zs i * algebraMap W _ e, ?_⟩
  change _ = i.val
  rw [map_mul, AlgHom.commutes, ← hz, hc i, hh, he, Submonoid.coe_mul,map_mul]
  ring

end

lemma exists_model [IsLocalization s V] [Algebra.FiniteType V U]
    (b : U →ₐ[V] V) (t : U) (zero : b t = 0) (ker : ∀ x, b x = 0 → t ∣ x) :
    Nonempty (Model s b t) := by
  let := ((algebraMap V U).comp (algebraMap W V)).toAlgebra
  have : IsScalarTower W V U := .of_algebraMap_eq' rfl
  -- y finite generators lying in the principal ideal of t;
  -- h=t/d such that all y lie in h times the W-algebra they generate.
  obtain ⟨y,fy,hy,by'⟩ := gens b
  obtain ⟨d,h,hh,k⟩ := pivot s y hy fy t (fun x hx => ker x (by' x hx))
  let Y := insert h y
  have sub : y ⊆ Y := Set.subset_insert ..
  have hY : Algebra.adjoin V Y = ⊤ :=
    top_unique (hy.symm.le.trans (Algebra.adjoin_mono sub))
  have bY : ∀ x ∈ Y, b x = 0 := by
    rintro _ (rfl|hx)
    · rw [← hh, IsScalarTower.algebraMap_apply W V U, map_mul, b.commutes] at zero
      simpa using (IsLocalization.map_units V d).mul_right_eq_zero.mp zero
    · exact by' _ hx
  -- Adjoin generators and h inside the product: remember W and all its torsion.
  let H := gen W Y h (Set.mem_insert ..)
  refine ⟨{
    B := adj W Y
    ft := ?_
    pi := snd W Y
    h := H
    zero := rfl
    kernel := kernel Y H ?_
    f := (fst W Y).toRingHom
    po := pushout s Y b hY bY
    comm := compat Y b bY
    d := d
    relation := hh
  }⟩
  · let ys := (fun x : U => (x, (0 : W))) '' Y
    have f : ys.Finite := (fy.insert h).image _
    exact (Subalgebra.fg_iff_finiteType _).mp ⟨f.toFinset, by rw [f.coe_toFinset]; rfl⟩
  · rintro x (rfl|hx)
    · exact dvd_refl _
    obtain ⟨z,hz⟩ := k x hx
    have mono : adj W y ≤ adj W Y := Algebra.adjoin_mono (Set.image_mono sub)
    exact ⟨⟨z,mono z.2⟩,Subtype.ext (Prod.ext hz.symm (zero_mul z.val.2).symm)⟩

end Dilate

open Existence

variable {A K : Type} [CommRing A] [CommRing K]

/-- A principal fibre with retraction. -/
structure Pin (P : SchFT A) where
  Y : SchFT A
  [aff : IsAffine Y.X]
  b : P ⟶ Y
  proj : Y ⟶ P
  retract : b ≫ proj = 𝟙 P
  t : Reg Y.X
  zero : pull b.hom t = 0
  fiber {Z : Scheme} (f : Z ⟶ Y.X) :
    pull f t = 0 → f ≫ proj.hom ≫ b.hom = f

attribute [instance] Pin.aff

namespace Pin

variable {P : SchFT A}

@[reassoc (attr := simp)] lemma retraction (D : Pin P) :
    D.b.hom ≫ D.proj.hom = 𝟙 P.X :=
  congrArg Hom.hom D.retract

lemma baseChange (D : Pin P) {k : Sp K ⟶ Sp A} {Q : SchFT K} (x : Cart k Q P) :
    ∃ (E : Pin Q) (y : Cart k E.Y D.Y), x.Comm y E.b D.b ∧ pull y.hom D.t = E.t := by
  let y := D.Y.cart k
  have b := x.comm_liftMap y D.b
  have p := y.comm_liftMap x D.proj
  refine ⟨{
    Y := D.Y.baseChange k
    aff := affine_bc ..
    b := x.liftMap y D.b
    proj := y.liftMap x D.proj
    retract := ?_
    t := pull y.hom D.t
    zero := ?_
    fiber := ?_
  }, y, b, rfl⟩
  · exact (show x.Comm x _ (𝟙 _) by simpa [D.retract] using b.comp p).unique x.comm_id
  · rw [← pull_comp, b.eq, pull_comp,D.zero,map_zero]
  · intro Z f h
    rw [← pull_comp] at h
    apply y.pb.hom_ext
    · rw [Category.assoc, Category.assoc, b.eq,p.eq_assoc,
        ← Category.assoc f, D.fiber _ h]
    · simp

lemma kernel (D : Pin P) (x : Reg D.Y.X) (hx : pull D.b.hom x = 0) : D.t ∣ x := by
  let I := Ideal.span {D.t}
  let f := ofPull (Sp.global.toRingHom.comp (Ideal.Quotient.mk I))
  have pf (a) : pull f a = Sp.global (Ideal.Quotient.mk I a) := by rw [pull_ofPull]; rfl
  have h : pull f D.t = 0 := by
    rw [pf, Ideal.Quotient.eq_zero_iff_mem.mpr (show D.t ∈ I from Ideal.subset_span rfl),map_zero]
  refine Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
  apply Sp.global.injective
  rw [map_zero, ← pf, ← D.fiber _ h, pull_comp,pull_comp,hx,map_zero,map_zero]

open CommRingCat (ofHom)

variable [Algebra A K]

lemma loc (S : Submonoid A) [IsLocalization S K] [IsAffine P.X]
    {Q : SchFT K} (x : Cart (Sp.map (algebraMap A K)) Q P) :
    letI := (pull x.hom).toAlgebra
    IsLocalization (S.map (co P.π)) (Reg Q.X) := by
  let := (co P.π).toAlgebra
  let := (co Q.π).toAlgebra
  let := (pull x.hom).toAlgebra
  let := ((co Q.π).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K (Reg Q.X) := .of_algebraMap_eq' rfl
  have : IsScalarTower A (Reg P.X) (Reg Q.X) := .of_algebraMap_eq fun a => by
    change co Q.π _ = pull x.hom (co P.π a)
    rw [← co_comp,x.pb.w,co_post]
  refine (Algebra.isLocalization_iff_isPushout S K (T := Reg P.X)).mpr
    (CommRingCat.isPushout_iff_isPushout.mp ?_)
  -- Compare DeRham.Ribbon.cart_push
  refine (isPushout_appTop_of_isPullback x.pb).of_iso
    Sp.global.symm.toCommRingCatIso (.refl _) Sp.global.symm.toCommRingCatIso (.refl _)
    ?_ (CommRingCat.hom_ext (RingHom.ext (Sp.global_symm_appTop_map _))) rfl ?_
  all_goals
    apply CommRingCat.hom_ext; apply RingHom.ext; intro z
    change _ = co _ (Sp.global.symm z)
    rw [← pull_global, RingEquiv.apply_symm_apply]
    rfl

private lemma pullP {Z : Scheme} [IsAffine Z]
    {B : Type} [CommRing B] (a : Reg Z →+* B) (w) :
    pull (Sp.map a ≫ inv Z.toSpecΓ) w = Sp.global (a w) := by
  rw [← co_toΓ,Category.assoc,IsIso.inv_hom_id,Category.comp_id,co_Sp]

private lemma pbAux {X Y Z : Scheme} [IsAffine X] [IsAffine Y] [IsAffine Z]
    (p : X ⟶ Y) (x : Y ⟶ Z)
    {B : Type} [CommRing B] (a : Reg Z →+* B) (f : B →+* Reg X)
    (h : IsPushout x.appTop (ofHom a) p.appTop (ofHom f)) :
    IsPullback (ofCo f) p (Sp.map a ≫ inv Z.toSpecΓ) x := by
  have nat {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y] (p : X ⟶ Y) :
      Spec.map p.appTop ≫ inv Y.toSpecΓ = inv X.toSpecΓ ≫ p := by
    rw [← cancel_mono Y.toSpecΓ,Category.assoc,IsIso.inv_hom_id,Category.comp_id,
      Category.assoc,Scheme.toSpecΓ_naturality,IsIso.inv_hom_id_assoc]
  refine (isPullback_SpecMap_of_isPushout _ _ _ _ h).flip.of_iso
    (asIso X.toSpecΓ).symm (.refl _) (asIso Y.toSpecΓ).symm (asIso Z.toSpecΓ).symm
    ?_ (nat _) ?_ (nat _)
  · simp [ofCo]; rfl
  · rw [Iso.refl_hom,Category.id_comp]; rfl

local notation "j" => Sp.map (algebraMap A K)

variable (S : Submonoid A) [IsLocalization S K] [IsAffine P.X]

lemma spread' {Q : SchFT K} [IsAffine Q.X] (x : Cart j Q P) (D : Pin Q) :
    ∃ (E : Pin P) (y : Cart j D.Y E.Y) (d : S), x.Comm y D.b E.b ∧
      D.t = co D.Y.π (algebraMap A K d) * pull y.hom E.t := by
  let := (pull x.hom).toAlgebra
  let := (pull D.proj.hom).toAlgebra
  have : IsLocalization (S.map (co P.π)) (Reg Q.X) := loc S x
  have : Algebra.FiniteType (Reg Q.X) (Reg D.Y.X) :=
    HasRingHomProperty.appTop @LocallyOfFiniteType D.proj.hom inferInstance
  let β : Reg D.Y.X →ₐ[Reg Q.X] Reg Q.X :=
    { pull D.b.hom with
      commutes' := fun v => by
        change pull D.b.hom (pull D.proj.hom v) = v
        rw [← pull_comp,D.retraction,pull_id] }
  obtain ⟨M⟩ := Dilate.exists_model (S.map (co P.π)) β D.t D.zero (kernel D)
  let a := algebraMap (Reg P.X) M.B
  let p := Sp.map a ≫ inv P.X.toSpecΓ
  have pp (w) : pull p w = Sp.global (a w) := pullP ..
  have : LocallyOfFiniteType (Sp.map a) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr M.ft)
  have : IsSFT p := ⟨⟩
  let Y : SchFT A := ⟨_,p ≫ P.π⟩
  let b := ofCo M.pi.toRingHom
  have cb (v) : co b v = M.pi v := by rw [co_ofCo]; rfl
  have retract : b ≫ p = 𝟙 _ := by
    refine ext_pull (fun v => ?_)
    rw [pull_comp,pp,pull_global,cb,pull_id]
    exact M.pi.commutes _
  let E : Pin P := {
    Y := Y
    aff := inferInstanceAs (IsAffine (Sp _))
    proj := ⟨p,rfl⟩
    b := ⟨b,(Category.assoc ..).symm.trans (by rw [retract,Category.id_comp])⟩
    retract := Hom.ext retract
    t := Sp.global M.h
    zero := (cb _).trans M.zero
    fiber := by
      intro Z g hg
      change g ≫ p ≫ b = g
      refine ext_co (RingHom.ext fun v => ?_)
      rw [co_comp,co_comp,cb,pp,pull_global]
      have hz : M.pi (a (M.pi v) - v) = 0 := by simp [a]
      have hdvd := map_dvd (co g) (M.kernel _ hz)
      change co g M.h = 0 at hg
      rwa [hg,zero_dvd_iff,map_sub,sub_eq_zero] at hdvd }
  let y : Cart j D.Y Y := ⟨ofCo M.f, by
    simpa only [D.proj.over] using (pbAux D.proj.hom x.hom a M.f M.po).paste_vert x.pb⟩
  obtain ⟨d,hd,Dd⟩ := M.d.2
  refine ⟨E,y,⟨d,hd⟩,?_,?_⟩
  · change D.b.hom ≫ ofCo M.f = x.hom ≫ b
    refine ext_co (RingHom.ext fun v => ?_)
    rw [co_comp, co_ofCo, co_comp, cb]
    exact (M.comm _).symm
  · change D.t = co D.Y.π (algebraMap A K d) * co (ofCo M.f) M.h
    rw [co_ofCo, ← D.proj.over, co_comp, ← co_post, ← x.pb.w, co_comp,Dd]
    exact M.relation.symm

lemma spread {R : Type} [CommRing R] {Q : SchFT R} {k : Sp K ⟶ Sp R}
    (x : Cart k (P.baseChange j) Q) (D : Pin Q) :
    ∃ (E : Pin P) (y : Cart k (E.Y.baseChange j) D.Y) (d : S),
      x.Comm y (E.b.baseChange j) D.b ∧
      pull y.hom D.t = co (E.Y.baseChange j).π (algebraMap A K d) *
        pull (E.Y.cart j).hom E.t := by
  have := affine_bc P j
  obtain ⟨F,z,c,t⟩ := baseChange D x
  obtain ⟨E,y,d,r,h⟩ := spread' S (P.cart j) F
  let u := (E.Y.cart j).factor y (𝟙 _) (Category.id_comp _)
  have fac : u.hom ≫ y.hom = (E.Y.cart j).hom := Cart.factor_hom ..
  refine ⟨E,(u.comp z).cast (Category.id_comp _),d,?_,?_⟩
  · have w : (E.b.baseChange j).hom ≫ u.hom = F.b.hom := by
      apply y.pb.hom_ext
      · rw [Category.assoc,fac,baseChange_cart,r.eq]
      · simp
    unfold Cart.Comm
    rw [Cart.cast_hom, Cart.comp_hom, ← Category.assoc,w,c.eq]
  · rw [Cart.cast_hom,Cart.comp_hom,pull_comp,t,h,map_mul,
      ← co_comp,u.pb.w,Category.comp_id,← pull_comp,fac]

end Pin
end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.TestCharts.Scale
