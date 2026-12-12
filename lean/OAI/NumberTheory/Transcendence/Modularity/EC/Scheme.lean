module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Lift
public import OAI.NumberTheory.Transcendence.Modularity.EC.Basic
public import OAI.NumberTheory.Transcendence.Geo.Proj.ZeroIdeal

/-! # Representability -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace AlgebraicGeometry.SFT

variable {X Y : SchFT R} {i : R →+* S}

def pt.bmap (x : X.pt (Sp.pt i)) (f : S →+* T) :
    X.pt (Sp.pt (f.comp i)) :=
  (x.map f).cast (Sp.pt_map ..)

@[simp] lemma pt.bmap_val (x : X.pt (Sp.pt i)) (f : S →+* T) :
    (x.bmap f).val = x.val.map f := rfl

@[simp] lemma Hom.pt_bmap (g : X ⟶ Y) (x : X.pt (Sp.pt i)) (f : S →+* T) :
    g.pt (x.bmap f) = (g.pt x).bmap f :=
  Subtype.ext (Scheme.pt.pt_map ..)

lemma bmap_pairPt (x : X.pt (Sp.pt i)) (y : Y.pt (Sp.pt i)) (f : S →+* T) :
    (pairPt x y).bmap f = pairPt (x.bmap f) (y.bmap f) := by
  apply prod_pt_ext <;> simp

lemma exists_hom_of_bmap
    (F : ∀ {A : Type} [CommRing A] (i : R →+* A),
      X.pt (Sp.pt i) → Y.pt (Sp.pt i))
    (h : ∀ {A B : Type} [CommRing A] [CommRing B] (i : R →+* A)
      (x : X.pt (Sp.pt i)) (f : A →+* B), F _ (x.bmap f) = (F _ x).bmap f) :
    ∃ f : X ⟶ Y, ∀ {A : Type} [CommRing A] (i : R →+* A) (x : X.pt (Sp.pt i)),
      f.pt x = F _ x := by
  let G {A : Type} [CommRing A] {s : (Sp R).pt A} (x : X.pt s) : Y.pt s :=
    (F s.toRingHom (x.cast (Sp.pt_toRingHom _).symm)).cast (Sp.pt_toRingHom _)
  have e {A : Type} [CommRing A] {s : (Sp R).pt A} (x : X.pt s) (i : R →+* A)
      (hi : s = Sp.pt i) :
      (G x).val = (F i (x.cast hi)).val := by
    have : i = s.toRingHom := by rw [hi, Sp.toRingHom_pt]
    subst i
    rfl
  obtain ⟨f,hf⟩ := exists_hom_of_pt @G (by
    intro A B _ _ s x f
    obtain ⟨i,rfl⟩ : ∃ i, Sp.pt i = s := Sp.ptEquiv.symm.surjective s
    apply Subtype.ext
    rw [pt.map_val, e (x.map f) _ (Sp.pt_map ..), e x _ rfl]
    exact congrArg Subtype.val (h i x f))
  exact ⟨f, fun i x => (hf x).trans (Subtype.ext (e x i rfl))⟩

lemma Hom.ext_sp (f g : X ⟶ Y)
    (h : ∀ {A : Type} [CommRing A] [IsLocalRing A]
      (i : R →+* A) (x : X.pt (Sp.pt i)), f.pt x = g.pt x) : f = g := by
  apply Hom.ext_local_pt
  intro A _ _ s
  obtain ⟨i,rfl⟩ := Sp.ptEquiv.symm.surjective s
  exact h _

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open WeierstrassCurve WeierstrassCurve.Projective

variable (E : EC R)

open MvPolynomial in
lemma homogeneous : E.toProjective.polynomial.IsHomogeneous 3 := by
  have X' := fun i : Fin 3 => isHomogeneous_X (R := R) i
  have X2 := fun i : Fin 3 => isHomogeneous_X_pow (R := R) i 2
  exact ((((X2 1).mul (X' _)).add ((((isHomogeneous_C _ _).mul (X' _)).mul (X' _)).mul (X' _))).add
    (((isHomogeneous_C _ _).mul (X' _)).mul (X2 _))).sub
      ((((isHomogeneous_X_pow _ 3).add (((isHomogeneous_C _ _).mul (X2 _)).mul (X' _))).add
        (((isHomogeneous_C _ _).mul (X' _)).mul (X2 _))).add
          ((isHomogeneous_C _ _).mul (isHomogeneous_X_pow _ 3)))

def ideal : (Sp R ⨯ Plane).IdealSheafData :=
  PSpace.zeroIdeal (fun _ : Unit => E.toProjective.polynomial) (fun _ => ⟨_,E.homogeneous⟩)

private lemma proj_aux : IsProjective (E.ideal.subschemeι ≫ prod.fst) := by
  have := IsProjective.of_isClosedImmersion E.ideal.subschemeι
  infer_instance

def scheme : SchFT R where
  X := E.ideal.subscheme
  π := E.ideal.subschemeι ≫ prod.fst
  sft := by have := E.proj_aux; exact {}

instance : IsProjective E.scheme.π := E.proj_aux


def incl : E.scheme.X ⟶ Sp R ⨯ Plane := E.ideal.subschemeι

instance : IsClosedImmersion E.incl := inferInstanceAs (IsClosedImmersion E.ideal.subschemeι)

def emb : E.scheme.X ⟶ Plane := E.incl ≫ prod.snd

lemma incl_eq : E.incl = prod.lift E.scheme.π E.emb :=
  (prod.hom_ext (prod.lift_fst ..) (prod.lift_snd ..)).symm

instance : IsClosedImmersion (prod.lift E.scheme.π E.emb) := by rw [← incl_eq]; infer_instance

lemma pt_ext {x y : E.scheme.X.pt S}
    (h : E.scheme.π.pt x = E.scheme.π.pt y) (e : E.emb.pt x = E.emb.pt y) :
    x = y := by
  apply E.incl.pt_injective
  apply Scheme.pt.ext
  rw [Scheme.pt.hom_pt,Scheme.pt.hom_pt]
  apply prod.hom_ext
  · rw [Category.assoc,Category.assoc]; exact congrArg Scheme.pt.hom h
  · rw [Category.assoc,Category.assoc]; exact congrArg Scheme.pt.hom e


local notation "p1" => (prod.fst : Sp R ⨯ Plane ⟶ _)
local notation "p2" => (prod.snd : Sp R ⨯ Plane ⟶ _)

lemma mem_rep {x : (Sp R ⨯ Plane).pt S} {v} (hv : PSpace.Rep ((p2).pt x) v) :
    x ∈ Set.range E.incl.pt ↔
      (E.map ((p1).pt x).toRingHom).toProjective.Equation v := by
  refine (hv.mem_range_zeroIdeal_iff (fun _ : Unit => E.toProjective.polynomial)
    (fun _ => ⟨_,E.homogeneous⟩)).trans ?_
  rw [Equation]
  rw [show (E.map ((p1).pt x).toRingHom).toProjective.polynomial =
    _ from map_polynomial .., MvPolynomial.eval_map]
  exact ⟨fun h => h (), fun h _ => h⟩

lemma mem_incl (x : (Sp R ⨯ Plane).pt S) :
    x ∈ Set.range E.incl.pt ↔
      (E.map ((p1).pt x).toRingHom).On ((p2).pt x) := by
  constructor
  · rintro ⟨y,e⟩ T _ f v hv
    have h : x.map f ∈ Set.range E.incl.pt := ⟨y.map f, by simp [e]⟩
    replace h := (E.mem_rep (by rwa [Scheme.pt.pt_map])).mp h
    rw [Scheme.pt.pt_map, Sp.toRingHom_map] at h
    exact h

  · intro h
    obtain ⟨g,hg⟩ := E.incl.lifts_of_localPt x.hom (by
      intro T _ _ z
      obtain ⟨f,rfl⟩ := Sp.ptEquiv.symm.surjective z
      change x.map f ∈ Set.range E.incl.pt
      obtain ⟨v,hv⟩ := PSpace.exists_rep ((p2).pt (x.map f))
      rw [E.mem_rep hv, Scheme.pt.pt_map, Sp.toRingHom_map]
      rw [Scheme.pt.pt_map] at hv
      exact h f v hv)
    exact ⟨⟨g⟩, Scheme.pt.ext hg⟩

def decode (i : R →+* S) (x : E.scheme.pt (Sp.pt i)) : (E.map i).Pt :=
  ⟨E.emb.pt x.val, by
    have h : E.incl.pt x.val ∈ Set.range E.incl.pt := ⟨_,rfl⟩
    rw [mem_incl, ← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp] at h
    change (E.map (E.scheme.π.pt x.val).toRingHom).On (E.emb.pt x.val) at h
    rwa [x.property, Sp.toRingHom_pt] at h⟩

def points (i : R →+* S) : E.scheme.pt (Sp.pt i) ≃ (E.map i).Pt :=
  Equiv.ofBijective (E.decode i) (by
    constructor
    · intro x y e
      exact Subtype.ext (E.pt_ext (x.property.trans y.property.symm) (congrArg Pt.val e))
    · intro P
      let z : (Sp R ⨯ Plane).pt S := ⟨prod.lift (Sp.pt i).hom P.val.hom⟩
      have h1 : (p1).pt z = Sp.pt i := Scheme.pt.ext (prod.lift_fst ..)
      have h2 : (p2).pt z = P.val := Scheme.pt.ext (prod.lift_snd ..)
      obtain ⟨x,hx⟩ : z ∈ Set.range E.incl.pt := by
        rw [mem_incl,h1,h2,Sp.toRingHom_pt]
        exact P.onCurve
      rw [← hx, ← Scheme.pt.pt_comp] at h1 h2
      exact ⟨⟨x,h1⟩, Pt.ext h2⟩)

variable (i : R →+* S)

@[simp] lemma val_points (x : E.scheme.pt (Sp.pt i)) :
    (E.points i x).val = E.emb.pt x.val := rfl


lemma emb_points_symm (P : (E.map i).Pt) :
    E.emb.pt ((E.points i).symm P).val = P.val :=
  congrArg Pt.val ((E.points i).apply_symm_apply P)

lemma points_bmap (x : E.scheme.pt (Sp.pt i)) (f : S →+* T) :
    E.points _ (x.bmap f) = (E.points i x).map f :=
  Pt.ext (Scheme.pt.pt_map ..)

set_option backward.isDefEq.respectTransparency false in
lemma bmap_points_symm (P : (E.map i).Pt) (f : S →+* T) :
    ((E.points i).symm P).bmap f = (E.points (f.comp i)).symm (P.map f) := by
  let Q : (E.map (f.comp i)).Pt := P.map f
  change ((E.points i).symm P).bmap f = (E.points (f.comp i)).symm Q
  apply (E.points (f.comp i)).injective
  rw [points_bmap, Equiv.apply_symm_apply]
  exact ((E.points _).apply_symm_apply Q).symm

def lift (P : (E.map i).Pt) : E.scheme.X.pt S :=
  ((E.points i).symm P).val

@[simp] lemma emb_lift (P : (E.map i).Pt) :
    E.emb.pt (E.lift i P) = P.val := E.emb_points_symm ..

@[simp] lemma π_lift (P : (E.map i).Pt) :
    E.scheme.π.pt (E.lift i P) = Sp.pt i := ((E.points i).symm P).property

lemma map_lift (P : (E.map i).Pt) (f : S →+* T) :
    (E.lift i P).map f = E.lift (f.comp i) (P.map f) :=
  congrArg Subtype.val (E.bmap_points_symm ..)


lemma lift_injective : Function.Injective (E.lift i) :=
  Subtype.val_injective.comp (E.points i).symm.injective

lemma lift_points (x : E.scheme.pt (Sp.pt i)) :
    E.lift i (E.points i x) = x.val :=
  congrArg Subtype.val ((E.points i).symm_apply_apply x)

lemma lift_surj (x : E.scheme.X.pt S) (h : E.scheme.π.pt x = Sp.pt i) :
    ∃ P, E.lift i P = x :=
  ⟨_, E.lift_points i ⟨x,h⟩⟩

lemma exists_lift (x : E.scheme.X.pt S) : ∃ i P, E.lift i P = x :=
  ⟨_, E.lift_surj _ x (Sp.pt_toRingHom _).symm⟩

@[elab_as_elim] lemma inductionPt {motive : E.scheme.X.pt S → Prop} (x : E.scheme.X.pt S)
    (lift : ∀ i P, motive (E.lift i P)) : motive x := by
  obtain ⟨_,_,rfl⟩ := E.exists_lift x
  apply lift

/-! ### Base change -/

set_option backward.isDefEq.respectTransparency false in
lemma exists_bc :
    ∃ f : (E.map i).scheme.X ⟶ E.scheme.X,
      f ≫ E.scheme.π = (E.map i).scheme.π ≫ Sp.map i ∧
      f ≫ E.emb = (E.map i).emb := by
  obtain ⟨f,hf⟩ := (prod.lift E.scheme.π E.emb).lifts_of_pt
    (prod.lift ((E.map i).scheme.π ≫ Sp.map i) (E.map i).emb) (by
      intro A _ x
      obtain ⟨j,P,rfl⟩ := (E.map i).exists_lift x
      let Q : (E.map (j.comp i)).Pt := P
      refine ⟨E.lift (j.comp i) Q, Scheme.pt.ext (prod.hom_ext ?_ ?_)⟩
      · simpa only [← Scheme.pt.hom_pt, ← Scheme.pt.pt_comp, prod.lift_fst] using
          congrArg Scheme.pt.hom (show E.scheme.π.pt (E.lift (j.comp i) Q) =
            ((E.map i).scheme.π ≫ Sp.map i).pt ((E.map i).lift j P) by
          rw [E.π_lift (j.comp i) Q]
          simp)
      · rw [← Scheme.pt.hom_pt, ← Scheme.pt.hom_pt, ← Scheme.pt.pt_comp,
          ← Scheme.pt.pt_comp, prod.lift_snd, prod.lift_snd, E.emb_lift (j.comp i) Q,
          (E.map i).emb_lift j P])
  exact ⟨f,
    by simpa only [Category.assoc,prod.lift_fst] using hf =≫ prod.fst,
    by simpa only [Category.assoc,prod.lift_snd] using hf =≫ prod.snd⟩

def bc : (E.map i).scheme.X ⟶ E.scheme.X :=
  (E.exists_bc i).choose

@[reassoc] lemma bc_π :
    E.bc i ≫ E.scheme.π = (E.map i).scheme.π ≫ Sp.map i :=
  (E.exists_bc i).choose_spec.1

@[reassoc] lemma bc_emb :
    E.bc i ≫ E.emb = (E.map i).emb :=
  (E.exists_bc i).choose_spec.2

set_option backward.isDefEq.respectTransparency false in
lemma bc_lift (j : S →+* T) (P : ((E.map i).map j).Pt) :
    (E.bc i).pt ((E.map i).lift j P) = E.lift (j.comp i) P := by
  let Q : (E.map (j.comp i)).Pt := P
  change _ = E.lift (j.comp i) Q
  apply E.pt_ext
  · rw [← Scheme.pt.pt_comp, bc_π, E.π_lift (j.comp i) Q]
    simp
  · rw [← Scheme.pt.pt_comp, bc_emb, (E.map i).emb_lift j P, E.emb_lift (j.comp i) Q]


lemma pullback :
    IsPullback (E.bc i) (E.map i).scheme.π E.scheme.π (Sp.map i) := by
  apply IsPullback.of_pt (E.bc_π i)
  · intro A _ x y h e
    exact (E.map i).pt_ext e (by rw [← bc_emb, Scheme.pt.pt_comp, h, Scheme.pt.pt_comp])
  · intro A _ x y h
    obtain ⟨j,rfl⟩ : ∃ j, Sp.pt j = y := Sp.ptEquiv.symm.surjective y
    rw [Sp.map_pt, Sp.toRingHom_pt] at h
    obtain ⟨P,rfl⟩ := E.lift_surj _ _ h
    exact ⟨_, E.bc_lift i j P, (E.map i).π_lift ..⟩

end OAI.NumberTheory.Transcendence.Modularity.EC

namespace OAI.NumberTheory.Transcendence.Modularity.EC

/-! ### Universal base -/

open WeierstrassCurve

namespace Universal

abbrev Poly := MvPolynomial (Fin 5) ℤ

def W : WeierstrassCurve Poly :=
  ⟨.X 0, .X 1, .X 2, .X 3, .X 4⟩

def sp (C : WeierstrassCurve R) : Poly →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) ![C.a₁,C.a₂,C.a₃,C.a₄,C.a₆]

lemma map_sp (C : WeierstrassCurve R) : W.map (sp C) = C := by
  ext <;> simp [W,sp]

lemma discr_ne : W.Δ ≠ 0 := by
  let C : WeierstrassCurve ℤ := ⟨0,0,0,1,0⟩
  intro h
  have : C.Δ = 0 := by rw [← map_sp C, map_Δ,h,map_zero]
  exact (by decide : (⟨0,0,0,1,0⟩ : WeierstrassCurve ℤ).Δ ≠ 0) this

abbrev A := Localization.Away W.Δ

def family : EC A :=
  letI : (W.map (algebraMap Poly A)).IsElliptic :=
    ⟨by rw [map_Δ]; exact IsLocalization.Away.algebraMap_isUnit _⟩
  ⟨W.map (algebraMap Poly A)⟩


instance : IsDomain A :=
  IsLocalization.isDomain_of_le_nonZeroDivisors A
    (powers_le_nonZeroDivisors_of_noZeroDivisors discr_ne)

def specialize (E : EC R) : A →+* R :=
  IsLocalization.Away.lift W.Δ (g := sp E.toWeierstrassCurve) (by
    rw [← map_Δ,map_sp]
    exact E.isUnit_Δ)

theorem map_specialize (E : EC R) :
    family.map (specialize E) = E := by
  apply coe_injective
  change (W.map (algebraMap Poly A)).map _ = E.toWeierstrassCurve
  rw [WeierstrassCurve.map_map, show (specialize E).comp (algebraMap Poly A)
    = sp E.toWeierstrassCurve from RingHom.ext (by
      intro x; rw [RingHom.comp_apply,specialize,IsLocalization.Away.lift_eq]), map_sp]

lemma inj {f g : A →+* R} (he : family.map f = family.map g) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers W.Δ)
  ext i
  · exact RingHom.congr_fun (Subsingleton.elim _ _) i
  fin_cases i
  · exact congrArg (fun E => E.a₁) he
  · exact congrArg (fun E => E.a₂) he
  · exact congrArg (fun E => E.a₃) he
  · exact congrArg (fun E => E.a₄) he
  · exact congrArg (fun E => E.a₆) he

lemma specialize_map (E : EC R) (f : R →+* S) :
    specialize (E.map f) = f.comp (specialize E) :=
  inj (by rw [map_specialize,← EC.map_map,map_specialize])


end Universal

/-! ### Smoothness -/

section

open MvPolynomial

lemma newton_eval (w : Fin 3 → R) (i : Fin 3) (d : R) (h : d^2 = 0)
    (p : MvPolynomial (Fin 3) R) :
    eval (Function.update w i (w i + d)) p =
      eval w p + eval w (pderiv i p) * d := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add => simp only [map_add, *]; ring
  | mul_X p j ih =>
    by_cases e : j = i
    · subst j
      simp [ih]
      linear_combination eval w (pderiv i p) * h
    · simp [ih,e]; ring

open WeierstrassCurve.Projective


theorem Pt.Rep.nonsingular {K : Type} [Field K] {E : EC K} {P : E.Pt}
    {v} (h : P.Rep v) : E.toProjective.Nonsingular v := by
  induction P using Pt.casesField with
  | zero =>
    exact (nonsingular_of_equiv ((h.eq_iff Pt.rep_zero).mp rfl)).mpr nonsingular_zero
  | aff x y he =>
    rw [nonsingular_of_equiv ((h.eq_iff (E.rep_aff ..)).mp rfl), nonsingular_some]
    exact Affine.equation_iff_nonsingular.mp he

theorem Pt.Rep.exists_nonzero {K : Type} [Field K] {E : EC K} {P : E.Pt}
    {v} (h : P.Rep v) :
    ∃ i, eval v (pderiv i E.toProjective.polynomial) ≠ 0 := by
  rcases h.nonsingular.2 with h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩


theorem Pt.map_surjective_sq [IsLocalRing R] [IsLocalRing S]
    (E : EC R) (f : R →+* S) [IsLocalHom f] (hf : Function.Surjective f)
    (hsq : RingHom.ker f ^ 2 = ⊥) :
    Function.Surjective (fun P : E.Pt => P.map f) := by
  intro P
  obtain ⟨v,hv⟩ := P.exists_rep
  obtain ⟨w,rfl⟩ := show ∃ w, f ∘ w = v from by
    choose w hw using fun i => hf (v i)
    exact ⟨w, funext hw⟩
  let g := IsLocalRing.residue S
  obtain ⟨i,hi⟩ := (hv.map g).exists_nonzero
  let p := E.toProjective.polynomial
  have hui : IsUnit (eval w (pderiv i p)) := by
    change eval ((g.comp f) ∘ w) (pderiv i (E.toProjective.map (g.comp f)).polynomial) ≠ 0 at hi
    rw [map_polynomial,pderiv_map,eval_map,← eval₂_comp] at hi
    exact (isUnit_map_iff (g.comp f) _).mp hi.isUnit
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp hui
  let d := -(u * eval w p)
  have hw : f (eval w p) = 0 := (E.eqn_map w f).symm.trans hv.eqn
  have hd : f d = 0 := by simp [d,hw]
  have hd2 : d^2 = 0 := by
    rw [← Ideal.mem_bot, ← hsq, sq, sq]
    exact Ideal.mul_mem_mul hd hd

  let w' := Function.update w i (w i + d)
  have hv' : P.Rep (f ∘ w') := by
    have : f ∘ w' = f ∘ w := by funext j; by_cases e : j = i <;> simp [e,w',hd]
    rwa [this]
  have e : E.toProjective.Equation w' := by
    change eval (Function.update w i _) p = 0
    rw [newton_eval _ _ _ hd2]
    dsimp only [d]
    linear_combination -(eval w p)*hu
  obtain ⟨j,hj⟩ := hv'.plane.unimod.exists_isUnit
  have hum := PSpace.unimod_of_isUnit (i := j) ((isUnit_map_iff f (w' j)).mp hj)
  exact ⟨E.mkPt _ hum e, ((Pt.rep_mkPt _ hum e).map f).unique hv'⟩

end

open Scheme.Hom in
lemma smooth_noeth (E : EC R) [IsNoetherianRing R] : Smooth E.scheme.π := by
  rw [smooth_iff_forall_smoothAt]
  intro x
  refine coord_empty.mp (Coord.of_lift Empty.elim (fpAt ..) ?_)
  intro A B _ _ _ _ f _ hf hs b a _ he _ _
  obtain ⟨i,rfl⟩ : ∃ i, Sp.pt i = b := Sp.ptEquiv.symm.surjective b
  rw [Sp.pt_map] at he
  obtain ⟨P,rfl⟩ := E.lift_surj _ _ he.symm
  obtain ⟨Q,hQ⟩ := Pt.map_surjective_sq (E.map i) f hf hs P
  exact ⟨E.lift i Q, (E.map_lift ..).trans (congrArg (E.lift _) hQ), E.π_lift .., nofun⟩

open Universal in
instance (E : EC R) : Smooth E.scheme.π := by
  rw [← map_specialize E]
  exact MorphismProperty.of_isPullback (P := @Smooth) (family.pullback _) (smooth_noeth _)

end OAI.NumberTheory.Transcendence.Modularity.EC
