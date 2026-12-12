module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Infinitesimal
public import OAI.NumberTheory.Transcendence.Modularity.EC.Degree

/-! Fibers of maps of elliptic curves and their coordinates.

* Scheme-theoretic preimage of a section: `EC.Hom.fiber`, including
  degree, functor of points and base change.
* Its coordinate algebra `FiberAlg` (global functions), universal element
  `fiberUniv` (affine case), base change.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace AlgebraicGeometry.SFT

/-! Coordinate algebra via a synonym for Γ up to iso, for coherent
`Algebra R` instance even at R=ℤ. -/

structure CoordData (X : SchFT R) where
  A : CommRingCat
  e : A ≃+* ↑Γ(X.X, ⊤)

variable (X : SchFT R)

def coordData : CoordData X :=
  Classical.choice ⟨⟨_, RingEquiv.refl _⟩⟩

def coordScal : R →+* X.coordData.A :=
  X.coordData.e.symm.toRingHom.comp (X.π.appTop.hom.comp Sp.global.toRingHom)

def Coord : Type := X.coordData.A

@[implicit_reducible] def coordRingAux (f : R →+* S) : CommRing S where
  __ := (inferInstance : CommRing S)
  intCast n := f n
  zsmul n s := f n * s
  intCast_ofNat := by
    change ∀ n : ℕ, f (n : ℤ) = ↑n
    simp
  intCast_negSucc := by
    change ∀ n, f (Int.negSucc n) = -↑(n+1)
    simp
  zsmul_zero' := by
    change ∀ x, f (0 : ℤ) * x = 0
    simp
  zsmul_succ' := by
    change ∀ (n : ℕ) x, f (n.succ : ℤ) * x = f (n : ℤ) * x + x
    simp [add_mul]
  zsmul_neg' := by
    change ∀ n x, f (Int.negSucc n) * x = -(f (n.succ : ℤ) * x)
    simp
    intros
    ring

@[implicit_reducible] def coordRaw : CommRing X.Coord := (inferInstance : CommRing X.coordData.A)

def coordRawScal : letI := X.coordRaw; R →+* X.Coord := X.coordScal
instance : CommRing X.Coord := @coordRingAux R X.Coord _ X.coordRaw X.coordRawScal

instance coordAlgebra : Algebra R X.Coord :=
  (show R →+* X.Coord from X.coordRawScal).toAlgebra
def coordEquiv : X.Coord ≃+* ↑Γ(X.X, ⊤) := X.coordData.e

def toCoord : X.X ⟶ Sp X.Coord :=
  X.X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom X.coordEquiv.toRingHom)

instance [IsAffine X.X] : IsIso X.toCoord := by
  unfold toCoord
  have : IsIso (CommRingCat.ofHom X.coordEquiv.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr X.coordEquiv.bijective
  infer_instance

@[reassoc] lemma toCoord_spec :
    X.toCoord ≫ Sp.map (algebraMap R _) = X.π := by
  have he : CommRingCat.ofHom (algebraMap R X.Coord) ≫
      CommRingCat.ofHom X.coordEquiv.toRingHom =
        (Scheme.ΓSpecIso _).inv ≫ X.π.appTop := by
    ext r
    exact X.coordEquiv.apply_symm_apply _
  rw [toCoord, Category.assoc, Sp.map, ← Spec.map_comp, he, Spec.map_comp,
    ← Scheme.toSpecΓ_naturality_assoc]
  simp [Sp]

section

variable [IsAffine X.X]

lemma spec_coord : Spec.map (CommRingCat.ofHom (algebraMap R X.Coord)) =
    inv X.toCoord ≫ X.π := by
  rw [← X.toCoord_spec, IsIso.inv_hom_id_assoc]; rfl

instance [IsFinite X.π] : Module.Finite R X.Coord := by
  have h : IsFinite (inv X.toCoord ≫ X.π) := inferInstance
  rw [← spec_coord, IsFinite.SpecMap_iff] at h
  exact RingHom.finite_algebraMap.mp h

instance [Flat X.π] : Module.Flat R X.Coord := by
  have h : Flat (inv X.toCoord ≫ X.π) := inferInstance
  rw [← spec_coord, HasRingHomProperty.Spec_iff (P := @Flat)] at h
  exact RingHom.flat_algebraMap_iff.mp h

instance [LocallyOfFinitePresentation X.π] : Algebra.FinitePresentation R X.Coord := by
  have h : LocallyOfFinitePresentation (inv X.toCoord ≫ X.π) := inferInstance
  rw [← spec_coord, HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)] at h
  exact RingHom.finitePresentation_algebraMap.mp h

instance [Etale X.π] : Algebra.Etale R X.Coord := by
  have h : Etale (inv X.toCoord ≫ X.π) := inferInstance
  rw [← spec_coord, HasRingHomProperty.Spec_iff (P := @Etale)] at h
  exact RingHom.etale_algebraMap.mp h

instance [IsFinite X.π] [LocallyOfFinitePresentation X.π] :
    Module.FinitePresentation R X.Coord :=
  (Module.FinitePresentation.iff_finitePresentation_of_finite ..).mpr inferInstance

lemma coord_rank [IsFinite X.π] [Flat X.π] (p : PrimeSpectrum R) :
    Module.rankAtStalk X.Coord p = X.π.finrank p := by
  rw [← Scheme.Hom.finrank_SpecMap_algebraMap, spec_coord,
    Scheme.Hom.finrank_comp_left_of_isIso]

end
end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.Modularity.EC
variable {E F : EC R}

def Pt.sec (Q : F.Pt) : Sp R ⟶ F.scheme.X :=
  (F.lift (RingHom.id _) Q).hom

@[reassoc] lemma Pt.sec_π (Q : F.Pt) : Q.sec ≫ F.scheme.π = 𝟙 _ :=
  (congrArg Scheme.pt.hom (F.π_lift (RingHom.id R) Q)).trans Sp.map_id

lemma Pt.sec_pt (Q : F.Pt) (i : R →+* S) :
    Q.sec.pt (Sp.pt i) = F.lift i (Q.map i) :=
  F.map_lift (RingHom.id R) _ i

instance (Q : F.Pt) : IsClosedImmersion Q.sec :=
  have : IsClosedImmersion (Q.sec ≫ F.scheme.π) := by rw [Q.sec_π]; infer_instance
  IsClosedImmersion.of_comp Q.sec F.scheme.π

namespace Hom
variable (f : E.Hom F) (Q : F.Pt)

def fiber : SchFT R where
  X := Limits.pullback f.mor.hom Q.sec
  π := pullback.snd _ _

abbrev kernel := f.fiber 0

def fiberι : (f.fiber Q).X ⟶ E.scheme.X := pullback.fst _ _

lemma fiber_pb : IsPullback (f.fiberι Q) (f.fiber Q).π f.mor.hom Q.sec :=
  .of_hasPullback _ _

instance : IsClosedImmersion (f.fiberι Q) :=
  (inferInstance : IsClosedImmersion (pullback.fst _ _))

@[reassoc] lemma fiberι_π : f.fiberι Q ≫ E.scheme.π = (f.fiber Q).π := by
  rw [← f.mor.over, (f.fiber_pb Q).w_assoc, Q.sec_π, Category.comp_id]

lemma lfp_mor : LocallyOfFinitePresentation f.mor.hom :=
  have : LocallyOfFinitePresentation (f.mor.hom ≫ F.scheme.π) := by
    rw [f.mor.over]; infer_instance
  locallyOfFinitePresentation_of_comp_ft _ F.scheme.π

instance : LocallyOfFinitePresentation (f.fiber Q).π :=
  have := f.lfp_mor
  (inferInstance : LocallyOfFinitePresentation (pullback.snd f.mor.hom Q.sec))

instance [IsFinite f.mor.hom] : IsFinite (f.fiber Q).π :=
  (inferInstance : IsFinite (pullback.snd f.mor.hom Q.sec))

instance [Flat f.mor.hom] : Flat (f.fiber Q).π :=
  (inferInstance : Flat (pullback.snd f.mor.hom Q.sec))

instance [Etale f.mor.hom] : Etale (f.fiber Q).π :=
  (inferInstance : Etale (pullback.snd f.mor.hom Q.sec))

instance [IsFinite f.mor.hom] : IsAffine (f.fiber Q).X :=
  isAffine_of_isAffineHom (f.fiber Q).π

abbrev FiberAlg : Type := (f.fiber Q).Coord

lemma HasDegree.fiber_finrank {f : E.Hom F} {d : ℕ} (h : f.HasDegree d) (hd : d ≠ 0)
    (Q : F.Pt) (x) : (f.fiber Q).π.finrank x = d := by
  have := h.finite hd
  have := h.flat hd
  rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ (f.fiber_pb Q), h.finrank hd]

lemma HasDegree.fiberAlg_rank {f : E.Hom F} {d : ℕ} (h : f.HasDegree d) (hd : d ≠ 0)
    (Q : F.Pt) (x : PrimeSpectrum R) : Module.rankAtStalk (f.FiberAlg Q) x = d := by
  have := h.finite hd
  have := h.flat hd
  erw [SFT.coord_rank, h.fiber_finrank hd]

variable (i : R →+* S)

lemma fiber_iff (P : (E.map i).Pt) :
    E.lift i P ∈ Set.range (f.fiberι Q).pt ↔ f.act i P = Q.map i := by
  constructor
  · rintro ⟨x,hx⟩
    apply F.lift_injective i
    rw [f.lift_act, ← Pt.sec_pt, ← E.π_lift i P, ← hx, ← Scheme.pt.pt_comp,
      (f.fiber_pb Q).w, ← Scheme.pt.pt_comp (f.fiberι Q), fiberι_π, Scheme.pt.pt_comp]
  · intro h
    let pb := f.fiber_pb Q
    refine ⟨⟨pb.lift (E.lift i P).hom (Sp.pt i).hom ?_⟩, Scheme.pt.ext (pb.lift_fst ..)⟩
    rw [← Scheme.pt.hom_pt, ← Scheme.pt.hom_pt, ← f.lift_act, h, Q.sec_pt]

def fiberLift (P : (E.map i).Pt) (h : f.act i P = Q.map i) : (f.fiber Q).X.pt S :=
  ((f.fiber_iff Q i P).mpr h).choose

lemma fiberι_fiberLift (P : (E.map i).Pt) (h) :
    (f.fiberι Q).pt (f.fiberLift Q i P h) = E.lift i P :=
  ((f.fiber_iff Q i P).mpr h).choose_spec

lemma π_fiberLift (P : (E.map i).Pt) (h) :
    (f.fiber Q).π.pt (f.fiberLift Q i P h) = Sp.pt i := by
  rw [← fiberι_π, Scheme.pt.pt_comp, fiberι_fiberLift, π_lift]

lemma fiberLift_surj (x : (f.fiber Q).X.pt S) (hx : (f.fiber Q).π.pt x = Sp.pt i) :
    ∃ P h, f.fiberLift Q i P h = x := by
  rw [← fiberι_π, Scheme.pt.pt_comp] at hx
  obtain ⟨P,hP⟩ := E.lift_surj _ _ hx
  refine ⟨P,(f.fiber_iff Q i P).mp ⟨x,hP.symm⟩,(f.fiberι Q).pt_injective ?_⟩
  rw [fiberι_fiberLift,hP]

def fiberEval (P : (E.map i).Pt) (h : f.act i P = Q.map i) : f.FiberAlg Q →+* S :=
  ((f.fiber Q).toCoord.pt (f.fiberLift Q i P h)).toRingHom

lemma fiberEval_comp (P : (E.map i).Pt) (h) :
    (f.fiberEval Q i P h).comp (algebraMap R _) = i := by
  rw [fiberEval]
  apply Sp.ptEquiv.symm.injective
  change Sp.pt _ = _
  rw [← Sp.map_pt, ← Scheme.pt.pt_comp, SFT.toCoord_spec, π_fiberLift]
  rfl

lemma fiberMapEq (P : (E.map i).Pt) (h : f.act i P = Q.map i) (j : S →+* T) :
    f.act (j.comp i) (P.map j) = Q.map (j.comp i) := by
  rw [act_map, h, Pt.map_map]

lemma fiberLift_map (P : (E.map i).Pt) (h) (j : S →+* T) :
    (f.fiberLift Q i P h).map j = f.fiberLift Q (j.comp i) (P.map j)
      (f.fiberMapEq Q i P h j) := by
  apply (f.fiberι Q).pt_injective
  erw [Scheme.pt.pt_map, fiberι_fiberLift, fiberι_fiberLift, map_lift]

lemma fiberEval_map (P : (E.map i).Pt) (h) (j : S →+* T) :
    j.comp (f.fiberEval Q i P h) = f.fiberEval Q (j.comp i) (P.map j)
      (f.fiberMapEq Q i P h j) := by
  unfold fiberEval
  erw [← Sp.toRingHom_map, ← Scheme.pt.pt_map, fiberLift_map]

section
variable [IsAffine (f.fiber Q).X]

lemma fiberEval_surj (a : f.FiberAlg Q →+* S) (ha : a.comp (algebraMap R _) = i) :
    ∃ P h, f.fiberEval Q i P h = a := by
  let x := (inv (f.fiber Q).toCoord).pt (Sp.pt a)
  have hx : (f.fiber Q).toCoord.pt x = Sp.pt a := by
    unfold x; rw [← Scheme.pt.pt_comp, IsIso.inv_hom_id]; simp
  obtain ⟨P,h,hP⟩ := f.fiberLift_surj Q i x (by
    rw [← SFT.toCoord_spec, Scheme.pt.pt_comp,hx,Sp.map_pt,Sp.toRingHom_pt,ha])
  exact ⟨P,h,by rw [fiberEval,hP,hx,Sp.toRingHom_pt]⟩

lemma fiberEval_eq_iff (P : (E.map i).Pt) (h) (i' : R →+* S) (P' : (E.map i').Pt) (h') :
    f.fiberEval Q i P h = f.fiberEval Q i' P' h' ↔ i = i' ∧ P.val = P'.val := by
  constructor
  · intro he
    have : i = i' := (f.fiberEval_comp Q i P h).symm.trans
      (by rw [he, fiberEval_comp])
    subst i'
    have hh := (f.fiber Q).toCoord.pt_injective (Sp.ptEquiv.injective he)
    have hh' := congrArg (f.fiberι Q).pt hh
    rw [fiberι_fiberLift, fiberι_fiberLift] at hh'
    exact ⟨rfl,congrArg Pt.val (E.lift_injective i hh')⟩
  · rintro ⟨rfl,e⟩
    cases Pt.ext e; rfl

def fiberUniv : (E.map (algebraMap R (f.FiberAlg Q))).Pt :=
  (f.fiberEval_surj Q _ (RingHom.id _) rfl).choose

lemma fiberUniv_eq :
    f.act _ (f.fiberUniv Q) = Q.map _ :=
  (f.fiberEval_surj Q _ (RingHom.id _) rfl).choose_spec.choose

lemma fiberEval_univ :
    f.fiberEval Q _ (f.fiberUniv Q) (f.fiberUniv_eq Q) = RingHom.id _ :=
  (f.fiberEval_surj Q _ (RingHom.id _) rfl).choose_spec.choose_spec

lemma fiberEval_iff (P : (E.map i).Pt) (h) (a : f.FiberAlg Q →+* S) :
    a = f.fiberEval Q i P h ↔ a.comp (algebraMap R _) = i ∧
      (f.fiberUniv Q).val.map a = P.val := by
  calc
    _ ↔ a.comp (f.fiberEval Q _ _ (f.fiberUniv_eq Q)) = _ := by rw [fiberEval_univ]; rfl
    _ ↔ _ := by erw [fiberEval_map, fiberEval_eq_iff]; rfl

lemma fiberUniv_eval (P : (E.map i).Pt) (h) :
    (f.fiberUniv Q).val.map (f.fiberEval Q i P h) = P.val :=
  ((f.fiberEval_iff ..).mp rfl).2

lemma fiberAlg_ext (a b : f.FiberAlg Q →+* S)
    (h : a.comp (algebraMap R _) = b.comp (algebraMap R _))
    (he : (f.fiberUniv Q).val.map a = (f.fiberUniv Q).val.map b) :
    a = b := by
  obtain ⟨P,hP,hb⟩ := f.fiberEval_surj Q _ b rfl
  exact ((f.fiberEval_iff ..).mpr ⟨h, he.trans ((f.fiberEval_iff ..).mp hb.symm).2⟩).trans hb
end

lemma sec_bc : (Q.map i).sec ≫ F.bc i = Sp.map i ≫ Q.sec := by
  exact congrArg Scheme.pt.hom
    ((F.bc_lift i (RingHom.id S) _).trans (Q.sec_pt i).symm)

lemma fiber_bc :
    ∃ g : ((f.map i).fiber (Q.map i)).X ⟶ (f.fiber Q).X,
      g ≫ f.fiberι Q = (f.map i).fiberι (Q.map i) ≫ E.bc i ∧
      IsPullback g ((f.map i).fiber (Q.map i)).π (f.fiber Q).π (Sp.map i) := by
  have h := ((f.map i).fiber_pb (Q.map i)).paste_horiz (f.pullback i)
  rw [sec_bc] at h
  let pb := f.fiber_pb Q
  let hw := h.w.trans (Category.assoc ..).symm
  exact ⟨pb.lift _ _ hw, pb.lift_fst .., IsPullback.of_right (by rw [pb.lift_fst]; exact h)
    (pb.lift_snd ..) pb⟩

open scoped TensorProduct
open Algebra.TensorProduct

variable [IsAffine (f.fiber Q).X]

set_option maxHeartbeats 700000 in
open CommRingCat in
lemma fiberAlg_bc
    (g : (E.map i).Hom (F.map i)) (Q' : (F.map i).Pt)
    [IsAffine (g.fiber Q').X] (hg : f.map i = g) (hQ : Q.map i = Q') :
    ∃ a : f.FiberAlg Q →+* g.FiberAlg Q',
      (f.fiberUniv Q).val.map a = (g.fiberUniv Q').val ∧
      IsPushout (ofHom i) (ofHom (algebraMap R _)) (ofHom (algebraMap S _)) (ofHom a) := by
  have he {T : Type} [CommRing T] (j : S →+* T) (P) :
      f.act (j.comp i) P = Q.map (j.comp i) ↔ g.act j P = Q'.map j := by
    have ha : f.act (j.comp i) P = g.act j P :=
      (map_act f i j (show ((E.map i).map j).Pt from P)).symm.trans
        (congrArg (fun u : (E.map i).Hom (F.map i) => u.act j P) hg)
    have hq : Q.map (j.comp i) = Q'.map j :=
      (Pt.map_map Q i j).symm.trans (congrArg (fun q : (F.map i).Pt => q.map j) hQ)
    exact ⟨fun h => ha.symm.trans (h.trans hq), fun h => ha.trans (h.trans hq.symm)⟩
  let a := f.fiberEval Q _ _ ((he ..).mpr (g.fiberUniv_eq Q'))
  have ha := f.fiberUniv_eval Q _ _ ((he ..).mpr (g.fiberUniv_eq Q'))
  change (f.fiberUniv Q).val.map a = (g.fiberUniv Q').val at ha
  have haBase : a.comp (algebraMap R (f.FiberAlg Q)) =
      (algebraMap S (g.FiberAlg Q')).comp i := f.fiberEval_comp ..
  refine ⟨a, ha, .mk' (hom_ext haBase.symm) ?_ ?_⟩
  · intro T b c hs he
    apply hom_ext
    have h := congrArg Hom.hom he
    change b.hom.comp a = c.hom.comp a at h
    exact g.fiberAlg_ext Q' _ _ (congrArg Hom.hom hs) (by
      rw [← ha, Scheme.pt.map_map, Scheme.pt.map_map, h])
  · intro T j b h
    obtain ⟨P,hP,hb⟩ := f.fiberEval_surj Q (j.hom.comp i) b.hom (congrArg Hom.hom h.symm)
    let c := g.fiberEval Q' j.hom P ((he ..).mp hP)
    have hc : c.comp (algebraMap S _) = j.hom := g.fiberEval_comp ..
    refine ⟨ofHom c,hom_ext hc, hom_ext ?_⟩
    change c.comp a = b.hom
    rw [← hb, f.fiberEval_iff, ← Scheme.pt.map_map, ha]
    refine ⟨?_, g.fiberUniv_eval ..⟩
    rw [RingHom.comp_assoc, haBase, ← RingHom.comp_assoc, hc]

variable [Algebra R S]
local notation "alg" => algebraMap R S

lemma fiberAlg_tensor
    (g : (E.map alg).Hom (F.map alg)) (Q' : (F.map alg).Pt)
    [IsAffine (g.fiber Q').X] (hg : f.map alg = g) (hQ : Q.map alg = Q') :
    ∃ e : S ⊗[R] (f.FiberAlg Q) ≃ₐ[S] g.FiberAlg Q',
      (f.fiberUniv Q).val.map (e.toRingEquiv.toRingHom.comp includeRight.toRingHom) =
        (g.fiberUniv Q').val := by
  obtain ⟨a,ha,h⟩ := f.fiberAlg_bc Q alg g Q' hg hQ
  have p := CommRingCat.isPushout_tensorProduct R S (f.FiberAlg Q)
  let e : S ⊗[R] (f.FiberAlg Q) ≃ₐ[S] g.FiberAlg Q' :=
    { (p.isoIsPushout _ _ h).commRingCatIsoToRingEquiv with
      commutes' := fun x => ConcreteCategory.congr_hom (p.inl_isoIsPushout_hom _ _ h) x }
  have : e.toRingEquiv.toRingHom.comp includeRight.toRingHom = a :=
    by
      have he := congrArg CommRingCat.Hom.hom (p.inr_isoIsPushout_hom _ _ h)
      exact he
  exact ⟨e, this.symm ▸ ha⟩
end Hom

end OAI.NumberTheory.Transcendence.Modularity.EC
