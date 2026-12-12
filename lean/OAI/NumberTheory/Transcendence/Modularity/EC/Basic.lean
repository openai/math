module

public import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
public import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
public import OAI.NumberTheory.Transcendence.Geo.Proj.Vector

/-!
# Points on elliptic curves over rings

We always use a global Weierstrass equation (enough for our applications).
Canonical maps for points are unbundled `P.map`, `P.mapTo`; a little dependent
type friction is mitigated by `Pt.cast`, `Pt.ext`, and turning equations into
equations in the projective plane.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Modularity

@[ext] structure EC (R : Type) [CommRing R] extends WeierstrassCurve R where
  [elliptic : toWeierstrassCurve.IsElliptic]

attribute [instance] EC.elliptic

namespace EC

open PSpace WeierstrassCurve WeierstrassCurve.Projective

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable (E : EC R)

def map (f : R →+* S) : EC S :=
  ⟨E.toWeierstrassCurve.map f⟩

@[simp] lemma map_id : E.map (RingHom.id R) = E := rfl

lemma map_map (f : R →+* S) (g : S →+* T) :
    (E.map f).map g = E.map (g.comp f) := rfl

@[simp] lemma map_coe (f : R →+* S) :
    (E.map f).toWeierstrassCurve = E.toWeierstrassCurve.map f := rfl

lemma coe_injective : Function.Injective (toWeierstrassCurve : EC R → _) := by
  rintro ⟨⟩ ⟨⟩ h
  cases h
  rfl

lemma map_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (fun C : EC R => C.map f) :=
  fun _ _ h => coe_injective (WeierstrassCurve.map_injective hf (congrArg toWeierstrassCurve h))

abbrev Plane := PSpace (Fin 3)

/-- Equation in projective coordinates, tested after base change so it also makes
sense when the line is nontrivial. -/
def On (p : Plane.pt R) : Prop :=
  ∀ {S : Type} [CommRing S] (f : R →+* S) (v), Rep (p.map f) v →
    (E.map f).toProjective.Equation v

def eqn (v : Fin 3 → R) : R :=
  MvPolynomial.eval v E.toProjective.polynomial

lemma equation_eqn (v) :
    E.toProjective.Equation v ↔ E.eqn v = 0 := Iff.rfl

lemma eqn_map (v) (f : R →+* S) : (E.map f).eqn (f ∘ v) = f (E.eqn v) := by
  simp only [eqn, eval_polynomial]
  simp [toProjective]

lemma equation_map {v} (h : E.toProjective.Equation v)
    (f : R →+* S) : (E.map f).toProjective.Equation (f ∘ v) := by
  rw [equation_eqn, eqn_map, (E.equation_eqn _).mp h, map_zero]

lemma on_iff {p : Plane.pt R} {v} (hv : Rep p v) :
    E.On p ↔ E.toProjective.Equation v := by
  refine ⟨fun h => h (RingHom.id _) _ (by simpa), fun h S _ f w hw => ?_⟩
  exact (equation_of_equiv (hw.exists_unit_smul (hv.map f))).mp (E.equation_map h _)


@[ext] structure Pt where
  val : Plane.pt R
  onCurve : E.On val

def mkPt (v) (hu : Unimod v) (h : E.toProjective.Equation v) : E.Pt :=
  ⟨ofVec v hu, (E.on_iff (rep_ofVec ..)).mpr h⟩

namespace Pt

variable {E}

def Rep (P : E.Pt) (v : Fin 3 → R) : Prop := PSpace.Rep P.val v

lemma rep_mkPt (v) (hu : Unimod v) (h : E.toProjective.Equation v) :
    (E.mkPt v hu h).Rep v := rep_ofVec v hu

lemma exists_rep [IsLocalRing R] (P : E.Pt) : ∃ v, P.Rep v :=
  PSpace.exists_rep P.val

lemma Rep.plane {P : E.Pt} {v} (h : P.Rep v) : PSpace.Rep P.val v := h

lemma Rep.eqn {P : E.Pt} {v} (h : P.Rep v) :
    E.toProjective.Equation v := (E.on_iff h).mp P.onCurve

lemma Rep.unique {P Q : E.Pt} {v} (hP : P.Rep v) (hQ : Q.Rep v) : P = Q :=
  Pt.ext (hP.plane.unique hQ.plane)


lemma val_injective : Function.Injective (val : E.Pt → _) :=
  fun _ _ => Pt.ext

lemma val_inj {P Q : E.Pt} : P.val = Q.val ↔ P = Q :=
  val_injective.eq_iff

lemma Rep.eq_iff {P Q : E.Pt} {v w} (hP : P.Rep v) (hQ : Q.Rep w) :
    P = Q ↔ v ≈ w := by
  rw [eq_comm, ← val_inj]
  exact hQ.plane.eq_iff hP.plane

lemma Rep.unit_smul {P : E.Pt} {v} (h : P.Rep v) (u : Rˣ) :
    P.Rep (u • v) := h.plane.unit_smul _

/-! ### Change of ring -/

def map (P : E.Pt) (f : R →+* S) : (E.map f).Pt where
  val := P.val.map f
  onCurve g v hv := P.onCurve (g.comp f) v (by simpa only [Scheme.pt.map_map] using hv)

@[simp] lemma val_map (P : E.Pt) (f : R →+* S) :
    (P.map f).val = P.val.map f := rfl

lemma Rep.map {P : E.Pt} {v} (h : P.Rep v) (f : R →+* S) :
    (P.map f).Rep (f ∘ v) := h.plane.map _

lemma map_id (P : E.Pt) : P.map (RingHom.id R) = P :=
  val_injective (Scheme.pt.map_id _)

lemma map_map (P : E.Pt) (f : R →+* S) (g : S →+* T) :
    (P.map f).map g = P.map (g.comp f) :=
  val_injective (Scheme.pt.map_map ..)


open CategoryTheory Limits in
lemma map_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (fun P : E.Pt => P.map f) := by
  have : IsSchemeTheoreticallyDominant (Sp.map f) := dense_specMap _ hf
  intro P Q e
  exact val_injective (Scheme.pt.ext (ext_of_dense (terminal.from _) (by simp) (Sp.map f)
    (congrArg (fun z => z.val.hom) e)))

def cast (P : E.Pt) {F} (h : E = F) : F.Pt :=
  ⟨P.val, h ▸ P.onCurve⟩

@[simp] lemma val_cast (P : E.Pt) {F} (h : E = F) : (P.cast h).val = P.val := rfl
@[simp] lemma cast_refl (P : E.Pt) : P.cast rfl = P := rfl

def mapTo (P : E.Pt) (f : R →+* S) {F} (h : E.map f = F) : F.Pt :=
  (P.map f).cast h

@[simp] lemma val_mapTo (P : E.Pt) (f : R →+* S) {F} (h : E.map f = F) :
    (P.mapTo f h).val = P.val.map f := rfl
lemma mapTo_refl (P : E.Pt) (f : R →+* S) :
    P.mapTo f rfl = P.map f := rfl


lemma Rep.mapTo {P : E.Pt} {v} (hP : P.Rep v) (f : R →+* S) {F} (h : E.map f = F) :
    (P.mapTo f h).Rep (f ∘ v) :=
  hP.map f

lemma mapTo_injective {f : R →+* S} (hf : Function.Injective f) {F} (h : E.map f = F) :
    Function.Injective (fun P : E.Pt => P.mapTo f h) := by
  subst F
  exact map_injective hf

lemma ext_local {P Q : E.Pt} (h : ∀ {A : Type} [CommRing A] [IsLocalRing A]
    (f : R →+* A), P.map f = Q.map f) : P = Q := by
  apply val_injective
  apply Scheme.pt.ext
  apply Scheme.Hom.ext_local_pt
  intro A _ _ x
  obtain ⟨f,rfl⟩ := Sp.ptEquiv.symm.surjective x
  exact congrArg val (h f)

/-! ### Charts -/

instance : Zero E.Pt :=
  ⟨E.mkPt ![0,1,0] (unimod_of_isUnit (i := 1) isUnit_one) equation_zero⟩

lemma rep_zero : (0 : E.Pt).Rep ![0,1,0] :=
  rep_mkPt _ (unimod_of_isUnit (i := 1) isUnit_one) equation_zero

@[simp] lemma map_zero (f : R →+* S) : (0 : E.Pt).map f = 0 :=
  (rep_zero.map f).unique (by rw [comp_fin3, _root_.map_zero, map_one]; exact rep_zero)


def IsAff (P : E.Pt) : Prop := InChart P.val 2
def x (P : E.Pt) : R := normVec 2 P.val 0
def y (P : E.Pt) : R := normVec 2 P.val 1

variable {P Q : E.Pt}

lemma IsAff.chart (h : P.IsAff) : InChart P.val 2 := h

lemma IsAff.rep (h : P.IsAff) : P.Rep ![P.x,P.y,1] := by
  rw [x, y, ← h.chart.normVec_self, fin3_def]
  exact h.chart.rep

lemma IsAff.eqn (h : P.IsAff) : E.toAffine.Equation P.x P.y :=
  (equation_some ..).mp h.rep.eqn

lemma IsAff.equation (h : P.IsAff) :
    P.y ^ 2 + E.a₁ * P.x * P.y + E.a₃ * P.y =
      P.x ^ 3 + E.a₂ * P.x ^ 2 + E.a₄ * P.x + E.a₆ :=
  (Affine.equation_iff ..).mp h.eqn

lemma IsAff.ext (hP : P.IsAff) (hQ : Q.IsAff) (hx : P.x = Q.x) (hy : P.y = Q.y) :
    P = Q :=
  hP.rep.unique (by rw [hx,hy]; exact hQ.rep)

lemma IsAff.map (h : P.IsAff) (f : R →+* S) : (P.map f).IsAff := h.chart.map f

lemma IsAff.x_map (h : P.IsAff) (f : R →+* S) :
    (P.map f).x = f P.x := h.chart.normVec_map _ _

lemma IsAff.y_map (h : P.IsAff) (f : R →+* S) :
    (P.map f).y = f P.y := h.chart.normVec_map _ _


lemma Rep.isAff_iff {v} (h : P.Rep v) : P.IsAff ↔ IsUnit (v 2) := h.plane.inChart_iff

lemma rep_aff {x y : R} : P.Rep ![x,y,1] ↔ P.IsAff ∧ P.x = x ∧ P.y = y := by
  constructor
  · intro h
    have ha := h.isAff_iff.mpr isUnit_one
    exact ⟨ha, (one_mul _).symm.trans (h.plane.mul_normVec ha 0),
      (one_mul _).symm.trans (h.plane.mul_normVec ha 1)⟩
  · rintro ⟨h,rfl,rfl⟩; exact h.rep

@[simp] lemma not_isAff_zero [Nontrivial R] : ¬(0 : E.Pt).IsAff :=
  rep_zero.isAff_iff.not.mpr not_isUnit_zero

lemma IsAff.ne_zero [Nontrivial R] (h : P.IsAff) : P ≠ 0 :=
  fun e => not_isAff_zero (e ▸ h)

end Pt

def aff (x y : R) (h : E.toAffine.Equation x y) : E.Pt :=
  E.mkPt ![x,y,1] (unimod_of_isUnit (i := 2) isUnit_one) ((equation_some ..).mpr h)

lemma rep_aff (x y) (h) : (E.aff x y h).Rep ![x,y,1] :=
  Pt.rep_mkPt _ (unimod_of_isUnit (i := 2) isUnit_one) ((equation_some ..).mpr h)

@[simp] lemma isAff_aff (x y) (h) : (E.aff x y h).IsAff :=
  (Pt.rep_aff.mp (E.rep_aff ..)).1


@[simp] lemma x_aff (x y) (h) : (E.aff x y h).x = x :=
  (Pt.rep_aff.mp (E.rep_aff ..)).2.1

@[simp] lemma y_aff (x y) (h) : (E.aff x y h).y = y :=
  (Pt.rep_aff.mp (E.rep_aff ..)).2.2

@[simp] lemma aff_inj {x y x' y' : R} {h h'} :
    E.aff x y h = E.aff x' y' h' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h; constructor
    · simpa using congrArg Pt.x h
    · simpa using congrArg Pt.y h
  · rintro ⟨rfl,rfl⟩; rfl

@[simp] lemma aff_ne_zero [Nontrivial R] (x y) (h) : E.aff x y h ≠ 0 :=
  (E.isAff_aff ..).ne_zero

namespace Pt

variable {E} {P : E.Pt}

lemma IsAff.aff (h : P.IsAff) : E.aff P.x P.y h.eqn = P :=
  (E.rep_aff ..).unique h.rep

variable {k : Type} [Field k]

theorem isAff_iff {E : EC k} {P : E.Pt} : P.IsAff ↔ P ≠ 0 := by
  refine ⟨IsAff.ne_zero, not_imp_comm.mp fun ha => ?_⟩
  obtain ⟨v,hv⟩ := P.exists_rep
  have hz := not_ne_iff.mp ((hv.isAff_iff.trans isUnit_iff_ne_zero).not.mp ha)
  have hx := (pow_eq_zero_iff (by decide : (3:ℕ) ≠ 0)).mp ((equation_of_Z_eq_zero hz).mp hv.eqn)
  have hy : IsUnit (v 1) := by
    obtain ⟨i,h⟩ := hv.plane.unimod.exists_isUnit
    fin_cases i
    · exact (h.ne_zero hx).elim
    · exact h
    · exact (h.ne_zero hz).elim
  rw [hv.eq_iff rep_zero]
  refine ⟨hy.unit, ?_⟩
  funext i
  fin_cases i
  · exact (mul_zero _).trans hx.symm
  · exact mul_one _
  · exact (mul_zero _).trans hz.symm

@[elab_as_elim] lemma casesField {E : EC k} {motive : E.Pt → Prop} (P : E.Pt)
    (zero : motive 0) (aff : ∀ x y h, motive (E.aff x y h)) : motive P := by
  by_cases he : P = 0
  · exact he.symm ▸ zero
  rw [← (isAff_iff.mpr he).aff]
  exact aff ..

lemma isAff_map_iff [IsLocalRing R] [IsLocalRing S] (f : R →+* S) [IsLocalHom f] :
    (P.map f).IsAff ↔ P.IsAff := by
  obtain ⟨v,hv⟩ := P.exists_rep
  rw [(hv.map f).isAff_iff, hv.isAff_iff, Function.comp_apply]
  exact isUnit_map_iff f _

lemma isAff_residue [IsLocalRing R] :
    P.IsAff ↔ P.map (IsLocalRing.residue R) ≠ 0 :=
  (isAff_map_iff _).symm.trans isAff_iff

end Pt

end EC
end OAI.NumberTheory.Transcendence.Modularity
