module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CICoordinates
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CILift
public import OAI.NumberTheory.Transcendence.Geo.Kahler.ProjectiveChange
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameBase

/-!
# Markings on a complete intersection

We mark middle cohomology by frames, with rational basis an integral basis.
As bilinear form we use the polarization associated to a chosen polarizing
class on the ambient projective space; we keep track of its matrix.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Matrix Module
open scoped ComplexOrder

namespace OAI.NumberTheory.Transcendence
open Cell Betti

namespace Betti.CupIso

variable {S T : Scheme.{0}} {s : S.pt ℂ} {t : T.pt ℂ} {X : SFT S} {Y : SFT T}
  (e : CupIso (X.pt s) (Y.pt t)) {i : ℤ}

def cellMap (R : Type) [CommRing R] (i : ℤ) :
    (single X).HB s R i ≃ₗ[R] (single Y).HB t R i :=
  (singleB s R i X).trans ((e.map R i).trans (singleB t R i Y).symm)

variable {R : Type} [CommRing R]

lemma cellMap_apply (x) :
    singleB t R i Y (e.cellMap R i x) = e.map R i (singleB s R i X x) :=
  LinearEquiv.apply_symm_apply ..

lemma cast (L : Type) [CommRing L] [Algebra R L] (x) :
    (single Y).castB t i R L (e.cellMap R i x) =
      e.cellMap L i ((single X).castB s i R L x) := by
  apply (singleB t L i Y).injective
  rw [singleB_castB, cellMap_apply, cellMap_apply, singleB_castB, extend]

lemma symm_cellMap : e.symm.cellMap R i = (e.cellMap R i).symm := rfl

variable {n : Type} {b : Basis n ℚ ((single X).HB s ℚ i)}
  (hb : (single X).IntegralBasis s i b)
include hb

set_option backward.isDefEq.respectTransparency false in
lemma integral :
    (single Y).IntegralBasis t i (b.map (e.cellMap ℚ i)) :=
  hb.transport (e.cellMap ℤ i) ((e.cellMap ℚ i).toLinearMap.restrictScalars ℤ)
    (e.cast ℚ)
    (by rw [(e.cellMap ℤ i).surjective.range_eq, Submodule.span_univ])
    (fun _ => b.map_apply ..)

lemma integralMatrix [Fintype n] [DecidableEq n]
    {c : Basis n ℚ ((single Y).HB t ℚ i)}
    (hc : (single Y).IntegralBasis t i c) :
    ∃ g : GL n ℤ, g.val.map (algebraMap ℤ ℚ) =
      LinearMap.toMatrix b c (e.cellMap ℚ i).toLinearMap := by
  obtain ⟨M,hM⟩ := hb.exists_matrix hc (e.cellMap ℤ i)
    (e.cellMap ℚ i).toLinearMap (e.cast ℚ)
  obtain ⟨N,hN⟩ := hc.exists_matrix hb (e.symm.cellMap ℤ i)
    (e.symm.cellMap ℚ i).toLinearMap (e.symm.cast ℚ)
  rw [symm_cellMap] at hN
  refine ⟨⟨M,N,?_,?_⟩,hM⟩
  all_goals
    apply Matrix.map_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)
    dsimp only
    rw [Matrix.map_mul, hM, hN, ← LinearMap.toMatrix_comp,
      Matrix.map_one _ (map_zero (algebraMap ℤ ℚ)) (map_one _)]
    simp

end Betti.CupIso
namespace MumfordTate.H.CI
open PSpace Groups

variable {P : Format} {K L : Type} [Field K] [Field L]

namespace Eqns

abbrev fiberCell (f : Eqns P K) := single f.scheme

abbrev an (f : Eqns P K) (s : K →+* ℂ) := f.scheme.pt (Sp.pt s)

abbrev frame (f : Eqns P K) (s : K →+* ℂ) (n : Type) :=
  f.fiberCell.Frames s P.m n

end Eqns

variable [Geo.Comparison] (A : ArchInput) (s : K →+* ℂ)

namespace ArchInput

abbrev weil : Gauge s := (A.rule.slot weilParam).gauge s

def ambient (P : Format) : cohom ℚ ((rel P.J _).pt (Sp.pt s)) 2 :=
  ((A.polarizes s).projective P.J).choose

lemma ambient_good (P : Format) :
    ProjectivePolarizing (Sp.pt s) (fun X i => (A.weil s).ordinary X i) (A.ambient s P) :=
  ((A.polarizes s).projective P.J).choose_spec

def hyper (f : Eqns P K) : cohom ℚ (f.an s) 2 :=
  pullH ℚ (f.ι.an (Sp.pt s)) 2 (A.ambient s P)

variable {f : Eqns P K}

lemma polarizing (hf : f.Good) :
    Polarizing P.m (A.hyper s f) (fun i => (A.weil s).ordinary f.scheme i) :=
  A.ambient_good s P _ _ _ hf.smooth hf.rdim inferInstance

def form (hf : f.Good) :
    LinearMap.BilinForm ℚ (f.fiberCell.HB (Sp.pt s) ℚ P.m) :=
  let e := (singleB (Sp.pt s) ℚ P.m f.scheme).toLinearMap
  LinearMap.BilinForm.comp ((A.polarizing s hf).form P.m) e e

end ArchInput

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Markings, with indicated form matrix. -/
structure Mark (b : Matrix n n ℚ) (f : Eqns P K) where
  good : f.Good
  r : f.frame s n
  integral : f.fiberCell.IntegralBasis _ _ r.b
  matrix : LinearMap.BilinForm.toMatrix r.b (A.form s good) = b

lemma Mark.exists_mark {f : Eqns P K} (hf : f.Good) :
    ∃ (m : ℕ) (b : Matrix (Fin m) (Fin m) ℚ), Nonempty (Mark A s b f) := by
  obtain ⟨m,v,h⟩ := f.fiberCell.exists_integralBasis (Sp.pt s) P.m
  exact ⟨m,_,⟨hf,.ofB v,h,rfl⟩⟩

variable {A s} {b : Matrix n n ℚ}

namespace Mark

variable {f : Eqns P K} (i : Mark A s b f)

/-- The flag in these marked coordinates. -/
def flag := (A.rule.obj i.r).F id

lemma gaugePolar :
    (f.fiberCell.gsys s P.m i.r.b).IsPolarization (A.weil s)
      ((GSys.tate s).linePow (- (P.m : ℤ))) (cx b) := by
  have hm : cx b = LinearMap.BilinForm.toMatrix (ordinaryBasis f.scheme s P.m i.r.b)
      ((A.polarizing s i.good).formC P.m) := by
    ext j k
    rw [LinearMap.BilinForm.toMatrix_apply, ordinaryBasis_apply, ordinaryBasis_apply,
      Polarizing.formC_extend]
    unfold cx
    rw [Matrix.map_apply, ← congrFun (congrFun i.matrix j) k, LinearMap.BilinForm.toMatrix_apply]
    rfl
  rw [hm]
  exact ((A.polarizes s).polar _ _ (A.polarizing s i.good) _).isPolarization _

lemma positive :
    (cx b * ((A.rule.obj i.r).T weilParam).val).PosDef := by
  rw [← A.natural.slot .top]
  exact i.gaugePolar.posDef

lemma hodge {f : Eqns P ℂ} (j : Mark A (.id _) b f) :
    Hodge (A.rule.obj j.r) id P.m (cx b) := by
  have := j.good.smooth
  exact ⟨A.bounds j.r, j.positive⟩

end Mark

/-! ## Similitudes and transport -/

section Move

variable {t : L →+* ℂ} {f : Eqns P K} {f' : Eqns P L}

/-- A transport in cohomology matching the polarizing classes
up to scale (with corresponding form multiplier q). -/
def Move (A : ArchInput) (q : ℚ) (e : CupIso (f.an s) (f'.an t)) : Prop :=
  ∃ a : ℚ, a ≠ 0 ∧ e.map ℚ 2 (A.hyper s f) = a • A.hyper t f' ∧ q = a ^ (P.m : ℤ)

namespace Move

variable {q : ℚ} {e : CupIso (f.an s) (f'.an t)}

lemma one (he : e.map ℚ 2 (A.hyper s f) = A.hyper t f') : Move A 1 e :=
  ⟨1,one_ne_zero, by simpa using he, by simp⟩

variable (h : Move A q e)
include h

lemma symm : Move A q⁻¹ e.symm := by
  obtain ⟨a,ha,m,rfl⟩ := h
  refine ⟨a⁻¹,inv_ne_zero ha,?_,by rw [_root_.inv_zpow]⟩
  apply (e.map ℚ 2).injective
  rw [CupIso.symm_map, LinearEquiv.apply_symm_apply, map_smul, m, inv_smul_smul₀ ha]

lemma form (hf : f.Good) (hf' : f'.Good) :
    (A.form t hf').comp (e.cellMap ℚ P.m).toLinearMap (e.cellMap ℚ P.m).toLinearMap =
      q • A.form s hf := by
  obtain ⟨a,ha,m,rfl⟩ := h
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  let u (z) := singleB (Sp.pt t) ℚ P.m f'.scheme (e.cellMap ℚ P.m z)
  change (A.polarizing t hf').form P.m (u x) (u y) = _
  rw [show u = _ from funext e.cellMap_apply]
  exact e.similitude (A.polarizing s hf) (A.polarizing t hf') ha m _ _ _

variable {b' : Matrix n n ℚ}

/-- Transport mark; here allow a supplied matching frame (so that we
can control even the de Rham basis, as in `Mark.baseChange`). -/
def transportFrame (i : Mark A s b f) (hf' : f'.Good) (hb : q • b = b')
    (r : f'.frame t n) (hr : r.b = i.r.b.map (e.cellMap ℚ P.m)) :
    Mark A t b' f' where
  good := hf'
  r := r
  integral := hr.symm ▸ (e.integral i.integral)
  matrix := by
    rw [hr, ← hb]
    calc
      _ = LinearMap.BilinForm.toMatrix i.r.b
            ((A.form t hf').comp (e.cellMap ℚ P.m).toLinearMap (e.cellMap ℚ P.m).toLinearMap) := by
        ext; simp [LinearMap.BilinForm.toMatrix_apply]
      _ = _ := by rw [h.form i.good hf', map_smul, i.matrix]

def transport (i : Mark A s b f) (hf' : f'.Good) (hb : q • b = b') :
    Mark A t b' f' :=
  h.transportFrame i hf' hb (.ofB _) rfl

lemma transport_b (i : Mark A s b f) (hf' : f'.Good) (hb : q • b = b') :
    (h.transport i hf' hb).r.b = i.r.b.map (e.cellMap ℚ P.m) := rfl

omit h in
lemma isometry (h : Move A 1 e) (i : Mark A s b f) (j : Mark A t b f') :
    ∃ g : GL n ℤ, (zmat g).val =
        LinearMap.toMatrixOver (algebraMap ℚ ℂ) i.r.b j.r.b (e.cellMap ℚ P.m).toLinearMap ∧
      (zmat g).valᵀ * cx b * (zmat g).val = cx b := by
  obtain ⟨g,hg⟩ := e.integralMatrix i.integral j.integral
  have eg : (zmat g).val =
        LinearMap.toMatrixOver (algebraMap ℚ ℂ) i.r.b j.r.b (e.cellMap ℚ P.m).toLinearMap := by
    rw [LinearMap.toMatrixOver, ← hg, Matrix.map_map,
      ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ]
    rfl
  have hh := congrArg (LinearMap.BilinForm.toMatrix i.r.b) (h.form i.good j.good)
  rw [one_smul, LinearMap.BilinForm.toMatrix_comp j.r.b, j.matrix, i.matrix] at hh
  exact ⟨g, eg, by rw [eg, LinearMap.toMatrixOver, cx, ← transpose_map, ← Matrix.map_mul,
    ← Matrix.map_mul, hh]⟩

end Move
end Move

/-! ## Lifted projective changes of coordinates -/

section

variable {f f' f'' : Eqns P K} {g : GL P.J K}

namespace Eqns.Lift

variable (h : f.Lift f' g)

abbrev cell : f.fiberCell ⟶ f'.fiberCell :=
  singleMap h.iso.hom

def cup (s : K →+* ℂ) : CupIso (f'.an s) (f.an s) :=
  .pullHomeo (h.iso.hom.an (Sp.pt s))
    ((SFT.Cart.ofIso h.iso).isHomeomorph_an (Scheme.pt.pt_id _))

variable (A s)

omit [Geo.Comparison] in
lemma cup_cellMap (R : Type) [CommRing R] (m : ℤ) :
    ((h.cup s).cellMap R m).toLinearMap = pullB (Sp.pt s) R m h.cell := by
  ext
  apply (singleB (Sp.pt s) R m f.scheme).injective
  rw [LinearEquiv.coe_coe, CupIso.cellMap_apply, cell, singleB_pullB]; rfl

lemma move (p : ProjectiveRanks) : Move A 1 (h.cup s) := by
  apply Move.one
  change pullH ℚ _ _ _ = _
  rw [ArchInput.hyper, ← pullH_comp_apply, ← SFT.comp_an, ← h.sq, SFT.comp_an,
    pullH_comp_apply, (p (Sp.pt s)).pull_relGL]; rfl

end Eqns.Lift

namespace Mark

/-- Relation from lifted projective transformations, remembering the
pullback matrix in marked coordinates. -/
def Rel (i : Mark A s b f) (j : Mark A s b f') (z : GL n ℤ) : Prop :=
  ∃ (g : GL P.J K) (h : f.Lift f' g),
    pullMat s h.cell j.r.b i.r.b = (zmat z).val

lemma match_of_equiv (p : ProjectiveRanks) (equiv : f.ProjEquiv f')
    (i : Mark A s b f) (j : Mark A s b f') :
    ∃ z, Rel i j z ∧ Carries (cx b) z j.flag i.flag := by
  obtain ⟨g,h⟩ := equiv
  obtain ⟨z,hz,iso⟩ := (h.move A s p).isometry j i
  rw [h.cup_cellMap] at hz
  exact ⟨z, ⟨g,h,hz.symm⟩, carries_of_isHom (hz.symm ▸ A.natural.pull .top h.cell j.r i.r) iso _⟩

variable {i : Mark A s b f} {j : Mark A s b f'} {k : Mark A s b f''}
  {u v : GL n ℤ}

lemma Rel.trans (r : Rel i j u) (r' : Rel j k v) : Rel i k (u*v) := by
  obtain ⟨g,h,e⟩ := r
  obtain ⟨g',h',e'⟩ := r'
  refine ⟨_,h.trans h',?_⟩
  rw [map_mul, Units.val_mul, ← e, ← e', pullMat, pullB, Eqns.Lift.cell, h.trans_hom,
    singleMap_comp, pullS_comp, LinearMap.toMatrixOver_comp _ _ j.r.b]

lemma Rel.symm (r : Rel i j u) : Rel j i u⁻¹ := by
  obtain ⟨g,h,e⟩ := r
  refine ⟨_,h.symm,?_⟩
  apply (zmat u).isUnit.mul_left_cancel
  rw [map_inv, Units.mul_inv, ← e]
  unfold pullMat pullB Eqns.Lift.cell
  rw [← LinearMap.toMatrixOver_comp, ← pullS_comp, h.symm_hom, ← singleMap_comp,
    Iso.hom_inv_id, singleMap_id, pullS_id, LinearMap.toMatrixOver_id]

end Mark
end

/-! ## Base change with a fixed scale -/

namespace Eqns

section
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

abbrev cartAlong (f : Eqns P R) (a : R →+* S) {f' : Eqns P S} (e : f.map a = f') :=
  Along.singleCart (f.cart a e)

omit [Geo.Comparison] in
lemma cartAlong_comp {f : Eqns P R} {f' : Eqns P S} {f'' : Eqns P T}
    {a : R →+* S} {b : S →+* T} {c : R →+* T} (eq : b.comp a = c)
    (e : f.map a = f') (e' : f'.map b = f'') (e'' : f.map c = f'') :
    (f'.cartAlong b e').comp' (f.cartAlong a e) (Sp.map c) (by rw [← Sp.map_comp, eq]) =
      f.cartAlong c e'' := by
  simp only [cartAlong, Along.singleCart, Along.single_comp', cart_comp eq e e' e'']

end

variable (f : Eqns P K)

def baseCup (s : K →+* ℂ) : CupIso (f.an s) ((f.map s).an (.id _)) :=
  .pullHomeo ((f.cart s rfl).an (Geo.hol_pt_comp (RingHom.id_comp s)))
    ((f.cart s rfl).isHomeomorph_an _)

/-- Base-changed frames (both Betti and de Rham bases). -/
def baseFrame (r : f.frame s n) : (f.map s).frame (.id _) n :=
  r.along (Along.isCart_singleCart (f.cart s rfl)) (RingHom.id_comp s)

omit [DecidableEq n] [Fintype n] in
lemma baseFrame_b (r : f.frame s n) :
    (f.baseFrame r).b = r.b.map ((f.baseCup s).cellMap ℚ P.m) := by
  ext j
  apply (singleB (Sp.pt (.id ℂ)) ℚ P.m (f.map s).scheme).injective
  rw [baseFrame, Frames.along_b, Along.singleB_pullB_cart, Basis.map_apply, CupIso.cellMap_apply]
  rfl

omit [DecidableEq n] [Fintype n] in
lemma baseFrame_d (r : f.frame s n) (j : n) :
    (f.baseFrame r).d j = (f.cartAlong s rfl).pullD P.m (r.d j) :=
  Frames.along_d ..

lemma baseFrame_period (r : f.frame s n) :
    (f.baseFrame r).period = r.period :=
  r.along_period ..

end Eqns

structure Scale (A : ArchInput) (P : Format) (s : K →+* ℂ) (q : ℚ) : Prop where
  ne : q ≠ 0
  move (f : Eqns P K) : Move A q (f.baseCup s)

lemma exists_scale (p : ProjectiveRanks) (A : ArchInput) (P : Format) (s : K →+* ℂ) :
    ∃ q, Scale A P s q := by
  let h := Geo.hol_pt_comp (RingHom.id_comp s)
  obtain ⟨a, ne, e⟩ := ProjectivePolarizing.compare p
    (A.ambient_good (.id ℂ) P) (A.ambient_good s P) _
    ((relCart P.J (Sp.map s)).isHomeomorph_an h)
  refine ⟨a ^ (P.m : ℤ), zpow_ne_zero _ ne, fun f => ⟨a, ne, ?_, rfl⟩⟩
  change pullH ℚ _ _ _ = _
  rw [ArchInput.hyper, ArchInput.hyper, ← pullH_comp_apply,
    ← (f.comm_cart s rfl).an, pullH_comp_apply, e, map_smul]

variable {f : Eqns P K} {q : ℚ} {b' : Matrix n n ℚ}

namespace Mark

def baseChange (i : Mark A s b f) (scale : Scale A P s q) (hb : q • b = b') :
    Mark A (.id _) b' (f.map s) :=
  (scale.move f).transportFrame i (i.good.map s) hb (f.baseFrame i.r) (f.baseFrame_b i.r)

variable (i : Mark A s b f) (scale : Scale A P s q) (hb : q • b = b')

lemma baseChange_r : (i.baseChange scale hb).r = f.baseFrame i.r := rfl

lemma baseChange_obj :
    A.rule.obj (i.baseChange scale hb).r = A.rule.obj i.r :=
  A.natural.obj_along (Along.isCart_singleCart _) (RingHom.id_comp s) .top i.r

lemma baseChange_flag : (i.baseChange scale hb).flag = i.flag := by
  rw [flag, flag, baseChange_obj]

lemma baseChange_iff (hf : f.Good) (scale : Scale A P s q) (hb : q • b = b') :
    Nonempty (Mark A s b f) ↔ Nonempty (Mark A (.id _) b' (f.map s)) :=
  ⟨fun h => h.map (fun j => j.baseChange scale hb),
   fun h => h.map (fun j =>
    (scale.move f).symm.transport j hf (by rw [← hb, inv_smul_smul₀ scale.ne]))⟩

end Mark
end MumfordTate.H.CI
end OAI.NumberTheory.Transcendence
