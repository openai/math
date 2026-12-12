module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorPoint
public import OAI.NumberTheory.Transcendence.Deep.Frob.Op
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohOps
public import OAI.NumberTheory.Transcendence.Geo.Log.SecInto
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-!
# Testing the crystalline operator at finite level

`Box.QPoints.testPull` pulls from singleton de Rham cohomology
of a model over ℤ/pˢ to cube total cohomology. For classes from a
global form, `rep_insert` computes this as represented by the
point-evaluation at the full vertex. `testPull_frob` computes after
Frobenius: change the points by the cube-side Frobenius lift. Thus
`rep_finiteImage` computes the result for Frobenius iterates applied
to a class from a global form on the arithmetic model.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector

open CategoryTheory AlgebraicGeometry LogSch LogFam Opposite Vertex Cell Classical


variable {n : ℕ}

/-! ### Augmentation to a single object -/

abbrev seed : Cell Unit := Cell.single ()

abbrev terminal (n : ℕ) : (Vertex n)ᵒᵖ ⥤ Unit := (Functor.const _).obj ()

def augmentation (n : ℕ) : (cell n).map (terminal n) ⟶ seed where
  f a _ := if a = full n then FreeAbelianGroup.of (𝟙 ()) else 0
  f_deg a _ h := ite_eq_right (by rintro rfl; exact h rfl)
  comm a _ := by
    simp only [seed, terminal, Cell.single_d, map_const_d,
      ZArrow.comp_zero, ZArrow.zero_comp, Finset.sum_const_zero]

section
variable {P : Unitᵒᵖ ⥤ Cx} {Q : BoxPresheaf n}
    (η : Cx.NatX ((terminal n).op ⋙ P) Q)

def augment : (seed.coh P).Hom ((cell n).coh Q) :=
  ((cell n).cohNat η).comp
    (((cell n).cohMapIso _ _).hom.comp (Cell.pull P (augmentation n)))

lemma val_augment (i : ℤ) (x : (seed.coh P).E i) (a : Vertex n) (q : ℤ) :
    ((augment η).f i x).val a q =
      if a = full n then (η.app (op (op a))).f q (x.val () q) else 0 := by
  by_cases h : a = full n
  all_goals simp [augment, val_pull, augmentation, h]
  rfl

lemma augment_square {R : Unitᵒᵖ ⥤ Cx} {S : BoxPresheaf n}
    (ζ : Cx.NatX ((terminal n).op ⋙ R) S)
    (f : (P.obj (op ())).Hom (R.obj (op ()))) (g : Cx.NatX Q S)
    (e : let b := op (op (full n)); (g.app b).comp (η.app b) = (ζ.app b).comp f) :
    ((cell n).cohNat g).comp ((augment η).comp (cohSingleIso P ()).inv) =
      (augment ζ).comp ((cohSingleIso R ()).inv.comp f) := by
  refine Cx.Hom.ext fun i x => coh_ext' _ fun a j h => ?_
  simp only [Cx.Hom.comp_f, AddMonoidHom.comp_apply, val_cohNat, val_augment]
  split
  · subst a
    change (0:ℤ) + j = i at h
    rw [zero_add] at h
    subst j
    rw [cohSingleIso_inv_apply, cohSingleIso_inv_apply]
    exact congrArg (fun u => u.f i x) e
  · exact map_zero _

end

variable {K : Type} [CommRing K]

abbrev shape (X : SchFT K) : Unit ⥤ SchFT K := (Functor.const _).obj X

abbrev unitFam (X : SchFT K) := shape X ⋙ ofSFT _

abbrev SeedH (X : SchFT K) := hcell (unitFam X) seed

attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into
  space Map.space spaceScalar

open Geo

abbrev Seed (X : SchFT K) := seed.coh (DR (unitFam X))

def shed (X : SchFT K) : Seed X ≅ (N K).obj (op X) :=
  cohSingleIso (DR (unitFam X)) ()

/-- Insert a form into the singleton cell. -/
def insertSeed (X : SchFT K) : (gforms X).Hom (Seed X) :=
  (shed X).inv.comp ((fam X).secInto)

lemma val_insertSeed (X : SchFT K) (i : ℤ) (a) :
    ((insertSeed X).f i a).val () i = (fam X).secInto.f i a :=
  Cx.iso_inv_hom_apply (shed X) _

namespace Box

open Deep.Crys

variable (B : Box n) (p : Nat.Primes) (s : ℕ)

/-- Spec of the cube of rings. -/
@[implicit_reducible]
def QFam : (Vertex n)ᵒᵖ ⥤ LogFam (units (Sp (ZMod (p.val^s)))) where
  obj a := aff (B.modToQ p s a.unop)
  map f := affMap _ _ (𝟙 _) (B.Qface p s f.unop)
  map_id a := by
    refine Map.ext (toUnits_ext ?_)
    change Sp.map (B.Qface p s (𝟙 _)) = 𝟙 _
    rw [show B.Qface p s (𝟙 a.unop) = RingHom.id _ from RingHom.ext (B.Qface_id p s),
      Sp.map_id]
  map_comp f g := by
    refine Map.ext (toUnits_ext ?_)
    have e : B.Qface p s (f ≫ g).unop = (B.Qface p s f.unop).comp (B.Qface p s g.unop) :=
      RingHom.ext fun _ => Qface_comp ..
    exact (congrArg Sp.map e).trans (Sp.map_comp _ _)

def QPhi (u : units (Sp (ZMod (p.val^s))) ⟶ units (Sp (ZMod (p.val^s)))) :
    DMap (B.QFam p s) (B.QFam p s) u where
  app a := affMap _ _ u (B.Qphi p s)
  naturality f := by
    apply toUnits_ext
    change Sp.map (B.Qface p s f.unop) ≫ Sp.map (B.Qphi p s) =
      Sp.map (B.Qphi p s) ≫ Sp.map (B.Qface p s f.unop)
    rw [← Sp.map_comp, ← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext (fun x => (B.Qphi_face p s _ x).symm))

lemma QPhi_lifts (u) (a) : Lifts p.val ((B.QPhi p s u).app a).hom :=
  lifts_sp (B.Qphi p s) (fun x => by
    obtain ⟨y,e⟩ := B.Qphi_mod p s x
    rw [e, add_sub_cancel_left]
    exact dvd_mul_right _ _)

variable {B p s}

namespace QPoints

variable (X : SchFT (ZMod (p.val^s))) (q : B.QPoints p s X.X)

def map : DMap (B.QFam p s) (terminal n ⋙ unitFam X) (𝟙 _) where
  app a := pointMap X (q.pt a.unop) _
  naturality f := toUnits_ext <|
    (congrArg Scheme.pt.hom (q.face f.unop)).trans (Category.comp_id _).symm

def toH (i : ℤ) : SeedH X i →+ hcell (B.QFam p s) (cell n) i :=
  (augment (P := DR (unitFam X)) (q.map X).dr).H i

lemma toH_eq (i : ℤ) (x) : q.toH X i x =
    (q.map X).hcell (cell n) i
      (hpre (unitFam X) (terminal n) (cell n) i
        (hpull (unitFam X) (augmentation n) i x)) := by
  rw [toH, augment, Cx.Hom.comp_H, Cx.Hom.comp_H]
  rfl

lemma toH_frob (o : Op) (r : Pad p.val (ZMod (p.val^s))) (h : HasCoord (unitFam X))
    (i : ℤ) (x) :
    q.toH X i (o.frob r h seed i x) = q.step.toH X i x := by
  rw [toH_eq, toH_eq, o.frob_hpull, o.frob_whisker,
    o.test_frob _ _ _ (fun _ => units_isCancel _) _ (B.QPhi_lifts p s _),
    ← AddMonoidHom.comp_apply, ← DMap.hcell_comp]
  rw [DMap.hcell_congr ((q.map X).comp (B.QPhi p s _)) (q.step.map X) (fun _ => toUnits_ext rfl)]

end QPoints

variable (B p s)

def QBridge : Cx.NatX (B.Qpresheaf p s) (DR (B.QFam p s)) where
  app a := ((B.QFam p s).obj a.unop).secInto.comp (adSec _)
  naturality {a b} g := by
    let f := (B.QFam p s).map g.unop
    change f.dr.comp _ = _
    erw [← Cx.Hom.comp_assoc, f.dr_secInto, Cx.Hom.comp_assoc, Cx.Hom.comp_assoc]
    have e : f.sec.comp (adSec (B.modToQ p s a.unop.unop)) =
        (adSec (B.modToQ p s b.unop.unop)).comp ((B.Qpresheaf p s).map g) :=
      affMap_adSec (B.modToQ p s a.unop.unop) (B.modToQ p s b.unop.unop)
        (𝟙 (units (Sp (ZMod (p.val^s))))) (B.Qface p s g.unop.unop)
    exact congrArg ((B.QFam p s).obj b.unop).secInto.comp e

def bridge : (B.Qcx p s).Hom ((cell n).coh (DR (B.QFam p s))) :=
  (cell n).cohNat (B.QBridge p s)

lemma bridge_qiso : (B.bridge p s).Qiso := by
  apply (cell n).qiso_cohNat
  intro a
  have : IsAffine (aff (B.modToQ p s a)).X := inferInstanceAs (IsAffine (Sp _))
  exact (secInto_qiso_strict (aff (B.modToQ p s a)) (unitsMap_strict _)).comp
    (Cx.Hom.qiso_of_bijective _ (adSec_bijective _))

variable {B p s}

namespace QPoints

variable (X : SchFT (ZMod (p.val^s))) (q : B.QPoints p s X.X)

abbrev tower : Unitᵒᵖ ⥤ Cx := (Functor.const _).obj (gforms X)

def eval : Cx.NatX ((terminal n).op ⋙ tower X) (B.Qpresheaf p s) where
  app a := globalEval X (q.pt a.unop.unop)
  naturality {a b} f := by
    change _ = (globalEval X (q.pt b.unop.unop)).comp _
    rw [← q.face f.unop.unop]
    refine Cx.Hom.ext (fun i x => ?_)
    change (adMap (B.Qface p s f.unop.unop)).cx.f i _ =
      (globalEval X ((q.pt a.unop.unop).map _)).f i x
    apply GA.Piece.ext
    exact (globalEval_pt_map X _ _ i x).symm

def echo : (gforms X).Hom (B.Qcx p s) :=
  (augment (q.eval X)).comp (cohSingleIso (tower X) ()).inv

lemma val_echo (i : ℤ) (x) :
    ((q.echo X).f i x).val (full n) i = (globalEval X (q.pt (full n))).f i x := by
  rw [echo, Cx.Hom.comp_f, AddMonoidHom.comp_apply, val_augment, ite_eq_left rfl, cohSingleIso_inv_apply]
  rfl

lemma val_echo_ne (i : ℤ) (x) (a) (ha : a ≠ full n) (j) :
    ((q.echo X).f i x).val a j = 0 := by
  rw [echo, Cx.Hom.comp_f, AddMonoidHom.comp_apply, val_augment, ite_eq_right ha]

lemma square : (B.bridge p s).comp (q.echo X) =
    (augment (P := DR (unitFam X)) (q.map X).dr).comp (insertSeed X) := by
  refine augment_square (q.eval X) (R := DR (unitFam X)) (q.map X).dr
    (fam X).secInto (B.QBridge p s) (Cx.Hom.ext fun i x => ?_)
  let f := (q.map X).app (op (full n))
  change (aff (B.modToQ p s (full n))).secInto.f i
    ((adSec (B.modToQ p s (full n))).f i ((globalEval X (q.pt (full n))).f i x)) = _
  rw [adSec_globalEval]
  exact (congrArg (fun u => u.f i x) f.dr_secInto).symm

/-- Pull to the ring-level cubical cohomology. -/
def testPull (i : ℤ) : SeedH X i →+ (B.Qcx p s).H i :=
  ((B.bridge_qiso p s).equiv i).symm.toAddMonoidHom.comp (q.toH X i)

lemma testPull_frob (o : Op) (r : Pad p.val (ZMod (p.val^s))) (h : HasCoord (unitFam X))
    (i : ℤ) (k : ℕ) (x) :
    q.testPull X i ((o.frob r h seed i)^[k] x) =
      (step^[k] q).testPull X i x := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply step, ← ih, testPull,
      AddMonoidHom.comp_apply, toH_frob]
    rfl

lemma testPull_insert (i : ℤ) (x) :
    q.testPull X i ((insertSeed X).H i x) = (q.echo X).H i x :=
  (AddEquiv.symm_apply_eq ((B.bridge_qiso p s).equiv i)).mpr (Cx.Hom.H_square (q.square X) i x).symm

lemma rep_insert (x : (gforms X).E ((n:ℤ)+1)) (hx : (gforms X).Cycle x) :
    B.QRep p (q.testPull X _ ((insertSeed X).H _ ((gforms X).cl x)))
      ((globalEval X (q.pt (full n))).f _ x).val := by
  rw [testPull_insert, Cx.Hom.H_cl _ hx]
  exact ⟨_, hx.map _, rfl, q.val_echo_ne X _ x, by rw [q.val_echo]⟩

lemma rep_finiteImage (o : Op) (r : Pad p.val (ZMod (p.val^s)))
    (h : HasCoord (unitFam X)) [QLZ K] {Y : SchFT K}
    {u : units (Sp (ZMod (p.val^s))) ⟶ units (Sp K)}
    (v : (fam X).Map (fam Y) u)
    (y : Y.X.pt (B.O p (full n)))
    (eqn : v.hom.hom.pt (q.pt (full n)) = y.map (B.red p s))
    (a : (gforms Y).E ((n:ℤ)+1)) (ha : (gforms Y).Cycle a) (k : ℕ) :
    B.QRep p (q.testPull X _ ((o.frob r h seed _)^[k]
      ((insertSeed X).H _ (v.sec.H _ ((gforms Y).cl a)))))
      (B.finiteImage p ((globalEval Y y).f _ a).val s k) := by
  have e : v.hom.hom.pt ((step^[k] q).pt (full n)) =
      y.map (((B.Qphi p s)^k).comp (B.red p s)) := by
    rw [steps_pt, Scheme.pt.pt_map, eqn, Scheme.pt.map_map]
  erw [testPull_frob, Cx.Hom.H_cl v.sec ha]
  have h' := (step^[k] q).rep_insert X _ (ha.map v.sec)
  rw [globalEval_natural (X := Y) (Y := X) v y _ _ e] at h'
  exact h'

end QPoints
end Box

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector
