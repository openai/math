module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CrossCone
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Peel
public import OAI.NumberTheory.Transcendence.Geo.Cx.KunnethExact

/-!
# Künneth for cohomology of cells

`Cx.Cross.kunneth_cell`: for bilinear cross products, Künneth extends
to cells over a field.
Also more general version over a commutative ring assuming flatness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cx.Cross

open CategoryTheory Cell Opposite

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
         {F : C × D ⥤ E}
         {P : Cᵒᵖ ⥤ Cx} {Q : Dᵒᵖ ⥤ Cx} {U : Eᵒᵖ ⥤ Cx}
         {p : Cross F P Q U}
         {A A' : Cell C} {B B' : Cell D}

private lemma qpull (f : A ⟶ A') [IsIso f] : (pull P f).Qiso :=
  iso_qiso (asIso (pull P f))

private lemma acyc [IsEmpty A.ι] : (A.coh P).Acyclic := by
  have h (i) : Subsingleton ((A.coh P).E i) := ⟨fun _ _ => by ext j; exact isEmptyElim j⟩
  intro i; infer_instance

section
variable {R : Type*} [CommRing R] [ScalarF R P] [ScalarF R Q] [ScalarF R U]
  (bilin : p.Bilinear R)
include bilin

lemma kunneth_cell_single_iff (X Y) :
    (p.cell (Cell.single X) (Cell.single Y)).Kunneth R ↔
      (p.app X Y).Kunneth R :=
  (p.cell_single X Y).kunneth_iff bilin.cell (bilin X Y)
    (cohSingleIso_linear P R X) (cohSingleIso_linear Q R Y)
    (iso_qiso _) (iso_qiso _) ((iso_qiso _).comp (qpull _))

lemma kunneth_cell_iso (e : A ≅ A') (d : B ≅ B') :
    (p.cell A B).Kunneth R ↔ (p.cell A' B').Kunneth R :=
  (p.cell_naturality e.inv d.inv).kunneth_iff bilin.cell bilin.cell
    (pull_linear P R _) (pull_linear Q R _) (qpull _) (qpull _) (qpull _)

lemma kunneth_cell_emptyLeft [IsEmpty A.ι] : (p.cell A B).Kunneth R := by
  have : IsEmpty (tensor F A B).ι := inferInstanceAs (IsEmpty (A.ι × B.ι))
  exact (Pairing.kunneth_iff_acyclic_left bilin.cell acyc).mpr acyc

lemma kunneth_cell_emptyRight [IsEmpty B.ι] : (p.cell A B).Kunneth R := by
  have : IsEmpty (tensor F A B).ι := inferInstanceAs (IsEmpty (A.ι × B.ι))
  exact (Pairing.kunneth_iff_acyclic_right bilin.cell acyc).mpr acyc

lemma kunneth_cell_shiftLeft_iff (s : ℤ) :
    (p.cell (A.shift s) B).Kunneth R ↔ (p.cell A B).Kunneth R :=
  ((p.cell_shiftLeft A B s).kunneth_iff bilin.cell (bilin.cell.shiftLeft _)
      (cohShiftIso_linear P R s) Hom.linear_id (iso_qiso _) Hom.qiso_id
      ((iso_qiso _).comp (qpull _))).trans Pairing.shiftLeft_kunneth_iff

lemma kunneth_cell_shiftRight_iff (s : ℤ) :
    (p.cell A (B.shift s)).Kunneth R ↔ (p.cell A B).Kunneth R :=
  ((p.cell_shiftRight A B s).kunneth_iff bilin.cell (bilin.cell.shiftRight _)
      Hom.linear_id (cohShiftIso_linear Q R s) Hom.qiso_id (iso_qiso _)
      ((iso_qiso _).comp (qpull _))).trans Pairing.shiftRight_kunneth_iff

lemma kunneth_cell_coneLeft (flat : ∀ i, Module.Flat R ((B.coh Q).H i))
    (h : (p.cell A B).Kunneth R) (h' : (p.cell A' B).Kunneth R) (f : A ⟶ A') :
    (p.cell (Cell.cone f) B).Kunneth R := by
  have k := fiber.kunneth_pairingLeft (p.cell_naturalityLeft f B) flat h' h
  exact ((p.cell_coneLeft f B).kunneth_iff bilin.cell k.bilinear
    (cohConeIso_linear P R f) Hom.linear_id (iso_qiso _) Hom.qiso_id
    ((iso_qiso _).comp (qpull _))).mpr k

lemma kunneth_cell_coneRight (flat : ∀ i, Module.Flat R ((A.coh P).H i))
    (h : (p.cell A B).Kunneth R) (h' : (p.cell A B').Kunneth R) (g : B ⟶ B') :
    (p.cell A (Cell.cone g)).Kunneth R := by
  have k := fiber.kunneth_pairingRight (p.cell_naturalityRight A g) flat h' h
  exact ((p.cell_coneRight A g).kunneth_iff bilin.cell k.bilinear
    Hom.linear_id (cohConeIso_linear Q R g) Hom.qiso_id (iso_qiso _)
    ((iso_qiso _).comp (qpull _))).mpr k

lemma kunneth_cell_left (flat : ∀ i, Module.Flat R ((B.coh Q).H i))
    (h : ∀ a, (p.cell (Cell.single (A.X a)) B).Kunneth R) :
    (p.cell A B).Kunneth R := by
  refine A.attachInduction (fun _ X => (p.cell (Cell.single X) B).Kunneth R) ?_ ?_ ?_ h
  · have : IsEmpty (empty C).ι := by rw [empty_ι]; infer_instance
    exact kunneth_cell_emptyLeft bilin
  · intro _ _ ih _ _ hX _ f
    exact kunneth_cell_coneLeft bilin flat ((kunneth_cell_shiftLeft_iff bilin _).mpr hX) ih f
  · exact fun e => (kunneth_cell_iso bilin e (Iso.refl B)).mp

lemma kunneth_cell_right (flat : ∀ i, Module.Flat R ((A.coh P).H i))
    (h : ∀ b, (p.cell A (Cell.single (B.X b))).Kunneth R) :
    (p.cell A B).Kunneth R := by
  refine B.attachInduction (fun _ Y => (p.cell A (Cell.single Y)).Kunneth R) ?_ ?_ ?_ h
  · have : IsEmpty (empty D).ι := by rw [empty_ι]; infer_instance
    exact kunneth_cell_emptyRight bilin
  · intro _ _ ih _ _ hY _ g
    exact kunneth_cell_coneRight bilin flat ((kunneth_cell_shiftRight_iff bilin _).mpr hY) ih g
  · exact fun e => (kunneth_cell_iso bilin (Iso.refl A) e).mp

omit bilin in
private lemma flat_single (X : C) (i : ℤ) (h : Module.Flat R ((P.obj (op X)).H i)) :
    Module.Flat R (((Cell.single X).coh P).H i) :=
  Module.Flat.of_linearEquiv (LinearEquiv.ofBijective
    (Hom.HLinear _ (cohSingleIso_linear P R X) i) (iso_qiso (cohSingleIso P X) i))

lemma kunneth_cell_of_flat_left
    (l : ∀ i, Module.Flat R ((A.coh P).H i))
    (r : ∀ b i, Module.Flat R ((Q.obj (op (B.X b))).H i))
    (h : ∀ a b, (p.app (A.X a) (B.X b)).Kunneth R) :
    (p.cell A B).Kunneth R :=
  kunneth_cell_right bilin l fun b => kunneth_cell_left bilin
    (fun i => flat_single _ i (r b i)) fun a =>
      (kunneth_cell_single_iff bilin _ _).mpr (h a b)

lemma kunneth_cell_of_flat_right
    (l : ∀ a i, Module.Flat R ((P.obj (op (A.X a))).H i))
    (r : ∀ i, Module.Flat R ((B.coh Q).H i))
    (h : ∀ a b, (p.app (A.X a) (B.X b)).Kunneth R) :
    (p.cell A B).Kunneth R :=
  kunneth_cell_left bilin r fun a => kunneth_cell_right bilin
    (fun i => flat_single _ i (l a i)) fun b =>
      (kunneth_cell_single_iff bilin _ _).mpr (h a b)

end

variable {k : Type*} [Field k] [ScalarF k P] [ScalarF k Q] [ScalarF k U]

/-- Künneth on the vertices implies Künneth on cells. -/
lemma kunneth_cell (bilin : p.Bilinear k)
    (h : ∀ a b, (p.app (A.X a) (B.X b)).Kunneth k) :
    (p.cell A B).Kunneth k :=
  kunneth_cell_of_flat_left bilin (by intros; infer_instance) (by intros; infer_instance) h

lemma kunneth_all_cells (h : ∀ X Y, (p.app X Y).Kunneth k) (A : Cell C) (B : Cell D) :
    (p.cell A B).Kunneth k :=
  kunneth_cell (fun X Y => (h X Y).bilinear) (fun _ _ => h _ _)

end OAI.NumberTheory.Transcendence.Cx.Cross
