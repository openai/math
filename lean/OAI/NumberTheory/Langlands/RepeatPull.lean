module

public import OAI.NumberTheory.Langlands.RepeatGate
public import OAI.NumberTheory.Langlands.LMSPull
public import OAI.NumberTheory.Langlands.TFun.Frame.CartSquare
public import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Repetitions and pullback

Compatibility of `Row.reps`, gate actions and repetitions with pullback
along row functors, using `RowFun.Over` frames to explicitly handle
the coherence isomorphisms.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C D : Ac} [Tensor C] [Rows C] [Tensor D] [Rows D]

namespace Row

variable (A : Row C) {I J : Type*} [Finite I] [Nonempty I] [Finite J] [Nonempty J]

def repProj (i : I) : Mor (A.reps I).obj A.obj := (A.repData I).proj i
def repIncl (i : I) : Mor A.obj (A.reps I).obj := (A.repData I).incl i

lemma rep_ext_in {X : C} {f g : Mor X (A.reps I).obj}
    (h : ∀ i, f ≫ₐ A.repProj i = g ≫ₐ A.repProj i) : f = g :=
  (A.repData I).ext_in h

lemma rep_ext_out {Y : C} {f g : Mor (A.reps I).obj Y}
    (h : ∀ i, A.repIncl i ≫ₐ f = A.repIncl i ≫ₐ g) : f = g :=
  (A.repData I).ext_out h

lemma repsMul_proj (i : I) :
    (A.repsMul I).hom ≫ₐ A.repProj i =
    (1 : Row C).repProj i ▷ₐ A.obj ≫ₐ (tLUnit A.obj).hom := by
  simp only [repsMul, repsIso, IsoA.trans_hom, bipro.iso_hom, IsoA.symm_hom, repProj,
    Mor.seq_assoc, BiproData.iso_inv_proj, bipro.map_proj]
  erw [AF.biproIso_hom_proj_seq, ← Mor.seq_assoc]
  erw [← AF.map_seq (tRight A.obj) (((1 : Row C).repData I).iso.hom), BiproData.iso_hom_proj]
  rfl

lemma repsFlat_proj (i : I) (j : J) :
    (A.repsFlat I J).hom ≫ₐ A.repProj (i,j) =
    (A.reps J).repProj i ≫ₐ A.repProj j := by
  simp only [repsFlat, repsIso, IsoA.trans_hom, bipro.iso_hom, IsoA.symm_hom, repProj,
    Mor.seq_assoc, BiproData.iso_inv_proj, bipro.flattenProd_hom_proj, bipro.map_proj_seq,
    BiproData.iso_hom_proj]
  rw [← Mor.seq_assoc, BiproData.iso_hom_proj]

lemma gate_entry [QLinear C] (g : MatIso I J) (i : I) (j : J) :
    A.repIncl i ≫ₐ (A.gate g).hom ≫ₐ A.repProj j = g.mat j i • aid A.obj := by
  simp only [repIncl, gate, repsIso, IsoA.trans_hom, MatIso.iso_hom, IsoA.symm_hom,
    repProj, Mor.seq_assoc, BiproData.iso_inv_proj]
  rw [← Mor.seq_assoc, BiproData.incl_iso_hom]
  exact bipro.entry_scalar ..

end Row

namespace RowFun.Over

variable {F : RowFun C D} {A B : Row C} (a : F.Over A)

def toFrame : F.toTFun.Frame A.obj a.row.obj := ⟨a.iso.toIsoA⟩

@[instance_reducible]
def reps (I : Type*) [Finite I] [Nonempty I] : F.Over (A.reps I) where
  row := a.row.reps I
  iso :=
    ⟨(a.row.repsIso I).trans <|
        (bipro.iso (fun _ => a.iso.toIsoA)).trans <|
        (F.mapBipro (A.repData I)).iso.symm,
      a.iso.same⟩

variable {I J : Type*} [Finite I] [Nonempty I] [Finite J] [Nonempty J]

set_option backward.isDefEq.respectTransparency.types false in
theorem lifts_repProj (i : I) :
    (a.reps I).toFrame.Lifts a.toFrame (A.repProj i) (a.row.repProj i) := by
  change ((a.reps I).iso.hom ≫ₐ (F.mapBipro (A.repData I)).proj i) = _
  simp only [reps, Row.repsIso, IsoA.trans_hom, bipro.iso_hom, IsoA.symm_hom,
    Mor.seq_assoc]
  erw [BiproData.iso_inv_proj, bipro.map_proj, ← Mor.seq_assoc, BiproData.iso_hom_proj]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem lifts_repIncl (i : I) :
    a.toFrame.Lifts (a.reps I).toFrame (A.repIncl i) (a.row.repIncl i) := by
  change (a.iso.hom ≫ₐ (F.mapBipro (A.repData I)).incl i) =
    (a.row.repData I).incl i ≫ₐ (a.reps I).iso.hom
  simp only [reps, Row.repsIso, IsoA.trans_hom, bipro.iso_hom, IsoA.symm_hom]
  erw [← Mor.seq_assoc, BiproData.incl_iso_hom, bipro.incl_map_seq, BiproData.incl_iso_inv]
  rfl


theorem lifts_to_reps (b : F.Over B)
    {f : Mor A.obj (B.reps I).obj} {g : Mor a.row.obj (b.row.reps I).obj}
    (h : ∀ i, a.toFrame.Lifts b.toFrame (f ≫ₐ B.repProj i) (g ≫ₐ b.row.repProj i)) :
    a.toFrame.Lifts (b.reps I).toFrame f g := by
  have hl := a.toFrame.lifts_image (b.reps I).toFrame f
  have he := b.row.rep_ext_in fun i => (h i).unique (hl.seq (b.lifts_repProj i))
  exact he.symm ▸ hl

theorem lifts_from_reps (b : F.Over B)
    {f : Mor (A.reps I).obj B.obj} {g : Mor (a.row.reps I).obj b.row.obj}
    (h : ∀ i, a.toFrame.Lifts b.toFrame (A.repIncl i ≫ₐ f) (a.row.repIncl i ≫ₐ g)) :
    (a.reps I).toFrame.Lifts b.toFrame f g := by
  have hl := (a.reps I).toFrame.lifts_image b.toFrame f
  have he := a.row.rep_ext_out fun i => (h i).unique ((a.lifts_repIncl i).seq hl)
  exact he.symm ▸ hl

theorem square_of_lifts (b : F.Over B) {e : A.Iso B} {g : a.row.Iso b.row}
    (h : a.toFrame.Lifts b.toFrame e.hom g.hom) :
    a.Square b e g := Row.Iso.ext h

theorem square_repsFlat (I J : Type*) [Finite I] [Nonempty I] [Finite J] [Nonempty J] :
    ((a.reps J).reps I).Square (a.reps (I × J))
      (A.repsFlat I J) (a.row.repsFlat I J) := by
  apply square_of_lifts
  apply lifts_to_reps
  rintro ⟨i,j⟩
  rw [Row.repsFlat_proj, Row.repsFlat_proj]
  exact ((a.reps J).lifts_repProj i).seq (a.lifts_repProj j)

theorem square_repsMul (I : Type*) [Finite I] [Nonempty I] :
    ((F.one.reps I).mul a).Square (a.reps I)
      (A.repsMul I) (a.row.repsMul I) := by
  apply square_of_lifts
  apply lifts_to_reps
  intro i
  rw [Row.repsMul_proj, Row.repsMul_proj]
  exact ((F.one.lifts_repProj i).tensor a.toFrame.lifts_aid).seq a.toFrame.lifts_tLUnit

theorem square_gate [QLinear C] [QLinear D] (g : MatIso I J) :
    (a.reps I).Square (a.reps J) (A.gate g) (a.row.gate g) := by
  apply square_of_lifts
  apply lifts_to_reps
  intro j
  apply lifts_from_reps
  intro i
  rw [Row.gate_entry, Row.gate_entry]
  simp [TFun.Frame.Lifts]

variable {t : Bool} (S : LMS D t)

/-- Realize a point using a chosen frame. -/
def run : (S.pull F) A ≃o S a.row :=
  S.actIso a.iso.symm

lemma act_run (x : (S.pull F) A) :
    S.act a.iso (a.run S x) = x :=
  S.act_act_symm ..

lemma run_zero : a.run S 0 = 0 :=
  S.act_zero _

lemma run_shift (x : (S.pull F) A) (u : ℝ) :
    a.run S (shift x u) = shift (a.run S x) u :=
  S.act_shift ..

lemma dist_run (x y : (S.pull F) A) :
    dist (a.run S x) (a.run S y) = dist x y :=
  S.dist_act ..

lemma run_act (b : F.Over B) {e : A.Iso B} {g : a.row.Iso b.row}
    (h : a.Square b e g) (x : (S.pull F) A) :
    b.run S ((S.pull F).act e x) = S.act g (a.run S x) := by
  apply S.act_injective b.iso
  unfold Square at h
  rw [act_run, ← S.act_trans, ← h, S.act_trans, act_run]
  rfl

lemma run_mul (b : F.Over B) (x : (S.pull F) A) (y : (S.pull F) B) :
    (a.mul b).run S ((S.pull F).mul x y) = S.mul (a.run S x) (b.run S y) := by
  apply S.act_injective (a.mul b).iso
  rw [act_run]
  change _ = S.act ((a.iso.mul b.iso).trans (F.mulIso _ _)) _
  rw [S.act_trans, S.act_mul, act_run, act_run]
  rfl

lemma run_sum (b : F.Over B) (h : A.Same B) (x : (S.pull F) A) (y : (S.pull F) B) :
    (a.sum b h).run S ((S.pull F).sum h x y) =
      S.sum (a.same b h) (a.run S x) (b.run S y) := by
  apply S.act_injective (a.sum b h).iso
  rw [act_run]
  change _ = S.act ((a.iso.sum b.iso _).trans (F.sumIso h)) _
  rw [S.act_trans, S.act_sum, act_run, act_run]
  rfl

lemma run_rep (I : Type*) [Finite I] [Nonempty I] (x : (S.pull F) A) :
    (a.reps I).run S ((S.pull F).rep I x) = S.rep I (a.run S x) := by
  unfold LMS.rep
  rw [run_act _ _ _ (a.square_repsMul I), run_mul, run_zero]

lemma run_tile (I : Type*) [Finite I] [Nonempty I] (x : (S.pull F) (A.reps J)) :
    (a.reps (I × J)).run S ((S.pull F).tile I x) =
      S.tile I ((a.reps J).run S x) := by
  unfold LMS.tile
  rw [run_act _ _ _ (a.square_repsFlat I J), run_rep]

lemma run_gate [QLinear C] [QLinear D] (g : MatIso I J) (x : (S.pull F) (A.reps I)) :
    (a.reps J).run S ((S.pull F).gate g x) =
      S.gate (A := a.row) g ((a.reps I).run S x) :=
  run_act _ _ _ (a.square_gate g) _

end RowFun.Over
end OAI.NumberTheory.Langlands
