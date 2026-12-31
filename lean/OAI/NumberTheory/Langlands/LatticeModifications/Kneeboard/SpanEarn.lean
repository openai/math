module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Finale
public import OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.SpanLaw.Span
public import OAI.NumberTheory.Langlands.DG.DMapH
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-!
# Read out the span as a sway
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard

open _root_.CategoryTheory Limits DG DGCat


open Calibration Collapse Device

variable {C D : DGCat.{0}} [Stable C] [Stable D]
  {P : Price C.triCat} {Q : Price D.triCat}
  {L : C ⟶ D}

private lemma lowOffset {X Y : C.Obj} {n : ℤ} {p d : ℝ} (shows : ∃ r, L.Shows P Q r)
    (off : Offset D.triCat (L.obj X) (L.obj Y) n) (le : (n : ℝ) ≤ -d)
    (hy : P.Low p Y) : P.Low (p - d) X := by
  obtain ⟨_, h⟩ := shows
  have H (k : ℤ) : Q.Low (p + k) (D.triCat.shift (L.obj Y) k) := by
    refine TriCat.shift_ind (p := fun k => Q.Low (p + k) (D.triCat.shift (L.obj Y) k))
      ?_ (fun k => ?_) k
    · rw [TriCat.shift_zero, Int.cast_zero, add_zero]
      exact h.low_iff.mpr hy
    · rw [Int.cast_add, Int.cast_one, ← add_assoc, Q.low_susp (D.triCat.susp_shift (L.obj Y) k)]
  exact h.low_iff.mp (Q.low_mono (Q.low_iso (H n) off.some.symm) (by linarith))

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

set_option backward.isDefEq.lazyProjDelta false in -- speed composite biproduct defeq
private lemma triPt {J X Y M N : Enh C C}
    {u : J ⟶ M ⊞ N} {v : M ⊞ N ⟶ X ⊞ Y}
    (t : (C ⇉ C).Tri u v) (e : X ≅ C.eta) (Z : C.Obj) :
    ∃ g : M.ob Z ⊞ N.ob Z ⟶ Z ⊞ Y.ob Z,
      C.Tri (biprod.lift (atV (u ≫ biprod.fst) Z) (atV (u ≫ biprod.snd) Z)) g := by
  let F := (vertE Z).h
  let i := F.mapBiprod M N
  let k : F.obj (X ⊞ Y) ≅ Z ⊞ Y.ob Z :=
    F.mapBiprod X Y ≪≫ biprod.mapIso (F.mapIso e) (.refl _)
  refine ⟨i.inv ≫ F.map v ≫ k.hom, C.triCat.of_iso' (.refl _) i k ((vertE Z).exact t) ?_ ?_⟩
  · rw [Iso.refl_hom, Category.id_comp]
    change F.map u ≫ (F.mapBiprod M N).hom =
      biprod.lift (F.map (u ≫ biprod.fst)) (F.map (u ≫ biprod.snd))
    rw [Functor.mapBiprod_hom]
    ext <;> simp
  · rw [Iso.hom_inv_id_assoc]

variable {A : Ac.{0}} [Tensor A] {S : ActionA C.triCat.ac A}
  {B : Device (C ⇉ C)}

def Readout.ending (r : Readout S B) (x : B.Cell) : Calibration.End S :=
  ⟨x.X.h, x.X.exact, r.slide x⟩

def Readout.edge (r : Readout S B)
    {x y : B.Cell} {f : x.X ⟶ y.X} (hf : Device.Joint x y f) :
    Calibration.Edge (r.ending x) (r.ending y) :=
  ⟨natH f, r.square hf⟩

variable {E : Type} [AddCommMonoid E] {m : E → Mark D} {e f : E} {a b : Mark C}

set_option backward.isDefEq.lazyProjDelta false in -- speed composite biproduct defeq
/-- Sway construction. Extracts pointwise guarantees `I K` on the span,
provided they're ensured by the chosen tariffs. -/
theorem Gantry.sway (h : Gantry P Q L m e f a b) (ses : Session S a b)
    (I K : C.Obj → C.Obj → Prop)
    {U V : Tariff (C ⇉ C)} (rule : LapRule L a b U V)
    (i : ∀ F, U.pays 8 F → ∀ Z, I Z (F.ob Z))
    (m' : ∀ F, V.pays 8 F → ∀ Z, K Z (F.ob Z))
    (d : ℝ) :
    ∃ W : Sway S,
      (∀ Z, I Z (W.J.func.obj Z) ∧ K Z (W.J.func.obj Z)) ∧
      (∀ Z, I Z (W.L.func.obj Z)) ∧
      (∀ Z, K Z (W.R.func.obj Z)) ∧
      (∃ n, ∀ Z, Offset D.triCat (L.obj (W.tail Z)) (L.obj Z) n) ∧
      (∀ p X, P.Low p X → P.Low (p - d) (W.tail X)) := by
  obtain ⟨B, act, ⟨r⟩, start, step⟩ := ses
  obtain ⟨k, hk⟩ := exists_nat_gt d
  obtain ⟨x, y, ix, off, bl⟩ := h.finale rule start step k
  obtain ⟨j, l, z, u, _, hu, t, pl, pz, pj, pj'⟩ := bl.span
  refine ⟨{
    J := r.ending j
    L := r.ending l
    R := r.ending z
    left := r.edge (hu.comp (joint_fst l z))
    right := r.edge (hu.comp (joint_snd l z))
    tail := y.X.ob
    susp := fun _ _ s => s.map y.X.exact
    triangle := triPt t ix.some
  }, fun Z => ⟨i _ pj Z, m' _ pj' Z⟩,
    i _ (U.raised pl (by decide)), m' _ (V.raised pz (by decide)), ⟨_,off⟩, ?_⟩
  intro p X hX
  exact lowOffset h.shows (off X) (by push_cast; linarith) hX

theorem Gantry.sways (h : Gantry P Q L m e f a b) (ses : Session S a b) :
    Sways S P (recess L m e) (recess L m f) 8 := by
  intro d
  have rule : LapRule L a b (recessTariff L h.law e) (recessTariff L h.law f) :=
    fun _ lap => lap.blazon h
  obtain ⟨W, j, l, r, ⟨_, off⟩, t⟩ := h.sway ses
    (fun _ => recess L m e 8) (fun _ => recess L m f 8)
    rule (fun _ p => p) (fun _ p => p) d
  exact ⟨W, {
    joint := j
    left := l
    right := r
    tail_left := fun {X} => (kill_isoShift (m ((1 : ℕ) • e)) (off X)).mpr
    tail_right := fun {X} => (kill_isoShift (m ((1 : ℕ) • f)) (off X)).mpr
  }, t⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard
