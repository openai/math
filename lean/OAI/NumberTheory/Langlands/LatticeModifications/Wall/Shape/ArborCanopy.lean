module

public import OAI.NumberTheory.Langlands.AG.GD.Rafters
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Truncate
public import OAI.NumberTheory.Langlands.LatticeModifications.Residual
public import OAI.NumberTheory.Langlands.AG.WeakCone
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Bridge
import OAI.NumberTheory.Langlands.AG.QC.DenseTest
import OAI.NumberTheory.Langlands.AG.QC.Line.Frame
import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Lifts of a test to infinite precision

For a groupoid over a residual wall at finite (or infinite)
precision construct the groupoid of lifts to infinite precision
and derive the main section descent lemma: an invariant section
descends as soon as its vanishing descends set-theoretically.
-/

@[expose] public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG Space QC

variable {R : Roster} {S : Shape R} {l : ℕ∞}
variable {X : Space R.k} {G : GD X} {A : R.Alg}
variable {f : X ⟶ S.atlas l} (F : G.Map (S.gd l) f)

/-- Canopy: strict base change of a test along the truncation. -/
abbrev canopy (f : X ⟶ S.atlas l) := pb f (S.forget le_top)

abbrev canopyGd := GD.strictPB F (S.forgetMap le_top)

namespace canopy

abbrev down (f : X ⟶ S.atlas l) : canopy f ⟶ X := pb.fst ..

abbrev high (f : X ⟶ S.atlas l) : canopy f ⟶ S.atlas ⊤ := pb.snd ..

abbrev downMap := GD.strictFst F (S.forgetMap le_top)

abbrev highMap := GD.strictSnd F (S.forgetMap le_top)

/-- A choice of lift of objects (not of arrows). -/
def up (f : X ⟶ S.atlas l) (hl : 0 < l) : X ⟶ canopy f where
  app x := ⟨(x, (S.pad hl ⊤).app (f.app x)), (forget_pad ..).symm⟩
  naturality φ x := Subtype.ext (Prod.ext rfl ((f ≫ S.pad hl ⊤).naturality φ x))

lemma downArrow_surj (hl : 0 < l) (a : G.arr A) :
    ∃ b : (canopyGd F).arr A, (downMap F).arr.app b = a := by
  let c := F.arr.app a
  obtain ⟨d, hd, eq⟩ := liftActor hl le_top c.fits
  refine ⟨⟨(a, ⟨(S.pad hl ⊤).app c.src, d, hd⟩), ?_⟩, rfl⟩
  exact Reframe.Arrow.ext (forget_pad ..).symm eq.symm

/-- Invariance descends along the canopy map. -/
lemma invariant_of_pull (hl : 0 < l) (L : ELine G) (s : L.sheaf.val.Sec)
    (h : (L.pull (downMap F)).sheaf.InvariantSec (s.pull _)) : L.sheaf.InvariantSec s := by
  rintro A _ _ a ⟨rfl, rfl⟩
  obtain ⟨b, rfl⟩ := downArrow_surj F hl a
  exact h (show (canopyGd F).Edge b _ _ from ⟨rfl,rfl⟩)

private lemma sec_ext {L : Line X} {s t : L.sheaf.Sec} (hr : Reduced X)
    (h : ∀ (K : Type) [Field K] [Algebra R.k K] [IsAlgClosed K] (x : X (CommAlgCat.of R.k K)),
      s.eval x = t.eval x) : s = t := by
  rw [← s.ofHom_hom, ← t.ofHom_hom]
  congr 1
  apply QC.hom_ext_dense hr L.isLine.isBundle
  refine dense_univ.mono fun z _ ↦ ?_
  induction z using Pt.inductionField with
  | point K x =>
    let φ : CommAlgCat.of R.k K ⟶ CommAlgCat.of R.k (AlgebraicClosure K) :=
      CommAlgCat.ofHom (IsScalarTower.toAlgHom R.k K _)
    refine ⟨_, X.map φ x, ⊥, ?_, fun m ↦ ?_⟩
    · rw [point_map]
      exact congrArg _ (Subsingleton.elim ..)
    rw [Sec.hom_app, Sec.hom_app, h]

variable {L : Line X} (s : (L.pull (down f)).sheaf.Sec)

private def ev (x : X A) (y : S.atlas ⊤ A)
    (h : f.app x = (S.forget le_top).app y) : L.sheaf.obj x := s.eval ⟨(x,y), h⟩

variable {K : Type} [Field K] [Algebra R.k K] [IsAlgClosed K]
local notation "K₀" => CommAlgCat.of R.k K

private lemma ev_eq (hl : 0 < l) {U : Set X.Pt}
    (hs : s.nonvanishing = ptMap (down f) ⁻¹' U) (x : X K₀) (v w : S.atlas ⊤ K₀)
    (hv : f.app x = (S.forget le_top).app v) (hw : f.app x = (S.forget le_top).app w) :
    ev s x v hv = ev s x w hw := by
  obtain ⟨B⟩ := R.bridge K
  obtain ⟨z, hz, hzv, hzw⟩ := pathForForget hl le_top B.ι _ _ (B.ι_ev 0) (B.ι_ev 1)
    B.t B.ev_zero B.ev_one v w (hv.symm.trans hw)
  have eq : f.app (X.map B.ι x) = (S.forget le_top).app z := by rw [f.naturality, hv, hz]
  have ex (a) : X.map (B.ev a) (X.map B.ι x) = x := by
    rw [← X.map_comp, B.ι_ev, X.map_id]
  let z' (a) := (S.atlas ⊤).map (B.ev a) z
  have eq' (a) : f.app x = (S.forget le_top).app (z' a) := by
    unfold z'
    rw [← ex a, f.naturality, eq, Space.Hom.naturality]
  obtain ⟨e⟩ := Line.Frame.nonempty L x
  let g := (e.map B.ι rfl).coeff (ev s _ z eq)
  have eg (a) : B.ev a g = e.coeff (ev s x (z' a) (eq' a)) := by
    have frame : (e.map B.ι rfl).map (B.ev a) (ex a) = e := by
      rw [Line.Frame.map_map]
      simp only [B.ι_ev, Line.Frame.map_id]
    unfold g
    rw [← Line.Frame.coeff_map _ _ (ex a), frame]
    exact congrArg e.coeff (s.naturality (B.ev a)
      (show (canopy f).map _ ⟨(_,z),eq⟩ = ⟨(x,z' a),eq' a⟩ from
        Subtype.ext (Prod.ext (ex a) rfl)))
  have en (a) : B.ev a g = 0 ↔ point x ⊥ ∉ U := by
    have ha := s.nonvanishing_field ⟨(x,z' a), eq' a⟩
    erw [hs, Set.mem_preimage, ptMap_point] at ha
    rw [eg, ← e.coeff_zero, e.coeff_injective.eq_iff]
    exact not_not.symm.trans (not_congr ha).symm
  apply e.coeff_injective
  have h := B.const g (fun a ↦ (en a).trans (en 0).symm)
  rw [eg, eg] at h
  simpa only [z', hzv, hzw] using h

lemma descend (hl : 0 < l) (hr : Reduced (canopy f)) (M : ELine G)
    (s : (M.pull (downMap F)).sheaf.val.Sec)
    (hi : (M.pull (downMap F)).sheaf.InvariantSec s)
    {U : Set X.Pt} (hs : s.nonvanishing = ptMap (down f) ⁻¹' U) :
    ∃ t : M.sheaf.val.Sec, M.sheaf.InvariantSec t ∧ t.nonvanishing = U ∧
      t.pull (down f) = s := by
  let t : M.sheaf.val.Sec := s.pull (up f hl)
  have h : t.pull (down f) = s := by
    apply sec_ext (L := M.val.pull (down f)) hr
    rintro K _ _ _ ⟨⟨x,y⟩, hy⟩
    exact ev_eq (L := M.val) s hl hs x _ y ((up f hl).app x).property hy
  refine ⟨t, invariant_of_pull F hl M t (by rw [h]; exact hi), ?_, h⟩
  refine (s.nonvanishing_pull (M.pull (downMap F)).isLine.isBundle _).trans ?_
  rw [hs]
  ext z
  rw [Set.mem_preimage, Set.mem_preimage, ← ptMap_comp]
  exact congrArg (· ∈ U) (ptMap_id z) |>.to_iff

end canopy
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
