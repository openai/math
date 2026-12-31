module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Solid
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FrameLens
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Residence
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Toll
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Read
import OAI.NumberTheory.Langlands.LatticeModifications.MintMark

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}
variable {c : S.Center} {F : FieldOver R.toGround} {C : Scene S F}
    {t : Tag R.p F.K} {h : ∀ j, C.tag j = t}

open MulOpposite Clip
variable {L : Setting R} {dir : L.Compass} {U : Set L.Stone}
   {x : C.Framed} {l : L.Stone} {D : ℝ}
   {I : QIdeal (theatre c)} {W : ℝ → Set C.Strings}

private lemma total (fixed : Plaques.Fixed R.JBox U) :
    c.toll C t h U D x.strings l =
      lens (c.tube C t h) (dir.roots U) D x.strings l := by
  rw [lens_roots _ fixed (fun _ _ _ hj _ => c.smul_tube C t h hj)]
  apply le_antisymm
  · rw [Center.toll_le_iff]
    refine ⟨lens_nonneg,fun j hj => c.depth_le_of C t h fun d hd hw => ?_⟩
    by_cases pos : 0 < d
    · exact le_lens pos hd j hj (hw.resolve_left (not_le.mpr pos))
    · exact (not_lt.mp pos).trans lens_nonneg
  · have hle := (c.toll_le_iff C t h U (D := D) (x := x.strings) (l := l)).mp le_rfl
    exact lens_le_iff.mpr ⟨hle.1, fun _ _ hd j hj hx =>
      (c.le_depth C t h hd (.inr hx)).trans (hle.2 j hj)⟩

variable {O : Layer S} {T : Trait S} {M : Model O T} {u : EStamp M.gd}
   {z : unitBall F.K} {a : Reading L O} {y : M.space F.ring}

lemma ticket (fixed : Plaques.Fixed R.JBox U) (res : Residence c C t h I W) (hD : 0 ≤ D)
    {tr : Through T c.peg M.param u (theatre c)}
    (read : ∀ {r : F.ring}, r ≠ 0 → (u.ideal.val y ≤ Ideal.span {r} ↔
      -Real.log ‖r‖ ≤ c.toll C t h U D x.strings l))
    (accept : ∀ {r : F.ring}, r ≠ 0 → 0 < -Real.log ‖r‖ →
      u.ideal.val y ≤ Ideal.span {r} → ∀ j : R.JAll, dir.aim (op j • l) = 1 →
      (j⁻¹ • x).pilot.badge.White →
      (tr.Passes I y r ↔ j⁻¹ • x.strings ∈ W (-Real.log ‖r‖))) :
    tr.Aims I y (lens W (dir.roots U) D x.strings l) := by
  simp only [total (dir := dir) fixed] at read
  have wh {j : R.JAll} {d} (pos : 0 < d)
      (w : j⁻¹ • x.strings ∈ c.tube C t h d) : (j⁻¹ • x).pilot.badge.White :=
    ((c.tube_iff t h d (j⁻¹ • x) pos).mp (by rw [Scene.Framed.strings_smul]; exact w)).1
  refine ⟨lens_nonneg, ?_, ?_⟩
  · intro r nz pos p
    have bare := (read nz).mp p.1
    obtain ⟨_,hq,_,j,hj,w⟩ := lens_lt_witness le_rfl (pos.trans_le bare)
    exact le_lens pos (bare.trans (lens_le hD)) j hj ((accept nz pos p.1 j hj.2 (wh hq w)).mp p)
  · intro r nz pos lt
    obtain ⟨d,hq,hd,j,hj,w⟩ := lens_lt_witness pos.le lt
    have w' := res.sub d (pos.trans hq) w
    have bare := (read nz).mpr (hq.le.trans (le_lens (pos.trans hq) hd j hj w'))
    exact (accept nz pos bare j hj.2 (wh (pos.trans hq) w')).mpr
      (res.anti pos (pos.trans hq) hq.le w)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
