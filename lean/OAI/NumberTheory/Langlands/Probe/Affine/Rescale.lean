module

public import OAI.NumberTheory.Langlands.Probe.Shape
public import OAI.NumberTheory.Langlands.Probe.Affine

/-!
# Affine restrictions of probes
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open DG _root_.CategoryTheory CategoryTheory.Functor

namespace Affine

variable {ι G H K : Type}
  [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
  [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
  [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

variable (F : Affine ι G H) (d : ι → ℕ)

lemma map_ks (x : ι → G) (i : ι) {h : G} (hh : 0 ≤ h) :
    (cpx.map (F.line d)).obj (ks d x i hh) =
      ks d (F.level x) i (F.nonneg i hh) := by
  rw [ks, Cube.map_tot, line_cube, ks]

lemma admits : (spec G d).Admits (spec H d) (F.line d) := by
  apply KillSpec.admits_of_rel
  rintro _ ⟨x,i,h,hh,rfl⟩
  exact ⟨_,_,_,_, F.map_ks d x i hh⟩

/-- Map of probe shapes. -/
abbrev map : (shape G d).Hom (shape H d) := (F.admits d).map

/-- Probe restriction. -/
abbrev res (T : DGCat) : Strict (cat H d T) (cat G d T) :=
  (F.map d).pull T

lemma map_corner (x) : (F.map d).obj (corner d x) = corner d (F.level x) :=
  (F.admits d).map_corner (bundle d x)

lemma lines_res {T : DGCat} (f : Diag (shape H d) T) :
    lines ((F.res d T).obj f) = F.line d ⋙ lines f :=
  (F.admits d).run_pull f

lemma panel_res (T : DGCat) :
    panel G d T ⋙ (whiskeringLeft ..).obj (F.res d T).h = F.line d ⋙ panel H d T :=
  (F.admits d).screen_pull T

lemma eval_res (T : DGCat) (x) :
    (F.res d T).h ⋙ eval G d T x = eval H d T (F.level x) := by
  rw [res, eval, eval, ← Strict.comp_h, Shape.Hom.vert_pull, map_corner]

lemma map_trans (F' : Affine ι H K) :
    (F.trans F').map d = (F'.map d).comp (F.map d) := by
  exact (((F.trans F').admits d).congr_map ((F.admits d).trans (F'.admits d))
    (F.line_trans d F')).trans ((F.admits d).map_trans (F'.admits d))

lemma map_translate_zero :
    (translate (0 : ι → G)).map d = .id _ :=
  (((translate _).admits d).congr_map (spec G d).admits_id (line_translate_zero d)).trans
    (spec G d).admits_id.map_id

lemma res_trans (F' : Affine ι H K) (T : DGCat) :
    (F.trans F').res d T = (F.res d T).comp (F'.res d T) := by
  rw [res, map_trans, Shape.Hom.comp_pull]

lemma res_translate_zero (T : DGCat) :
    (translate (0 : ι → G)).res d T = .id _ := by
  rw [res, map_translate_zero, Shape.Hom.id_pull]

/-- Standard inclusion of integer levels into rational levels. -/
def ints (ι : Type) : Affine ι ℤ ℚ where
  scale _ := { toFun := (↑), map_zero' := Int.cast_zero, map_add' := Int.cast_add }
  shift := 0
  nonneg := by
    intro i x h
    change 0 ≤ (x : ℚ)
    exact_mod_cast h

lemma ints_level (x : ι → ℤ) : (ints ι).level x = fun i => (x i : ℚ) := by
  ext
  exact add_zero _

end Affine
end OAI.NumberTheory.Langlands.Probe
