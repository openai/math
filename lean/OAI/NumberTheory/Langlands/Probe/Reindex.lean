module

public import OAI.NumberTheory.Langlands.Probe.Affine.Rescale
public import OAI.NumberTheory.Langlands.Probe.Relabel
public import OAI.NumberTheory.Langlands.Probe.Zoom

/-!
# Probe relabelings and zoom reindexing
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory DG CategoryTheory.Functor

variable {ι κ ο G : Type}
  [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
  {d : ι → ℕ} {d' : κ → ℕ} {d'' : ο → ℕ}

namespace Relabel

variable (r : Relabel d d')

lemma map_ks (x : ι → G) (k) {h : G} (hh : 0 ≤ h) :
    (cpx.map r.line).obj (ks d x (r.e k) hh) =
      ks d' (r.level x) k hh := by
  rw [ks, Cube.map_tot]
  obtain ⟨e,dim⟩ := r
  obtain rfl : d ∘ e = d' := funext dim
  exact congrArg Cube.tot (line_cube_eq e x k hh)

lemma admits : (spec G d).Admits (spec G d') r.line := by
  apply KillSpec.admits_of_rel
  rintro _ ⟨x,i,h,hh,rfl⟩
  obtain ⟨k,rfl⟩ := r.e.surjective i
  exact ⟨_,_,_,_,r.map_ks x k hh⟩

/-- Relabeling of shapes. -/
abbrev map : (shape G d).Hom (shape G d') := r.admits.map

lemma map_corner (x : ι → G) :
    r.map.obj (corner d x) = corner d' (r.level x) :=
  r.admits.map_corner (bundle d x)

/-- Probes restrict contravariantly. -/
abbrev res (T : DGCat) : Strict (cat G d' T) (cat G d T) := r.map.pull T

lemma lines_res {T : DGCat} (f : Diag (shape G d') T) :
    lines ((r.res T).obj f) = r.line ⋙ lines f :=
  r.admits.run_pull f

lemma panel_res (T : DGCat) :
    panel G d T ⋙ (whiskeringLeft ..).obj (r.res T).h =
      r.line ⋙ panel G d' T :=
  r.admits.screen_pull T

lemma eval_res (T : DGCat) (x : ι → G) :
    (r.res T).h ⋙ eval G d T x = eval G d' T (r.level x) := by
  rw [res, eval, eval, ← Strict.comp_h, Shape.Hom.vert_pull, map_corner]

lemma map_trans (s : Relabel d' d'') :
    (r.trans s).map (G := G) = s.map.comp r.map :=
  ((r.trans s).admits.congr_map (r.admits.trans s.admits) (r.line_trans s)).trans
    (r.admits.map_trans s.admits)

lemma map_refl :
    (refl d).map (G := G) = .id _ :=
  ((refl d).admits.congr_map (spec G d).admits_id line_refl).trans
    (spec G d).admits_id.map_id

lemma res_trans (s : Relabel d' d'') (T : DGCat) :
    (r.trans s).res (G := G) T = (r.res T).comp (s.res T) := by
  rw [res, map_trans, Shape.Hom.comp_pull]

lemma res_refl (T : DGCat) :
    (refl d).res (G := G) T = .id _ := by rw [res, map_refl, Shape.Hom.id_pull]


lemma equivalence (T : DGCat) : (r.res (G := G) T).h.IsEquivalence := by
  refine .mk' (r.symm.res T).h (eqToIso ?_) (eqToIso ?_)
  · rw [← Strict.comp_h, ← res_trans, symm_trans, res_refl, Strict.id_h]
  · rw [← Strict.comp_h, ← res_trans, trans_symm, res_refl, Strict.id_h]

end Relabel

namespace Zoom

variable (u v : Zoom ι) (d : ι → ℕ)

/-- Width map. -/
def affine : Affine ι ℚ ℚ where
  scale i := ⟨⟨(u.step i * ·),mul_zero _⟩,mul_add _⟩
  shift := u.origin
  nonneg i _ h := mul_nonneg (u.pos i).le h

lemma affine_level (x) : u.affine.level x = u.level x := rfl

lemma affine_trans : (u.trans v).affine = u.affine.trans v.affine := by
  ext
  · exact mul_assoc _ _ _
  · rfl

lemma affine_refl : (refl ι).affine = Affine.translate 0 := by
  ext
  · exact one_mul _
  · rfl

/-- Mesh width map. -/
abbrev ints := (Affine.ints ι).trans u.affine

lemma ints_level (x) : u.ints.level x = u.index x := by
  rw [ints, Affine.trans_level, Affine.ints_level, affine_level, index]

/-- Rational restriction. -/
abbrev res (T : DGCat) := u.affine.res d T

lemma eval_res (T : DGCat) (x) :
    (u.res d T).h ⋙ eval ℚ d T x = eval ℚ d T (u.level x) :=
  u.affine.eval_res ..

lemma res_trans (T : DGCat) :
    (u.trans v).res d T = (u.res d T).comp (v.res d T) := by
  rw [res, affine_trans, Affine.res_trans]

lemma res_refl (T : DGCat) :
    (refl ι).res d T = .id _ := by rw [res, affine_refl, Affine.res_translate_zero]

lemma equivalence (T : DGCat) : (u.res d T).h.IsEquivalence := by
  refine .mk' (u.symm.res d T).h (eqToIso ?_) (eqToIso ?_)
  · rw [← Strict.comp_h, ← res_trans, symm_trans, res_refl, Strict.id_h]
  · rw [← Strict.comp_h, ← res_trans, trans_symm, res_refl, Strict.id_h]

/-- Mesh restriction. -/
abbrev mesh (T : DGCat) := u.ints.res d T

lemma eval_mesh (T : DGCat) (x) :
    (u.mesh d T).h ⋙ eval ℤ d T x = eval ℚ d T (u.index x) := by
  rw [mesh, Affine.eval_res, ints_level]

lemma mesh_eq (T : DGCat) :
    u.mesh d T = ((Affine.ints ι).res d T).comp (u.res d T) :=
  Affine.res_trans ..

end Zoom
end OAI.NumberTheory.Langlands.Probe
