module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.NOne
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkBetti
import OAI.NumberTheory.Transcendence.MixedTate.Nori.Fiber
import OAI.NumberTheory.Transcendence.MixedTate.AV.Standard
import OAI.NumberTheory.Transcendence.MixedTate.AV.Construct

/-! # Semi-abelian varieties with markers generate 1-motivic systems -/

public section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.Cell.Frames

open MixedTate

variable [NGaugeJumps]
variable {X Y : Cell (SchFT qbar)} {i : ℤ}
  {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

lemma sq_of_surjective_pullB (f : X ⟶ Y)
    (hf : Surjective (pullB (Sp.pt qbarMap) ℚ i f))
    (a : X.Frames qbarMap i n) (b : Y.Frames qbarMap i m) :
    a.nsys.Subquotient b.nsys :=
  .of_epi (isHom_nsys_pull f b a) ((LinearMap.surjective_toMatrixOver_mulVec ..).mpr hf)

lemma sq_of_injective_pullB (f : X ⟶ Y)
    (hf : Injective (pullB (Sp.pt qbarMap) ℚ i f))
    (a : X.Frames qbarMap i n) (b : Y.Frames qbarMap i m) :
    b.nsys.Subquotient a.nsys :=
  .of_mono (isHom_nsys_pull f b a) ((LinearMap.injective_toMatrixOver_mulVec ..).mpr hf)

end OAI.NumberTheory.Transcendence.Cell.Frames

namespace OAI.NumberTheory.Transcendence.MixedTate

open Cell SFT

variable [NGaugeJumps]
variable {n m I : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] [Finite I]

lemma nOne_mark_lift {X Y : SchFT qbar} (f : X ⟶ Y)
    (hf : Surjective (pullB (Sp.pt qbarMap) ℚ 1 (singleMap f)))
    {J : Type} [Finite J] {x : I → (base (Sp qbar) ⟶ X)} {y : J → (base (Sp qbar) ⟶ Y)}
    (j : I → J) (hj : Injective j) (w : ∀ i, x i ≫ f = y (j i))
    (a : (X.markCell x).Frames qbarMap 1 n) {b : (Y.markCell y).Frames qbarMap 1 m}
    (hb : NOne b.nsys.dual) :
    NOne a.nsys.dual :=
  .subquotient hb (a.sq_of_surjective_pullB (markCellMap f j w)
    (surjective_pull_mark _ _ _ _ rfl hj hf) b).dual

lemma nOne_of_mark {X : SchFT qbar} {x : I → (base (Sp qbar) ⟶ X)}
    (a : (single X).Frames qbarMap 1 n) {b : (X.markCell x).Frames qbarMap 1 m}
    (hb : NOne b.nsys.dual) :
    NOne a.nsys.dual :=
  .subquotient hb (a.sq_of_surjective_pullB _
    (surjective_forgetB _ _ (markMap x) one_ne_zero) b).dual

variable [Frames.Existence]

lemma nOne_mark_semi {G : AGp (Sp qbar)} (h : G.Semi)
    (x : I → (base (Sp qbar) ⟶ G.alg))
    (a : (G.alg.markCell x).Frames qbarMap 1 n) :
    NOne a.nsys.dual := by
  obtain ⟨d⟩ := h
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  let u := (Pi.basisFun ℤ (Fin r)).constr ℤ fun i =>
    G.asSectionEquiv.symm (x (e.symm i))
  let M : OneMotive qbar := ⟨G, d, r, u.toAddMonoidHom⟩
  have w (i : I) : x i ≫ 𝟙 G.alg = M.markers (some (e i)) := by
    rw [Category.comp_id, OneMotive.markers_some]
    change x i = G.asSectionEquiv (u (Pi.single (e i) 1))
    rw [← Pi.basisFun_apply, Module.Basis.constr_basis, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  exact nOne_mark_lift (𝟙 G.alg) (by simp [Function.surjective_id]) (some ∘ e)
    (Option.some_injective _ |>.comp e.injective)
    w a (nOne_motive M (M.cell.frames qbarMap 1))

lemma nOne_mark_gm (x : I → (base (Sp qbar) ⟶ Gm qbar))
    (a : ((Gm qbar).markCell x).Frames qbarMap 1 n) :
    NOne a.nsys.dual :=
  nOne_mark_semi (AGp.isTorus_gm qbar).semi x a

lemma nOne_single_semi {G : AGp (Sp qbar)} (h : G.Semi)
    (a : (single G.alg).Frames qbarMap 1 n) :
    NOne a.nsys.dual :=
  nOne_of_mark a (nOne_mark_semi h Empty.elim (Cell.frames ..))

lemma nOne_nTate [NTateTheory] : NOne nTate := by
  obtain ⟨r,h⟩ := NTateTheory.exists_frame
  rw [← h]
  exact nOne_single_semi (AGp.isTorus_gm qbar).semi r

end OAI.NumberTheory.Transcendence.MixedTate
