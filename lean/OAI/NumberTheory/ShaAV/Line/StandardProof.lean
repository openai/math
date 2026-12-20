module
public import OAI.NumberTheory.ShaAV.Line.Standard
public import OAI.NumberTheory.ShaAV.Line.CubeLaw
import OAI.NumberTheory.ShaAV.Line.Rigid
import OAI.NumberTheory.ShaAV.AV.Poly
import OAI.NumberTheory.ShaAV.Line.FullProd
import OAI.NumberTheory.ShaAV.PV.ProdIrred
import OAI.NumberTheory.ShaAV.PV.Idx

/-!
# Construction of a standard system of laws

Assume O(1) symmetric and full. We already have compatible normalized
trivializations on A and A × A for multiplication and addition. They now
give homogeneous presentations. Since a field automorphism preserving A
transforms the presentations to presentations of the same kind, it must
preserve the trivializations by uniqueness. The equivariant lifting in
`ShaAV.AV.Poly` gives the required descent also at the level of coefficients.
-/

noncomputable section

namespace SAV.PV
open OAI.NumberTheory.ShaFiniteness

variable {X Y : PV} {f : X → Y} {d : ℕ} {s : X → ℂ} {g : AutC}

private theorem Presents.act_of_normalized (hs : X.Presents Y f d s)
    (hne : ∀ x, s x ≠ 0) (hX : X.Irred) (hf : X.Reg Y f)
    (hx : X.Stable g) (hy : Y.Stable g) (he : ∀ x, f (X.act g x) = Y.act g (f x))
    {x₀ : X} (hx₀ : X.act g x₀ = x₀) (hs₀ : s x₀ = 1) :
    ∀ x, s (X.act g x) = g (s x) := by
  have h : X.Presents Y f d (X.gal g s) := by
    intro i
    have heq : X.gal g (Y.var i ∘ f) = Y.var i ∘ f :=
      hx.gal_eq_iff.mpr (fun x => by
        rw [Function.comp_apply, he]
        exact hy.coord_act _ _)
    rw [← heq, ← map_mul]
    exact hx.gal_mem (hs i)
  refine hx.gal_eq_iff.mp (Line.eq_of_eval (h.mem_Γ hf)
    ⟨hs.mem_Γ hf, hne⟩ hX (x := X.act g x₀) ?_)
  rw [hx.gal_act, hx₀, hs₀, map_one]

end SAV.PV

namespace SAV.AV
open PV OAI.NumberTheory.ShaFiniteness
variable {X : AV} (w : RigidLaws X) {g : AutC}

private def pairMap (X : AV) (p : X.prod X) : X.prod X :=
  (p.1 + p.2, p.1 - p.2)

private theorem pairReg : (X.prod X).Reg (X.prod X) X.pairMap :=
  X.reg_add.pair X.reg_sub

private theorem n_present (h : X.Full) (m : ℤ) :
    X.Presents X (m • ·) (m.natAbs ^ 2) (w.n m) :=
  (h.presents_iff (X.reg_zsmul m)).mpr (w.nu m).mem

private theorem p_present (h : (X.prod X).Full) :
    (X.prod X).Presents (X.prod X) X.pairMap 2 w.p :=
  (h.presents_iff pairReg).mpr (w.pu.cast X.paraLine_eq).mem

private theorem n_act (h : X.Full) (hg : X.Stable g) (m : ℤ) (x : X) :
    w.n m (X.act g x) = g (w.n m x) :=
  (n_present w h m).act_of_normalized (w.nu m).ne X.irred (X.reg_zsmul m)
    hg.toStable hg.toStable (fun _ => (hg.act_zsmul ..).symm)
    hg.act_zero (w.n0 m) x

private theorem pair_act (hg : X.Stable g) (z : X.prod X) :
    X.pairMap ((X.prod X).act g z) = (X.prod X).act g (X.pairMap z) := by
  simp only [hg.act_prod hg.toStable, pairMap, hg.act_add, hg.act_sub]

private theorem p_act (h : (X.prod X).Full) (hi : (X.prod X).Irred)
    (hg : X.Stable g) (z : X.prod X) :
    w.p ((X.prod X).act g z) = g (w.p z) := by
  have hp := hg.toStable.prod hg.toStable
  refine (p_present w h).act_of_normalized w.pu.ne hi pairReg hp hp
    (pair_act hg) ?_ w.p0 z
  simp only [hg.act_prod hg.toStable, hg.act_zero]

private def data (w : RigidLaws X) : LawData X where
  normer := w.n
  para x y := w.p (x, y)
  mulPoly m i :=
    X.poly (m.natAbs ^ 2) (w.n m * (X.var i ∘ (m • ·)))
  addPoly i j :=
    (X.prod X).poly 2 (w.p * ((X.prod X).var (X.pidx X (i, j)) ∘ X.pairMap))

private theorem valid (h : X.Full) (hp : (X.prod X).Full)
    (hi : (X.prod X).Irred) : (data w).Valid X where
  normer_ne_zero m := (w.nu m).ne
  normer_zero := w.n0
  para_ne_zero _ _ := w.pu.ne _
  para_zero_right := w.para_zero_right
  para_zero_left := w.para_zero_left
  para_self := w.para_self
  normer_mul := w.normer_mul
  para_zsmul := w.para_zsmul hi
  mulPoly_homogeneous _ _ := X.poly_homogeneous _ _
  mulPoly_eval m x i := eval_poly (n_present w h m i) x
  addPoly_homogeneous _ _ := (X.prod X).poly_homogeneous _ _
  addPoly_eval x y i j := by
    rw [mul_assoc]
    exact eval_poly (p_present w hp (X.pidx X (i, j))) (x, y)
  normer_act _ := n_act w h
  para_act g hg x y := by
    have := p_act w hp hi hg (x, y)
    rw [hg.act_prod hg.toStable] at this
    exact this
  mulPoly_map g hg m i := hg.toStable.poly_fixed (n_present w h m i) (by
    intro x
    simp only [Pi.mul_apply, Function.comp_apply, var]
    rw [n_act w h hg, ← hg.act_zsmul, hg.coord_act, map_mul])
  addPoly_map g hg i j := by
    have hgp := hg.toStable.prod hg.toStable
    refine hgp.poly_fixed (p_present w hp (X.pidx X (i, j))) ?_
    intro z
    rw [Pi.mul_apply, Pi.mul_apply, Function.comp_apply, p_act w hp hi hg,
      pair_act hg, var, hgp.coord_act, map_mul g (w.p z)]
    rfl

/-- A full symmetric embedding admits a standard system of laws. -/
public theorem standard [CubeLaw] (X : AV) (h : X.Full)
    (hneg : X.cls (X.pull X Neg.neg X.hyper) = X.cls X.hyper) :
    X.Standard := by
  obtain ⟨w⟩ := X.exists_rigidLaws hneg
  exact ⟨h, data w, valid w h (h.prod h) (X.irred_prod X X.irred X.irred)⟩

end SAV.AV
