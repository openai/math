module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Coords

/-!
# Linear maps of vector groups
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp

variable {k : Type} [Field k] {V W : AGp (Sp k)}

namespace VectorCoords

variable {R ι κ : Type} [CommRing R] [Fintype ι]
  (c : V.VectorCoords ι) (d : W.VectorCoords κ) (M : ι → κ → k)

def matrixHom : V ⟶ W where
  pt s := .mk'
    (fun v => (d.pt s).symm (fun j => ∑ i, c.val v i * s.toRingHom (M i j)))
    (by intros; apply (d.pt _).injective; ext; simp [add_mul, Finset.sum_add_distrib])
  naturality φ e x := by
    subst e
    apply (d.pt _).injective
    ext j
    rw [d.naturality]
    simp

lemma val_matrixHom {s : (Sp k).pt R} (v : V.pt s) (j : κ) :
    d.val ((c.matrixHom d M).pt s v) j = ∑ i, c.val v i * s.toRingHom (M i j) :=
  congrFun ((d.pt s).apply_symm_apply _) _

lemma lie_matrixHom [IsLocalRing R] {s : (Sp k).pt R} (v : V.Lie s) (j : κ) :
    d.lie s ((c.matrixHom d M).d s v) j = ∑ i, c.lie s v i * s.toRingHom (M i j) := by
  have h := d.val_dualPt ((c.matrixHom d M).d s v) j
  rw [dualPt_d, val_matrixHom] at h
  calc
    _ = (∑ i, c.val v.dualPt i * (thick s).toRingHom (M i j)).snd :=
      congrArg TrivSqZeroExt.snd h.symm
    _ = _ := by
      rw [TrivSqZeroExt.snd_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [c.val_dualPt]
      let x := s.toRingHom (M i j)
      let y : DualNumber R := TrivSqZeroExt.inr (c.lie s v i)
      have e : (thick s).toRingHom (M i j) = algebraMap R (DualNumber R) x :=
        DFunLike.congr_fun (Sp.toRingHom_map s (algebraMap R (DualNumber R))) (M i j)
      calc
        _ = TrivSqZeroExt.snd (y * algebraMap R (DualNumber R) x) :=
          congrArg (fun t : DualNumber R => TrivSqZeroExt.snd (y * t)) e
        _ = _ := by
          rw [DualNumber.snd_mul, TrivSqZeroExt.algebraMap_eq_inl]
          simp [x, y]

variable (f : V.ratLie →ₗ[k] W.ratLie)

def lieBasis : Module.Basis ι k V.ratLie :=
  (Pi.basisFun k ι).map (c.lie _).symm

def linearHom : V ⟶ W :=
  c.matrixHom d (fun i => d.lie _ (f (c.lieBasis i)))

@[simp] lemma linearHom_d : (c.linearHom d f).d _ = f := by
  classical
  apply c.lieBasis.ext
  intro i
  apply (d.lie _).injective
  funext j
  rw [linearHom, lie_matrixHom]
  simp [lieBasis, Pi.single_apply]

omit [Fintype ι] in
def intPoint : (ι → ℤ) →+ V.ratPt :=
  .mk' (fun x => (c.pt _).symm (fun i => x i)) (by
    intros; apply (c.pt _).injective; ext; simp)

omit [Fintype ι] in
@[simp] lemma val_intPoint (x : ι → ℤ) (i : ι) : c.val (c.intPoint x) i = x i :=
  congrFun ((c.pt _).apply_symm_apply _) _

lemma exists_hom_intPoint (hW : W.IsVector) (r : (ι → ℤ) →+ W.ratPt) :
    ∃ g : V ⟶ W, ∀ y, g.pt _ (c.intPoint y) = r y := by
  classical
  obtain ⟨_,_,⟨b⟩⟩ := hW
  let g := c.matrixHom b (fun i => b.pt _ (r (Pi.basisFun ℤ ι i)))
  have h : ((g.pt _).comp c.intPoint).toIntLinearMap = r.toIntLinearMap := by
    apply (Pi.basisFun ℤ ι).ext
    intro i
    apply b.ext_pt
    intro j
    rw [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply, val_matrixHom]
    simp [Pi.single_apply]
    rfl
  exact ⟨g, DFunLike.congr_fun h⟩

end VectorCoords

lemma IsVector.surjective_hom_d (hV : V.IsVector) (hW : W.IsVector) :
    Function.Surjective (fun g : V ⟶ W => (g.d _ : V.ratLie →ₗ[k] W.ratLie)) :=
  fun f => ⟨_, hV.coords.linearHom_d hW.coords f⟩

end OAI.NumberTheory.Transcendence.AGp
