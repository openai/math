module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Pane
import OAI.NumberTheory.Langlands.BUP.Send

/-! # The same packed light, two pencils -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter


-- Nested projection composites.
set_option backward.isDefEq.lazyProjDelta false

variable {ι κ σ : Type} {U : Studio ι} {L : Lab ι} {m : Seal.Mode} {Y : Mint U.heart}
variable {d : σ → ℕ} {M : Metal}

abbrev spot (M : Metal) (i : Line ℚ d) :=
  vert M.C ((Probe.spec ℚ d).corner i)

lemma vert_pre {K : DG.Shape} {T : DGCat.{0}} (X : Diag K T) (i : K.Obj) :
    ((vert M.C i).comp (X.pre M.C)) = vert M.C (X.ob i) :=
  X.barMap.vert_pull M.C i

variable [Fintype σ] [RoofLaw] {s : Stencil σ ι}

lemma lampSpot (P : U.test.Pencil d s) (i) :
    U.lamp L m Y P ≫ (spot _ i).arr =
      U.look Y L m ≫ (vert Y.metal.C (U.test.gen.obj (P.f.obj i))).arr := by
  rw [Studio.lamp, Category.assoc]
  have eq := congrArg (fun f => f.obj i) P.lines_arm
  change P.arm.ob ((Probe.spec ℚ d).corner i) = U.test.gen.obj (P.f.obj i) at eq
  congr 1
  exact ((spot _ i).arr_comp (P.arm.pre Y.metal.C)).symm.trans
    (congrArg Strict.arr ((vert_pre _ _).trans (congrArg _ eq)))

omit [Fintype σ] [RoofLaw] in
lemma trace_iso {C : DGCat.{0}} {τ : Type} {e : τ → ℕ}
    (j : Light C M d) (k : Light C M e) (i u)
    (h : j ≫ (spot _ i).arr = k ≫ (spot _ u).arr) :
    Nonempty (Light.trace j i ≅ Light.trace k u) := by
  have link {T : DGCat.{0}} (j : C ⟶ T) (p : Strict T M.C) :
      Nonempty ((j ≫ p.arr).h ≅ j.h ⋙ p.h) :=
    ⟨j.hComp p.arr ≪≫ Functor.isoWhiskerLeft _ (DMap.hMk _ ≪≫ eqToIso (Strict.enh_h _))⟩
  exact ⟨(link _ (spot _ i)).some.symm ≪≫
    eqToIso (congrArg DMap.h h) ≪≫ (link _ (spot _ u)).some⟩


variable {τ : Type} [Fintype τ] {e : τ → ℕ} {t : Stencil τ ι}

lemma bifocal {I : Type} {A : UFrame I} (K : BUP A (fun _ => ((U.stage L).sec m).C))
    {P : U.test.Pencil d s} {Q : U.test.Pencil e t} {i u} {j k}
    (v : K.Valid)
    (a : Light.Spin K (fun _ => U.lamp L m Y P) j)
    (b : Light.Spin K (fun _ => U.lamp L m Y Q) k)
    (h : P.f.obj i = Q.f.obj u) :
    Nonempty (Light.trace j i ≅ Light.trace k u) := by
  apply trace_iso
  exact (v.send_eq (BUP.ViaD.atV a _)).symm.trans
    ((congrArg (K.send _ id) (funext fun _ =>
      (lampSpot ..).trans ((congrArg
        (fun x => U.look Y L m ≫ (vert Y.metal.C (U.test.gen.obj x)).arr) h).trans (lampSpot ..).symm))).trans
      (v.send_eq (BUP.ViaD.atV b _)))

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
