module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Camera
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Calculus.PeerGel
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Calculus.SparseGel
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Calculus.PanelGel

/-! Proof that the comparison isos for probe cameras lift through the chosen
enhancements, providing the `Gels` API of Camera. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Calculus

open DG _root_.CategoryTheory Probe
open Functor

-- Definitional composites
set_option backward.isDefEq.lazyProjDelta false

section
variable {ι σ : Type} {d : σ → ℕ}

theorem tracePost {C : DGCat.{0}} {M N : Metal}
    (j : Light C M d) (F : M.C ⟶ N.C) (t) :
    (strip (Light.post j F) t).Gel ((strip j t).seq (.ofMap F)) (Light.tracePost ..) := by
  have step := trans (post (hComp j (F.diag _)) (eye N.C t))
    (trans (assoc ..) (pre (panelPost F t) (ofMap j)))
  exact extendTarget (z := (strip j t).seq (.ofMap F)) step
    ((ofMap F).enh.comp_assoc (eye M.C t).enh (ofMap j).enh) (fun _ => .refl)

private theorem via {A B : DGCat.{0}} {x y z : Gear A B} {i} (p : x.Gel y i)
    (e : y.enh = z.enh) {j : x.h ≅ z.h} (k : HEq i j) :
    x.Gel z j := by
  refine extendTarget p e ?_
  have t : y.h = z.h := by rw [← y.agrees, ← z.agrees, e]
  revert k j
  rw [t.symm]
  rintro _ ⟨⟩ X; exact .refl

private theorem doubleSlack {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    {F H : A ⥤ D} {G : A ⥤ B ⥤ C} (b) (i : H ≅ F)
    (V : D ⥤ B ⥤ C) (e : F ⋙ V = G) :
    HEq (isoWhiskerRight i (V ⋙ (evaluation ..).obj b))
      (isoWhiskerRight (isoWhiskerRight i V ≪≫ eqToIso e)
        ((evaluation ..).obj b)) := by
  subst G
  rw [eqToIso_refl, Iso.trans_refl]
  rfl

variable [RoofLaw] [Fintype σ] {s : Lab.Stencil σ ι}

theorem light_iso {S : Test ι}
    (P : S.Pencil d s) (M : Metal) (t) :
    (strip (P.light M) t).Gel (ofStrict (S.atPacket M.C (P.f.obj t)))
      (isoWhiskerRight (P.light_iso M) ((evaluation _ _).obj t)) := by
  refine via (post (hArr (P.arm.pre M.C)) (eye M.C t)) ?_ ?_
  · have e : (vert M.C ((spec ℚ d).corner t)).comp (P.arm.pre M.C) =
        S.atPacket M.C (P.f.obj t) :=
      (P.arm.barMap.vert_pull M.C _).trans (congrArg
        (fun f => vert (K := S.T.bar) M.C (f.obj t)) P.lines_arm)
    exact (Strict.comp_enh _ _).symm.trans (congrArg Strict.enh e)
  · unfold Test.Pencil.light_iso
    apply doubleSlack t (P.light_h M) (M.portrait d).view

theorem lampTrace {U : Studio ι}
    (L : Lab ι) (m : Seal.Mode) (Y : Mint U.heart) (P : U.test.Pencil d s) (t) :
    (strip (U.lamp L m Y P) t).Gel (studio U L m Y (P.f.obj t)) (U.lampTrace L m Y P t) := by
  let F := U.look Y L m
  let g := studio U L m Y (P.f.obj t)
  have r : g.Gel g (.refl _) := frozen (f := g) (g := g) rfl rfl
  exact trans (post (hComp F (P.light Y.metal)) (eye _ t))
    (trans (assoc ..) (trans (pre (light_iso P Y.metal t) (ofMap F)) r))

end

public instance : Gels where
  symm := symm
  trans := trans
  post := post
  pre := pre
  assoc := assoc
  code := code
  peer := peer
  tracePost := tracePost
  lampTrace := lampTrace
  hId A := ⟨DMap.repId A, Iso.refl_trans _⟩
  hComp := hComp
  frozen := frozen
  light_iso := light_iso
  sparseSquare_of_glows := sparseSquare_of_glows

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Calculus
