module

public import OAI.NumberTheory.Langlands.VitrineSpin
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.PackOn.Install
import OAI.NumberTheory.Langlands.GraphSquare

/-!
# Moving the spectator to a slot means swapping, even at a partial display

The viewer lever on E is itself a slot operation: it swaps E
with an explicitly displayed E factor, using the braid. The whole-display
cut identification already appears as `lever_close`; we record even
the partial version. We also do this on arrows, to make verification
quick even without appealing to reasoning with graphs.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.WireSys.Amplifier

open scoped Ac
universe u

variable {N C D : Ac.{u}} [Tensor N] [Abel C] [Abel D] [Measured C] [Measured D]
    {F : AF N C} {G : AF N D} {p : Porthole F} {q : Porthole G} {X Y : N}
    {S : Store} {B : ChartBook S} {K : PackOn B N} {i j k : B.Chart}
    (A : p.sys.Amplifier K q.sys)

/-- Using slots at j and displaying i; or using slots at j+i
and no explicit i (then adjoining i redundantly): comparison
by lever. -/
theorem lever_partial (h : B.Split j i k) (s : p.sys.pred (K.bat j ⊗ₒ K.bat i ⊗ₒ X)) :
    (q.active.wr (A.lever i) X).push (A.close j s) =
      q.sys.ten.lcyl _ (A.close k (p.sys.map (K.prepend h X).hom s)) := by
  rw [lever, tick_wr, ← A.tick_install j h, ← A.close_install h.symm, tick_push]
  rw [PackOn.install, TensorPP.lcyl, TensorPP.lcyl, ← A.close_cyl12, ← A.close_map]
  rw [TensorPP.cyl12, p.sys.ten.cyl_map]
  simp only [PackOn.installCmd, PackOn.prepend_hom, PackOn.prepend_inv, ← p.sys.toPP.map_seq]
  rw [← K.join_braid h.symm]
  congr 2
  simp only [Mor.seq_assoc]
  rw [← Mor.seq_assoc (((tBraid _ _).hom ≫ₐ (K.join h).hom) ▷ₐ _),
    ← tMap_seq, Mor.seq_assoc (tBraid ..).hom (K.join h).hom, IsoA.hom_inv]
  strings

private theorem lever_graph {f : Mor (G (K.bat i ⊗ₒ X)) (G (K.bat i ⊗ₒ Y))}
    {g : Mor (G X) (G Y)}
    (h : (q.active.wr (A.lever i) (bip X Y)).push (((tLeft _).seq G).graphSb f) =
      q.sys.ten.lcyl _ (G.graphSb g)) :
    f ≫ₐ q.active.wr (A.lever i) Y =
      q.active.wr (A.lever i) X ≫ₐ q.active.wl _ g :=
  AT.natural_of_graph
    (F := (tLeft (K.bat i)).seq G) (G := (tLeft (K.bat i)).seq G)
    ⟨fun _ => q.active.wr (A.lever i) _, fun _ => (q.active.wr_natural ..).symm⟩
    (h.trans (q.graph_tensor_left (AF.id _) _ _)).le

theorem lever_bare (f : Mor (F (K.bat i ⊗ₒ X)) (F (K.bat i ⊗ₒ Y))) :
    Porthole.Emb.map A.base f ≫ₐ q.active.wr (A.lever i) Y =
      q.active.wr (A.lever i) X ≫ₐ q.active.wl _ (A.spin i f) := by
  apply lever_graph
  let s := ((tLeft (K.bat i)).seq F).graphSb f
  have e : A.base s = ((tLeft (K.bat i)).seq G).graphSb (Porthole.Emb.map A.base f) :=
    (Porthole.Emb.hom A.base).wireSb_graph_seq _ _
  rw [← e, A.lever_close, A.graph_spin]

theorem lever_spin (h : B.Split j i k)
    (f : Mor (F (K.bat j ⊗ₒ K.bat i ⊗ₒ X)) (F (K.bat j ⊗ₒ K.bat i ⊗ₒ Y))) :
    A.spin j f ≫ₐ q.active.wr (A.lever i) Y =
      q.active.wr (A.lever i) X ≫ₐ q.active.wl _ (A.spin k
        (F.map (K.prepend h X).inv ≫ₐ f ≫ₐ F.map (K.prepend h Y).hom)) := by
  apply lever_graph
  let L := (tLeft (K.bat i)).seq ((tLeft (K.bat j)).seq F)
  have e : A.close j (L.graphSb f) = ((tLeft _).seq G).graphSb (A.spin j f) :=
    (Porthole.Emb.hom (A.socket j)).wireSb_graph_seq _ _
  rw [← e, A.lever_partial h, A.graph_spin]
  let a : AT L ((tLeft _).seq F) :=
    { app := fun X => F.map (K.prepend h X).hom
      natural := fun u => by
        change F.map (_ ◁ₐ _ ◁ₐ u) ≫ₐ _ = _ ≫ₐ F.map (_ ◁ₐ u)
        rw [← F.map_seq, ← F.map_seq, PackOn.prepend_hom, PackOn.prepend_hom]
        congr 1
        strings }
  refine congrArg _ (congrArg _ (a.graphSb_eq _ _ (F.iso _).hom_epic ?_))
  change F.map _ ≫ₐ _ = _
  rw [← Mor.seq_assoc, ← F.map_seq, IsoA.hom_inv, F.map_aid, Mor.aid_seq]

end OAI.NumberTheory.Langlands.WireSys.Amplifier
