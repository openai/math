module

public import OAI.NumberTheory.Langlands.Fork
public import OAI.NumberTheory.Langlands.Porthole.SpectatePort
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Chartwise active commands

On an amplifier of realized systems, `spin` sends any actual arrow
on battery-decorated wires to an arrow in the amplified world; specializing to
wire arrows gives `tick`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Amplifier
open scoped Ac
universe u

variable {N C D : Ac.{u}} [Tensor N] [Abel C] [Abel D] [Measured C] [Measured D]
    {F : AF N C} {G : AF N D} {p : Porthole F} {q : Porthole G}
    {S : Store} {B : ChartBook S} {K : PackOn B N}
    (A : p.sys.Amplifier K q.sys) (i : B.Chart)
    {X Y Z : N}

abbrev socket : (p.leftSpectator _ (A.small i)).Emb q :=
  A.hide i

def spin (f : Mor (F (K.bat i ⊗ₒ X)) (F (K.bat i ⊗ₒ Y))) :
    Mor (G X) (G Y) :=
  Porthole.Emb.map (A.socket i) f

def tick (t : Mor (K.bat i ⊗ₒ X) (K.bat i ⊗ₒ Y)) : Mor (G X) (G Y) :=
  A.spin i (F.map t)

section
variable (t : Mor (K.bat i ⊗ₒ X) (K.bat i ⊗ₒ Y))

theorem tick_passive (f : Mor X Y) : A.tick i (_ ◁ₐ f) = G.map f :=
  Porthole.Emb.map_map (A.socket i) f

theorem tick_seq (t' : Mor (K.bat i ⊗ₒ Y) (K.bat i ⊗ₒ Z)) :
    A.tick i (t ≫ₐ t') = A.tick i t ≫ₐ A.tick i t' := by
  rw [tick, AF.map_seq]
  exact Porthole.Emb.map_seq (A.socket i) _ _

theorem tick_push (s : Sb (F (K.bat i ⊗ₒ X))) :
    (A.tick i t).push (A.close i s) = A.close i (p.sys.map t s) :=
  (Porthole.Emb.push (A.socket i) (F.map t) s).symm

theorem tick_graph :
    G.graphSb (A.tick i t) = A.close i (p.sys.fork t) := by
  refine (Porthole.Emb.graph (A.socket i) (F.map t)).symm.trans (congrArg (A.close i) ?_)
  change ((tLeft _).seq F).graphSb _ = (F.map (forkRow _)).pull ⊥
  rw [forkRow, AF.map_sub, AF.map_seq]
  ext v
  simp [sub_eq_zero]
  rfl

theorem tick_wr (Z : N) :
    q.active.wr (A.tick i t) Z =
      A.tick i ((tAssoc ..).inv ≫ₐ t ▷ₐ Z ≫ₐ (tAssoc ..).hom) := by
  refine (Porthole.Emb.map_wr (A.socket i) (F.map t) Z).symm.trans (congrArg (A.spin i) ?_)
  have d := p.leftSpectator_wr _ (A.small i) (F.map t) Z
  rw [Active.wr_passive] at d
  rw [AF.map_seq, AF.map_seq, d, ← Mor.seq_assoc, ← AF.map_seq, IsoA.inv_hom,
    AF.map_aid, Mor.aid_seq]

end

theorem tick_id :
    A.tick (X := X) i (aid _) = aid _ := by
  have g : K.bat i ◁ₐ aid X = aid _ := by strings
  rw [← g, tick_passive, AF.map_aid]

theorem tick_install {j k} (h : B.Split i j k) (t : Mor (K.bat j ⊗ₒ X) (K.bat j ⊗ₒ Y)) :
    A.tick k (K.installCmd h t) = A.tick j t := by
  apply G.graphSb_le_graphSb.mp
  rw [tick_graph, tick_graph, ← K.install_fork, close_install]

/-- Swap with the stored battery. -/
def lever : Mor (G (K.bat i)) (G (K.bat i)) :=
  A.tick i (tBraid ..).hom

theorem lever_sq : A.lever i ≫ₐ A.lever i = aid _ := by
  rw [lever, ← tick_seq, ← A.tick_id i]
  congr 1
  strings

/-- Replica identity (three transpositions). -/
theorem lever_braid :
    q.active.wr (A.lever i) (K.bat i) ≫ₐ G.map (tBraid ..).hom ≫ₐ q.active.wr (A.lever i) _ =
      q.active.wl _ (A.lever i) := by
  rw [lever, Active.wl, tick_wr]
  simp only [← A.tick_passive i, ← A.tick_seq]
  congr 1
  strings

/-- Action on a passive input, a characterization of closing it. -/
theorem lever_close (s : p.sys.pred (K.bat i ⊗ₒ X)) :
    (q.active.wr (A.lever i) X).push (A.base s) =
      q.sys.ten.lcyl (K.bat i) (A.close i s) := by
  rw [lever, tick_wr, ← A.close_lcyl i, tick_push]
  rw [TensorPP.lcyl, TensorPP.lcyl, ← A.close_cyl12, ← A.close_map]
  rw [TensorPP.cyl12, ← p.sys.toPP.map_seq, ← p.sys.toPP.map_seq]
  congr 2
  strings

end OAI.NumberTheory.Langlands.WireSys.Amplifier
