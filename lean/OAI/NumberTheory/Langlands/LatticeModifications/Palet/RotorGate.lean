module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palet
public import OAI.NumberTheory.Langlands.CubeRotor
public import OAI.NumberTheory.Langlands.ActionA.ModData
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.ActionA.LocalHall
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.Sq.SqBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# The rotor gate in a realized palette

The same clipped Hall estimate as in `Gadget.Hall`, when the palette has
a power realization. We only require Hall with a spectator of positive
rank.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palet

open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable (G : Palet N C) {X Y Z P E F : N}

@[expose] public def ride (f : Mor (X ⊗ₒ Y) Z) (E : N) :
    Mor ((X ⊗ₒ E) ⊗ₒ Y) (Z ⊗ₒ E) :=
  (tAssoc ..).hom ≫ₐ plug (tBraid ..).hom f

@[expose] public def RotorGate : Prop :=
  ∀ {X Y Z : N} {x : Spigot Y}, x.Rotor G.rank →
    ∀ (A : G.Cut X) (f : Mor (X ⊗ₒ Y) Z) (B : G.Cut Z) {ε : ℝ}, 0 < ε →
    ∃ (E : N) (U : G.Cut (X ⊗ₒ E)) (V : G.Cut (Z ⊗ₒ E)),
      0 < G.rank E ∧ U ≤ G.wr A E ∧ G.wr B E ≤ V ∧
      G.Leads (G.wr U Y) (ride f E) V ∧
      G.size (G.wr A E) - G.size U + (G.size V - G.size (G.wr B E)) ≤
        (G.fee x A f B + ε) * G.rank E

public structure Realization where
  T : ActionA C N
  scales : ∀ Y, (T.right Y).Scales (G.rank Y)
  m : (ActionA.regular N).ModData T G.ev
  cyl (Y : N) {X : N} (A : G.Cut X) :
    G.wr A Y = (m.move X Y).hom.push ((T.right Y).sub A)

namespace Realization

variable {G} (w : G.Realization)
variable (A : G.Cut X) (f : Mor (X ⊗ₒ Y) Z) (B : G.Cut Z)

theorem exact (Y) : (w.T.right Y).Exact := (w.scales Y).exact

abbrev move (X Y : N) : IsoA (w.T (G.ev X) Y) (G.ev (X ⊗ₒ Y)) := w.m.move X Y

def i (E : N) : Mor (w.T A.obj E) (G.ev (X ⊗ₒ E)) :=
  (w.T.right E).map A.incl ≫ₐ (w.move X E).hom

def q (E : N) : Mor (G.ev (Z ⊗ₒ E)) (w.T B.quot E) :=
  (w.move Z E).inv ≫ₐ (w.T.right E).map B.proj

def clip : Mor (w.T A.obj Y) B.quot :=
  w.i A Y ≫ₐ G.ev.map f ≫ₐ B.proj

theorem i_monic (E) : (w.i A E).Monic :=
  ((w.exact E).map_monic A.incl_monic).seq (w.move _ _).hom_monic

theorem q_epic (E) : (w.q B E).Epic :=
  (w.move _ _).inv_epic.seq ((w.exact E).map_epic B.proj_epic)

theorem i_range (E) : (w.i A E).range = G.wr A E := by
  rw [i,Mor.range_seq,w.cyl]
  rfl

theorem q_ker (E) : (w.q B E).ker = G.wr B E := by
  rw [q,Mor.ker_seq, ← (w.exact E).sub_ker,Sb.ker_proj,w.cyl]
  exact (w.move _ _).symm.pull_eq_push _

theorem i_nat (g : Mor E F) :
    w.i A E ≫ₐ G.ev.map (X ◁ₐ g) = w.T.map (aid A.obj) g ≫ₐ w.i A F := by
  have h : w.T.map (aid (G.ev X)) g ≫ₐ (w.move X F).hom =
      (w.move X E).hom ≫ₐ G.ev.map (X ◁ₐ g) := by
    simpa only [AF.map_aid] using! w.m.natural (aid X) g
  rw [i,i,Mor.seq_assoc, ← h]
  dsimp only [BiAF.right]
  rw [← raₐ% w.T.map_seq, ← raₐ% w.T.map_seq]
  simp

theorem i_assoc (E F : N) :
    (w.T.right F).map (w.i A E) ≫ₐ (w.move _ _).hom ≫ₐ G.ev.map (tAssoc ..).hom =
      (w.T.assoc A.obj E F).hom ≫ₐ w.i A (E ⊗ₒ F) := by
  have h :
      (w.T.right F).map (w.move X E).hom ≫ₐ (w.move _ _).hom ≫ₐ G.ev.map (tAssoc ..).hom =
        (w.T.assoc (G.ev X) E F).hom ≫ₐ (w.move X _).hom :=
    w.m.assoc X E F
  rw [i,i,AF.map_seq,Mor.seq_assoc,h]
  dsimp only [BiAF.right]
  rw [raₐ% w.T.assoc_nat, tMap_aid]

theorem clip_insert (g : Mor E (Y ⊗ₒ F)) :
    w.T.insert g (w.clip A f B) =
      w.i A E ≫ₐ G.ev.map (plug g f) ≫ₐ w.q B F := by
  have h : w.i A (Y ⊗ₒ F) ≫ₐ G.ev.map (tAssoc ..).inv =
      (w.T.assoc ..).inv ≫ₐ (w.T.right F).map (w.i A Y) ≫ₐ (w.move _ _).hom := by
    apply (w.T.assoc A.obj Y F).hom_isIso.cancel_left.mp
    rw [← raₐ% w.i_assoc, ← G.ev.map_seq, IsoA.hom_inv, G.ev.map_aid,
      Mor.seq_aid, IsoA.hom_inv_seq]
  have j : (w.T.right F).map (G.ev.map f) ≫ₐ (w.move _ _).hom =
      (w.move _ _).hom ≫ₐ G.ev.map (f ▷ₐ F) := w.m.natural f _
  rw [ActionA.insert]
  change _ ≫ₐ _ ≫ₐ (w.T.right F).map _ = _
  simp only [clip,plug,q,AF.map_seq,Mor.seq_assoc]
  rw [raₐ% w.i_nat, raₐ% h, ← raₐ% j,IsoA.hom_inv_seq]

theorem clip_carried (E) :
    w.T.carried (w.clip A f B) E =
      (w.T.right Y).map (w.i A E) ≫ₐ (w.move _ _).hom ≫ₐ
        G.ev.map (ride f E) ≫ₐ w.q B E := by
  rw [ActionA.carried,clip_insert,ride,G.ev.map_seq,Mor.seq_assoc,raₐ% w.i_assoc]

theorem clip_rk (x : Spigot Y) :
    (len C).rk (w.T.insert x.val (w.clip A f B)) = G.fee x A f B := by
  rw [clip_insert, Length.rk, ← Mor.seq_assoc,Mor.range_seq,Mor.range_seq,
    i_range, fee,G.cost_map]
  have h := (len C).sb_push_add (w.q B x.carrier)
    (G.map (plug x.val f) (G.wr A x.carrier))
  rw [q_ker] at h
  exact eq_sub_of_add_eq h

include w

public theorem gate [RotorKit.{0,0}] : G.RotorGate := by
  intro X Y Z x hx A f B ε he
  obtain ⟨E,U,V,hE,h,low⟩ := ActionA.hall_local (ℓ := len C) w.m.promote w.exact G.isRank
    (fun X Y => ((w.scales Y).len_mul X).trans (mul_comm _ _))
    ⟨X,⟨.mono _ A.incl_monic⟩⟩ ⟨Z,⟨.epi _ B.proj_epic⟩⟩ hx (w.clip A f B) he
  refine ⟨E,(w.i A E).push U,(w.q B E).pull V,hE,
    by rw [← w.i_range]; exact Mor.push_le_range ..,
    by rw [← w.q_ker]; exact Mor.ker_le_pull .., ?_,?_⟩
  · rw [ActionA.Hall,clip_carried] at h
    rw [Leads,map, ← Mor.push_le_iff, w.cyl, (w.exact Y).sub_push]
    simp only [Mor.seq_push] at h
    exact h
  · rw [clip_rk] at low
    simp only [size]
    rw [(len C).sb_push_monic (w.i_monic _ _), (len C).sb_pull,
      (w.q_epic _ _).range, q_ker, inf_top_eq,add_sub_cancel_right,
      ← w.i_range, ← Length.rk, Length.rk_monic _ (w.i_monic _ _)]
    exact low

end Realization

end OAI.NumberTheory.Langlands.LatticeModifications.Palet
