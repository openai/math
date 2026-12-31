module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Dew
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar.Script
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.SplitOff.ProfileSplit
import OAI.NumberTheory.Langlands.UltraLimit.UltraTitsBridge
import OAI.NumberTheory.Langlands.RadialEnd

/-!
# Scrolling Busemann increments

Push a pair of passive profiles through a frame gate. For transformed
scripts, pairing at each pushed seat reduces to the main passive profile,
discarding the spare.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics

open Noise Pitch EN Probability.Langlands.Cov _root_.Filter Fwd
open scoped Topology

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Setup E K} {υ I ι : Type} [Fintype υ] [Fintype ι] [DecidableEq ι]

namespace Calendar

open UltraLimit

variable (c : Calendar s υ I) (l : ι → ℕ)

/-- Full gate. -/
def lock (g : c.Peek ι) (i : I) (j : (c.d i).pane) :
    ((c.d i).Lab ι).Gate ((c.d i).Lab ι) :=
  (Lab.Gate.refl _).prod (g ⟨i,j⟩)

/-- Seat with both passive registers varying. -/
def harbor (P Q : Point ι) (i : I) : (c.d i).Flag ι :=
  (c.d i).T.base ((c.d i).drench l P Q)

/-- Back through a gate. -/
def buoy (g : c.Peek ι) (P Q : Point ι) (i : I) : (c.d i).Flag ι :=
  (c.d i).T.act (fun j => (c.lock g i j).symm) (c.harbor l P Q i)

theorem buoy_soak [hv : Fact c.Valid] [Thermal]
    {f : c.Pane → Frame ι} {F} (hf : Tendsto f c.all (𝓝 F)) (P : Point ι) :
    Represents (c.buoy l (c.peekFrame f) (F • P) (F⁻¹ • (1 : Point ι))) (c.soak l P) := by
  have hw : Instrument.Flood (fun a => (c.d a.1).toInstrument) c.all :=
    ⟨c.flood.large.comp tendsto_comap, tendsto_comap.eventually c.flood.ready⟩

  rw [(c.represents_soak l P).represents_iff]
  simp only [Pi.one_apply, NNReal.coe_one, one_mul]
  refine tendsto_order.2 ⟨fun _ hx => Eventually.of_forall fun _ => hx.trans_le dist_nonneg, ?_⟩
  intro ε he
  obtain ⟨δ,hδ,hδε⟩ := exists_between he
  filter_upwards [hv.out.eventually,
    c.eventually_all.mp ((hw.carry l P hf).eventually (ge_mem_nhds hδ))]
    with i hi hd
  rw [buoy, ← hi.sound.dist_act (c.lock (c.peekFrame f) i), hi.sound.act_act_symm, dist_comm]
  refine lt_of_le_of_lt (hi.sound.dist_le _ _ hδ.le ?_) hδε
  intro j hj
  rw [hi.sound.res_act, harbor, Date.seat, Stage.base, Stage.base,
    Beam.flag_adjoin, Beam.flag_adjoin,
    show (c.lock (c.peekFrame f) i j).port =
      (Port.refl _).prod (c.peekFrame f ⟨i,j⟩).port by rfl,
    Screen.run_prod_adjoin, Rack.run_refl, Screen.dist_adjoin_right, hj, one_mul]
  exact hd j

variable {n : Type} [Fintype n] (b : Ori)

/-- Pattern score stripped of the gate and the spare. -/
def scrap (α : c.patterns n) (e : n ↪ ι) (a : c.Pane) :
    (c.d a.1).S.Flag ((c.d a.1).A.prod (GroupLab (c.W a) ι)) :=
  (c.d a.1).C.tag
    (((α a).port b).trans ((c.d a.1).p.prod (wireSelect _ e)))
    (pole (c.W a) b)

/-- Pairing with just the primary profile. -/
def knot (α : c.patterns n) (e : n ↪ ι) (P : Point ι) (i : I) : ℝ :=
  pairing ((c.d i).T.base ((c.d i).splash l P))
    ((c.d i).T.draw fun j => c.scrap b α e ⟨i,j⟩)

namespace Script

variable {c} (q : c.Script ι n)

omit [DecidableEq ι] in
theorem unroll (i : I) (hi : (c.d i).Valid) :
    q.film b i = (c.d i).T.act (fun j => (c.lock q.peek i j).symm)
      ((c.d i).T.draw fun j => (c.d i).S.run (plug _ (Port.left _ _))
        (c.scrap b q.pat q.slot ⟨i,j⟩)) := by
  rw [film, hi.sound.act_draw]
  congr 1
  funext j
  rw [score, scrap, ← Climate.tag_trans, ← Climate.tag_trans, ← Climate.tag_trans]
  rfl

omit [DecidableEq ι] in
theorem pairing_buoy (P Q : Point ι) (i : I) (hi : (c.d i).Valid) :
    pairing (c.buoy l q.peek P Q i) (q.film b i) = c.knot l b q.pat q.slot P i := by
  rw [buoy, q.unroll b i hi, Score2.pairing_eq, hi.sound.pair_act,
    ← Score2.pairing_eq]
  exact hi.split (SplitOff.left _ _) _

theorem scroll [hc : Fact c.Valid] [Thermal] {ξ : Tits (c.Space l)}
    (h : c.Rep (q.film b) ξ) {FM : c.Pane → Frame ι} {F}
    (hq : q.peek = c.peekFrame FM) (hf : Tendsto FM c.all (𝓝 F)) (P Q : Point ι) :
    Tendsto (fun i => c.knot l b q.pat q.slot (F • P) i - c.knot l b q.pat q.slot (F • Q) i)
      c.u (𝓝 (ξ.busemann (c.soak l P) (c.soak l Q))) := by
  refine (TitsRep.busemann h (c.buoy_soak l hf P) (c.buoy_soak l hf Q)).congr' ?_
  filter_upwards [hc.out.eventually] with i hi
  rw [radialEnd_busemann, ← hq, q.pairing_buoy _ _ _ _ i hi, q.pairing_buoy _ _ _ _ i hi]
  simp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar.Script
