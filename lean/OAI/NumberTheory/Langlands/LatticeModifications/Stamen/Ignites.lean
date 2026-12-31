module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Warm
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Score
import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Step
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Year ignition from full-slit warmth
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open PIT Sponge Sweep Filter Bench
open scoped Ac Topology

variable [ShadeTools]

private lemma identity {B : Bench} {p : Lamp B} (w : p.eye.Power) (g : p.Good)
    {X Y Z D E : B.N} (q : Mor (X ⊗ₒ Y) Z) (k : p.Cut Z)
    (η : Mor D (Y ⊗ₒ E)) :
    yard w (.id _) η ((p.eval.map q).pull k) =
      gap (p.eval.map (load q η)).range (p.wr k E) := by
  rw [yard,cyl_pull,← Mor.seq_pull,← AF.map_seq,← Mor.gap_gc,arc,Mor.seq_assoc,← load,
    slit]
  erw [Mor.range_aid,Mor.push_top,wr_eq w g]

variable {I : Type} {M : Machine I} {U : UFrame I} [Serre.Available.{0}]
  {p : Lamps M} {h : Hearth U p} {w : h.setting.Watts}
  {X Y : Batch M.N} {hy : Fits U p Y}
  {K : Sb (dish U p (X.mul Y))} {b : Bulb (wick h hy)}

lemma Warm.ignites {s δ : ℝ} (g : ∀ i, (p i).Good)
    (hK : Warm w b δ (.id _) X K)
    (l : Thread.wt b.lamp = 1) (d : Thread.wt b.dress = s⁻¹) :
    Ignites (fusion M X Y) K s δ := by
  obtain ⟨hx,hz,t⟩ := hK
  obtain ⟨k,hk⟩ := (plan U p).sub_surjective (fire h hz) ((peek h hz).inv.pull K)
  refine ⟨k,?_,_,_,fil b,l ▸ Thread.tendsto _,d ▸ Thread.tendsto _,?_⟩
  · change (plan U p).totalSub _ k = _
    erw [ULPlan.totalSub_eq _ _ hz]
    change (peek h hz).inv.push ((plan U p).sub (fire h hz) k) = K
    rw [hk,(peek h hz).inv_epic.push_pull]
  let r (i) : Source (p i).H := .id _
  have sr : ∀ᶠ i in U.f, Stable (w i) (r i) :=
    .of_forall (fun i => stable _ _ fun X J => (p i).eye.active.wr_aid X J)
  let L (i) := (((p i).eval.map (fusion M X Y i)).pull (k i))
  have pan : panel (s := h.setting) (wick h hx) r = ⊤ := by
    rw [panel, ← ULPlan.sub_top]
    congr 1
    funext i
    exact Mor.range_aid _
  have ker : h.setting.plan.sub (h.setting.see (wick h hx ⊗ₒ wick h hy)) L =
      (fuse h hx hy hz).pull K := by
    rw [fuse,Mor.seq_pull,← hk]
    exact (plan U p).sub_pull ..
  have tends := tendsto_yard w b (wick h hx) r sr L
  rw [pan,ker,kernel,← Mor.seq_pull,← path] at tends
  intro ε hε
  have wt : rk ((w.stage.right b.lamp).sub (⊤ : Sb (fire h hx))) = len _ (dish U p X) := by
    rw [Sb.rk_eq,(w.stage_scales _).sb_mul,l,one_mul,Length.sb_top]
    exact ((len _).iso (peek h hx)).symm
  dsimp only [AT.id] at t
  erw [Mor.range_aid,Bulb.Flame,wt] at t
  filter_upwards [tends.eventually_const_le ((sub_lt_self _ hε).trans_le t)]
    with i hi
  exact hi.trans_eq (identity _ (g i) (fusion M X Y i) (k i) _)

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
