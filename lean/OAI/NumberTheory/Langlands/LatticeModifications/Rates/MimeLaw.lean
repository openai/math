module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Mimic
public import OAI.NumberTheory.Langlands.LatticeModifications.Tuned
public import OAI.NumberTheory.Langlands.LatticeModifications.ShellWarp
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.MimicCost
import OAI.NumberTheory.Langlands.LatticeModifications.RatesFocus
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Noisy
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Big
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Mimicry suffices for mixed pricing
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Real EN Compression Filter Digit

variable [WarpAPI] [ShellAPI] [SpliceAPI]

omit [SpliceAPI] in
private theorem note_close (t : Tuner) (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∀ᶠ s in atTop, ∀ {K : LabelKit} {A : RateAtlas K} {G : Geo K} {p}
      {Q : Choir A G p}, Q.Valid → ∀ k,
      let z := Ink.msg t ι s k
      let m := Ink.zoom s
      ∀ {d}, 0 ≤ d → ∀ {x y : Traj p ι},
        StepOn x.M (slit p) → StepOn y.M (slit p) →
        Q.InTune m z x → Q.InTune m z y →
        Mimic (Ink.resolution s k / pot s 0.004) d x y 1000 →
        ∀ w : PosReal, dist ((Q.sing m z x).point d w) ((Q.sing m z y).point d w) ≤
          d / pot s 0.0031 * √w := by
  obtain ⟨c,hc,warp⟩ := WarpAPI.warp ι ((t.width ι).C + 1)
  filter_upwards [big, eventually_ge_atTop c⁻¹] with s hs hc'
  intro K A G p Q hq k z m d hd x y hx hy tx ty h w
  have pw := hq.player w
  let e := (pot s 0.0035)⁻¹
  have he : 0 ≤ e := by unfold e; positivity
  have hz := Ink.valid t ι s k
  have hr := Ink.resolution_pos s k
  have hr' : Ink.resolution s k ≤ 1 := by
    growth [hs,hr,Ink.log_resolution_high hs.1.le k]
  have mid := h.played_cost (pw.moves hz).toPlayLaws w.property.le hz hd he
    (by growth unfold [pot] [hs,hr,hr'])
    (fun ha hb _ h hg => warp pw hz ⟨hr.le,hr'⟩ (Ink.focus _ _ hs.1.le _)
      ⟨he,by growth unfold [pot] [hs]⟩ ha hb hd h
      (hg.trans (by growth unfold [pot] [hs,hc,hc',hr])))
    hx hy
  refine (dist_triangle4 ..).trans ((add_le_add (add_le_add (tx.error w hd) mid)
    ((dist_comm ..).trans_le (ty.error w hd))).trans ?_)
  growth unfold [pot,Micro.soot] [hs,Ink.zoom_lg hs.1,hd]

public theorem setup_mimeLaw {Leg : Type} [Fintype Leg] {c : ClockData Leg}
    (t : Tuner) (h : Chassis c) :
    ∀ᶠ s in atTop,
      (∀ {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes} {G : Geo K}
        {Q : Choir A G p}, Q.Valid → ∀ {q : Setup A t h s}, q.Fits → q.MimeLaw Q) := by
  have ha := eventually_all.mpr fun i => note_close t (h.Ax i)
  filter_upwards [ha,heat_noisy t h,big] with s ha hr hs
  intro K A p G Q hq q fit u hu x y hx hy i h
  have hd : 0 ≤ depth s u := by unfold depth; positivity
  have tr := hr fit
  refine (q.band.dist_echo_le q.m q.g i (depth s u) x y
    (ε := depth s u / pot s 0.0031) (by positivity) (fun j => ?_)).trans ?_
  · exact ha _ hq (q.level j) hd (hx j).1.step (hy j).1.step
      (tr.tuned hq hx j) (tr.tuned hq hy j) (h j) _
  · growth unfold [cap,pot] [tr.total,hs,hd]

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
