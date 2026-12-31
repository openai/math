module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Session
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge.Spectator
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Program.ReadRise
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Program.AfterChain
import OAI.NumberTheory.Langlands.Length.SbDist

/-! To get ordinary convergence of a paired-program readout it
suffices to identify a single cluster value at infinity. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Session
open Filter Topology

lemma of_rise {a e : ℕ → ℝ} {l : Filter ℕ} [NeBot l] (u : l ≤ atTop)
    (z : Tendsto e atTop (𝓝 0))
    (b : ∀ i j, i ≤ j → a j ≤ a i + e i + e j)
    {r : ℝ} (t : Tendsto a l (𝓝 r)) :
    Tendsto a atTop (𝓝 r) := by
  refine tendsto_order.2 ⟨fun s hs => ?_,fun s hs => ?_⟩
  · filter_upwards [z.eventually (gt_mem_nhds (sub_pos.mpr hs))] with i hi
    have h : r ≤ a i + e i + 0 :=
      le_of_tendsto_of_tendsto t ((z.mono_left u).const_add _)
        (u ((eventually_ge_atTop i).mono (b i)))
    linarith
  · have k := t.add (z.mono_left u)
    obtain ⟨i,h⟩ := (k.eventually (gt_mem_nhds (show r + 0 < s by simpa))).exists
    have lt : 0 < s - (a i + e i) := sub_pos.mpr h
    filter_upwards [eventually_ge_atTop i,z.eventually (gt_mem_nhds lt)] with j ij hj
    exact (b _ _ ij).trans_lt (by linarith)

public lemma Good.of_cluster {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]
    {b c : Base S} {s t : Format} {x : Station b s} {y : Station c t}
    {g : Session x y} (h : g.Good)
    {p : Program x.box} {q : Program y.box}
    (hp : len S p.bat = 1) (hq : len S q.bat = 1)
    {U : UFrame ℕ} (u : U.f ≤ atTop) {r : ℝ}
    (k : Tendsto (fun n => p.read q (len S) (g.pad n).box) U.f (𝓝 r)) :
    Tendsto (fun n => p.read q (len S) (g.pad n).box) atTop (𝓝 r) := by
  have z := h.zero.const_mul 2
  rw [mul_zero] at z
  refine of_rise u z (fun i j ij => ?_) k
  obtain ⟨f,b⟩ := h.copies i j ij
  have a := p.rise q hp hq f (g.pad i).box (g.pad j).box
  calc
    _ ≤ p.read q (len S) (g.pad i).box + (g.err i + g.err j) + (g.err i + g.err j) :=
      a.trans (add_le_add (add_le_add le_rfl (b s.box t.box).pull) (b s.box t.box).epi)
    _ = _ := by ring



variable {S : Ac.{0}} [Abel S] [Measured S]

lemma size_change {X Y : S} {f : Mor X Y} {V W} {e} (h : Near f V W e) :
    len S W.quot ≤ len S V.quot + 2*e := by
  have d := ((len S).sub_le_sbDist V (f.pull W)).trans h.pull
  linarith only [d,h.epi,Program.pull_add (len S) f W,(len S).sb_add_quot V,
    (len S).sb_add_quot (f.pull W)]

public lemma Good.bounded_lengths [Tensor S]
    {b c : Base S} {s t : Format} {x : Station b s} {y : Station c t}
    {g : Session x y} (h : g.Good) (i j) :
    ∃ M, ∀ n, len S ((g.pad n).masks i j).quot ≤ M := by
  obtain ⟨M,b⟩ := h.zero.bddAbove_range
  refine ⟨len S ((g.pad 0).masks i j).quot + 2*(g.err 0 + M), fun n => ?_⟩
  obtain ⟨_,k⟩ := h.copies 0 n (Nat.zero_le _)
  exact (size_change (k i j)).trans (add_le_add le_rfl (by gcongr; exact b ⟨_,rfl⟩))

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Session
