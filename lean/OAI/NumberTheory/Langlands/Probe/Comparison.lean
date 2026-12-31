module

public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
public import OAI.NumberTheory.Langlands.Price.RelationAPI
import OAI.NumberTheory.Langlands.Probe.RelayBounds
import OAI.NumberTheory.Langlands.Price.PolyHolo
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.Price.Comparison
import OAI.NumberTheory.Langlands.Price.Regular

/-!
# Model comparison via phase relation

* Compare phase defects through relay and recovery for prices at two
  parameters. Obtain some finite bound, uniform across all parameters.
* Along two parallel half-plane traces shifted by a real step, at any
  real boundary point there is an interval of evaluations relaying the
  desired phase estimate with arbitrarily small extra loss.
* Thus the sharp phase estimate follows from the relation maximum
  principle.
* Let the shift go to zero. To get the strict endpoint use regularity.
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open DG CategoryTheory Filter Topology

variable {ι : Type} [Fintype ι] {d : ι → ℕ}
  {C D : DGCat.{0}} [Stable C] [Stable D] {A B : TriCat.{0}}
  {Γ : (ι → ℚ) → C.triCat ⥤ A} {Δ : (ι → ℚ) → D.triCat ⥤ B}
  {P : Price A} {Q : Price B}
  {V : (ι → ℂ) → Price C.triCat} {W : (ι → ℂ) → Price D.triCat}

open Price in
private lemma i_mem : Complex.I ∈ uhp := by show 0 < Complex.I.im; simp

section

variable [Price.RelationAPI]
  (F : Enh C D) {a b : ℝ}
  (v : View d Γ P V) (m : Model d Δ Q W)
  (r : Relay Γ Δ P Q F.h a b) {z} (hz : z ∈ upper)

include v m r hz

private lemma shifted_high {t : ℝ} (lt : t < 0) :
    (V z).SendsHigh (W (traceAt z t Complex.I)) F.h a := by
  have p := Price.RelationAPI.high
    (fun w => V (traceAt z 0 w)) (fun w => W (traceAt z t w)) F
  obtain ⟨L,glob⟩ := r.global_bound v m
  have s := p.halfPlane (d := a)
    (v.poly_trace hz 0).holoOn (m.poly_trace hz t).holoOn
    ⟨_, i_mem, v.complete _, m.complete _,
      r.mapBounded v m (traceAt_upper hz _ i_mem) (traceAt_upper hz _ i_mem)⟩
    ⟨L, fun _ hw => (glob _ (traceAt_upper hz _ hw) _ (traceAt_upper hz _ hw)).high⟩
    ⟨∅, Set.countable_empty, fun u _ _ hl => r.edge_high v m hz u lt hl⟩
    _ i_mem
  simpa only [traceAt_zero] using s

private lemma shifted_low {t : ℝ} (lt : 0 < t) :
    (V z).SendsLow (W (traceAt z t Complex.I)) F.h b := by
  have p := Price.RelationAPI.low
    (fun w => V (traceAt z 0 w)) (fun w => W (traceAt z t w)) F
  obtain ⟨L,glob⟩ := r.global_bound v m
  have s := p.halfPlane (d := b)
    (v.poly_trace hz 0).holoOn (m.poly_trace hz t).holoOn
    ⟨_, i_mem, v.complete _, m.complete _,
      r.mapBounded v m (traceAt_upper hz _ i_mem) (traceAt_upper hz _ i_mem)⟩
    ⟨L, fun _ hw => (glob _ (traceAt_upper hz _ hw) _ (traceAt_upper hz _ hw)).low⟩
    ⟨∅, Set.countable_empty, fun u _ _ hl => r.edge_low v m hz u lt hl⟩
    _ i_mem
  simpa only [traceAt_zero] using s

private lemma sharp_ge {p X} (h : (V z).Ge p X) : (W z).Ge (p-a) (F.h.obj X) := by
  intro q hq
  obtain ⟨s,hq',hs⟩ := exists_between hq
  have evt := (Price.tendsto_iff.mp (m.trace_tendsto hz)) (s - q) (sub_pos.mpr hq')
  obtain ⟨t,c,lt⟩ :=
    ((evt.filter_mono (nhdsWithin_le_nhds (s := Set.Iio 0))).and self_mem_nhdsWithin).exists
  have y := shifted_high F v m r hz lt (h (a := s + a) (by linarith))
  exact (W z).high_mono (c.disp.symm.high y) (by linarith)

private lemma sharp_low {p X} (h : (V z).Low p X) : (W z).Low (p+b) (F.h.obj X) := by
  refine (W z).low_of_forall fun q hq => ?_
  have evt := (Price.tendsto_iff.mp (m.trace_tendsto hz)) (q - (p+b)) (sub_pos.mpr hq)
  obtain ⟨t,c,lt⟩ :=
    ((evt.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  have y := shifted_low F v m r hz lt h
  exact (W z).low_mono (c.disp.symm.low y) (by linarith)

private lemma sharp : Reached (V z) (W z) F.h a b where
  high h := by
    obtain ⟨K,k⟩ := r.mass_bound v m hz hz
    exact (v.complete z).regular.map_high F.exact k (fun _ _ => sharp_ge F v m r hz) h
  low h := sharp_low F v m r hz h
  mass := r.mass_bound v m hz hz

end

theorem comparison [Price.RelationAPI] : ComparisonAPI where
  reach := fun F _ _ v m r _ hz => sharp F v m r hz

end OAI.NumberTheory.Langlands.Probe
