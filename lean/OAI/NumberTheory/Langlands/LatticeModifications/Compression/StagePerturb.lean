module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StageMinimal
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Atlas
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.WaveTransfer
import OAI.NumberTheory.Langlands.FinLaw.Entropy

/-!
# Changes of message on a stage

Noise winding lets us refund a tagless change of message as a change of
thermal state (on full stages). Otherwise direct cost via the catalyst
and entropy.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression
open EN Lab Canvas
open FinLaw (unif)

variable {ι B : Type} [Fintype ι] [AddCommGroup B] {σ : V ι}
  {H : Geo finiteKit} {T w : ℝ} {M : Lab finiteKit} {Z : Type} [MetricSpace Z]
  {m m' : Msg ι B M} {D : ALab finiteKit} {J : Mark ι B D}
  {s : Stage ι B} {x : State H D.lab}

namespace Box

omit [Fintype ι] in
lemma at_loc (b : Box ι) (hp : Vpos σ) {d} (hd : d ∈ net (b.mesh σ)) (i) :
    (b i).At (b.loc hp d i) (d i / σ i) :=
  (b i).at_scaled (hp i) _ (cong_net.mp (b.loc_spec hp hd) i)

variable {b : Box ι} {u : Smooth ι M}

lemma offset_le (hp : Vpos σ) (u : Smooth ι M) (j) (v) :
    ‖scaled σ (u.offset σ j v)‖ ≤ |u.scale.step j| := by
  refine scaled_le hp (abs_nonneg _) fun i => ?_
  unfold Smooth.offset Smooth.sign
  split_ifs <;> simp [abs_mul, abs_of_pos (hp i), mul_nonneg (abs_nonneg _) (hp i).le]

omit [Fintype ι] in
lemma offset_cong (hp : Vpos σ) (hb : b.Supports (some u)) (j : ℤ) (v) :
    Cong (net (b.side σ)) (b.point σ (j • b.kick (some u) v)) (u.offset σ j v) := by
  apply cong_net.mpr
  intro i
  apply Cong.of_mem
  have h := tick_mul (at_pace hb j v i).cong.mem (σ i)
  rw [sub_mul] at h
  convert h using 2
  · rfl
  · exact (div_eq_iff (hp i).ne').mp ((b i).point_one_div (hp i) _)
  · simp only [pace, Smooth.offset]; split <;> simp

omit [Fintype ι] in
lemma offset_mem (hp : Vpos σ) (hb : b.Supports (some u)) (j : ℤ) (v) :
    u.offset σ j v ∈ net (b.mesh σ) := by
  have h := (net_le (b.side_mem_mesh σ)) (offset_cong hp hb j v).mem
  simpa using sub_mem (b.point_mem _ (j • b.kick (some u) v)) h

end Box


namespace Stage
open Controller

def fill (s : Stage ι B) (m : Msg ι B M) (J : Mark ι B D) (T : ℝ) (x : State H D.lab)
    (z : State H (s.b.noise.lab.prod M)) : State H (s.label M) :=
  push (s.coord m).symm (s.a.signal J T x ⊗ₑ z)

lemma input_eq :
    s.input m J T x = s.fill m J T x (s.b.state H m.smooth T) := rfl

lemma dist_fill (z z' : State H (s.b.noise.lab.prod M)) :
    dist (s.fill m J T x z) (s.fill m J T x z') = dist z z' := by simp [fill]

omit [Fintype ι] in
lemma Valid.also (hs : s.Valid m J) (hc : m'.σ = m.σ) (hu : m'.smooth = m.smooth)
    (hm : ∀ v, m'.m v ∈ s.ground m) :
    s.Valid m' J := ⟨hc.symm ▸ hs.covers, hu.symm ▸ hs.supports, fun v => hc.symm ▸ hm v⟩

namespace Valid
variable (hs : s.Valid m J) (hs' : s.Valid m' J) (full : s.Full m.σ)
include hs

lemma coord_apply (a n v) :
    s.coord m ((a, n), v) = (a + s.msgVal m v + s.nodeVal m.σ n, n, v) := by
  rw [add_assoc, msgVal, nodeVal, ←hs.covers.add _ (hs.mem _) _ (s.b.node_mem _ _)]
  rfl

lemma compensate (hs' : s.Valid m' J) (full : s.Full m.σ)
    (hc : m'.σ = m.σ) (d : M → s.b.Noise)
    (he : ∀ v, s.msgVal m' v = s.msgVal m v + s.nodeVal m.σ (d v)) :
    s.wound m' J T x (fun _ => d) =
      s.fill m J T x (push (drift _ d) (s.b.state H m'.smooth T)) := by
  rw [←tile_id_eq, tile_wound, hs'.tile_input, fill, tile_gate, tile_tens, tile_push]
  congr 2
  · funext i
    rcases i with ⟨⟨a, n⟩, v⟩
    rw [hc, hs.coord_apply, he, add_assoc, add_assoc, ←hs.node_add full, add_sub_cancel]
    exact (add_assoc ..).symm
  · funext i; rw [sub_eq_add_neg]; rfl


variable {u : Smooth ι M}

omit [Fintype ι] in
lemma step (hp : Vpos m.σ) (hu : m.smooth = some u) (j) : s.Valid (m.step u j) J :=
  hs.also rfl rfl (fun v => mem_grid_iff.mpr (add_mem (mem_grid_iff.mp (hs.mem v))
    (Box.offset_mem hp (hu ▸ hs.supports) j v)))

lemma step_read [Control H] [Split H] (p : Probe H T M Z) (full : s.Full m.σ)
    (hv : J.Valid) (cap : Caps D x 0 T) (hp : Vpos m.σ) (hu : m.smooth = some u) (j) :
    p.read (s.input (m.step u j) J T x) =
      p.read (s.fill m J T x (s.b.translate H u T j)) := by
  let d v := j • s.b.kick (some u) v
  have h := hs.step hp hu j
  rw [←h.wound_read p full hv cap (fun _ => d), hs.compensate h full rfl d]
  · erw [←s.b.wind_drift (some u) j, show (m.step u j).smooth=some u from hu]
    rfl
  · intro v
    have hm := Box.offset_mem hp (hu ▸ hs.supports) j v
    rw [hs.node_eq full hm (Box.offset_cong hp (hu ▸ hs.supports) j v),
      msgVal, msgVal, ←hs.covers.add _ (hs.mem _) _ (mem_grid_iff.mpr hm)]
    exact congrArg _ (Prod.ext rfl (add_zero _).symm)


variable [ReadingComparisonResults]

lemma message (hs' : s.Valid m' J) (full : s.Full m.σ)
    (p : Probe H T M Z) (g : Good H w) (hv : J.Valid) (cap : Caps D x 0 T) (hp : Vpos m.σ)
    (hc : m'.σ = m.σ) (hu : m'.smooth = m.smooth)
    (tag : ∀ v, (m'.m v).2 = (m.m v).2)
    {h : ℝ} (hm : (unif M).expect (fun v => ‖scaled m.σ ((m'.m v).1 - (m.m v).1)‖) ≤ h) :
    dist (p.read (s.input m' J T x)) (p.read (s.input m J T x)) ≤
      128 * dimCost ι * h ^ (1 / 3:ℝ) * T * √w := by
  let := g.split
  let := g.control
  let δ v := (m'.m v).1 - (m.m v).1
  let d v := s.b.loc hp (δ v)
  have hδ v : δ v ∈ net (s.b.mesh m.σ) :=
    sub_mem (hc ▸ mem_grid_iff.mp (hs'.mem _)) (mem_grid_iff.mp (hs.mem _))
  have he v : s.msgVal m' v = s.msgVal m v + s.nodeVal m.σ (d v) := by
    rw [hs.node_eq full (hδ v) (s.b.loc_spec hp (hδ v)), msgVal, msgVal,
      ←hs.covers.add _ (hs.mem _) _ (mem_grid_iff.mpr (hδ v))]
    exact congrArg _ (Prod.ext (add_sub_cancel ..).symm ((tag v).trans (add_zero _).symm))
  have h₀ := le_trans ((unif M).expect_nonneg (fun _ _ => norm_nonneg _)) hm
  rw [←hs'.wound_read p (hc.symm ▸ full) hv cap (fun _ => d),
    hs.compensate hs' full hc d he, hu, input_eq]
  refine (p.lip ..).trans ?_
  rw [dist_fill, ←Box.W_zero]
  apply Box.drift_W g cap.le _ h₀
  exact fun i => ⟨_, fun v => s.b.at_loc hp (hδ v) i, ((unif M).expect_mono
    (fun v _ => scaled_abs_le _ (δ v) i)).trans hm⟩

lemma entropy (hs' : s.Valid m' J)
    (g : Good H w) (hv : J.Valid) (cap : Caps D x 0 T)
    (hc : m'.σ = m.σ) (hu : m'.smooth = m.smooth) :
    dist (s.input m' J T x) (s.input m J T x) ≤
      4 * √((unif M).entropy (fun v => m'.m v - m.m v)) * T * √w := by
  let := g.split
  let := g.control
  let e := (s.coord m).trans (s.coord m').symm
  have he : push e (s.input m J T x) = s.input m' J T x := by
    rw [input, input, push_trans, push_push_symm, hu]
  rw [←he]
  let d v := s.msgVal m v - s.msgVal m' v
  refine (g.change cap.le (hs.low hv cap) (hs.catalyst hv cap) e (fun i => d i.2) ?_).trans ?_
  · rintro ⟨⟨a, n⟩, v⟩
    apply (s.coord m').injective
    change _ = s.coord m' ((a + d v, n), v)
    rw [hs'.coord_apply, hc, Gate.trans_apply, Gate.apply_symm_apply, hs.coord_apply]
    unfold d
    rw [add_assoc a (_ - _), sub_add_cancel]
  · have ht := cap.le
    gcongr
    erw [←FinLaw.entropy_map _ Prod.snd d, FinLaw.map_unif_snd]
    refine ent_le _ ?_
    have hd v : d v = s.a.q (-(m'.m v - m.m v)) := by
      rw [neg_sub, hs.covers.sub (hs.mem _) (hc ▸ hs'.mem _)]
      rfl
    intro u v eq
    rw [hd, hd, eq]

end Valid

lemma unsmooth [ReadingComparisonResults] (g : Good H w) (ht : 0 ≤ T) :
    dist (s.input m J T x) (s.input {m with smooth := none} J T x) ≤ 4 * T * √w := by
  rw [input, input]
  change dist _ (push (s.coord m).symm (_ ⊗ₑ (s.b.thermal H T ⊗ₑ 0))) ≤ _
  simpa using (Box.W_vs_Z (u:=m.smooth) (b:=s.b) g ht 0 0)

end Stage
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
