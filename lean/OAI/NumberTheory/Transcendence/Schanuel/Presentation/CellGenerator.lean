module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorProduct

/-!
# Playing a generator for a cell
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ShiftedLattice
variable {ι : Type} {W : Env ι} {d e : Bulk ι} {X Y Z : Frame ι}

/-- Generator representative at register scale. -/
abbrev Rep.song (W : Env ι) (R : Reg ι) (g : ∀ i, Gen (R i))
    (hr : W.Mild (fun i => (g i).portLayout.rad / W.eps i)) : Rep W R.bulk R :=
  @Rep.ofGen ι W R.bulk R.toFrame g (Rep.origin W R).dim hr

variable [Sound] {R S T : ThermalReg W.thermalScale}

namespace Cell

def Play (x : Cell W R) (g : ∀ i, Gen (R i)) : Prop :=
  ∃ hr, (Rep.song W R g hr).lat = x.val

variable {x : Cell W R} {y : Cell W S} {g : ∀ i, Gen (R i)} {k : ∀ i, Gen (S i)}

lemma Play.mild (h : Play x g) : W.Mild (fun i => (g i).portLayout.rad / W.eps i) := h.choose

lemma Play.lat (h : Play x g) : (Rep.song W R g h.mild).lat = x.val := h.choose_spec

lemma Play.unique {x' : Cell W R} (h : Play x g) (k : Play x' g) : x = x' :=
  ext (h.lat.symm.trans k.lat)

lemma play_cellO (W : Env ι) (R : ThermalReg W.thermalScale) :
    (cellO W R).Play (fun i => Gen.wire 0 (R i)) :=
  ⟨(Rep.origin W R).rad, rfl⟩

lemma Play.track (hx : x.Play g)
    (e : ∀ i, R i ≃ S i)
    (h : ∀ i, (g i).pp.Track (k i).pp (e i))
    {r : W.Fits R.bulk S.bulk} {hs}
    (hy : (x.val.rescale r).push _ (fun i => (e i).pmat ℂ) hs = y.val) :
    y.Play k := by
  have mild : W.Mild (fun i => (k i).portLayout.rad / W.eps i) := by
    apply hx.mild.of_le
    intro i
    apply div_le_div_of_nonneg_right _ (W.eps_pos i).le
    obtain ⟨σ,hσ,_⟩ := (h i).symm
    exact PortLayout.rad_emb σ (fun _ _ _ => (hσ.rel_iff σ.injective ..).mp)
  refine ⟨mild, ?_⟩
  rw [← hy, ← hx.lat, ← Rep.rescale_lat]
  symm
  exact Rep.push_track h hs

variable {L : ∀ i, Layout ℝ (R i)} {K : ∀ i, Layout ℝ (S i)}

lemma Play.perm_pulse (hx : x.Play fun i => .pulse (L i))
    (e : ∀ i, R i ≃ S i)
    (h : ∀ i, (L i).Local (K i) (e i))
    {r : W.Fits R.bulk S.bulk} {hs}
    (hy : (x.val.rescale r).push _ (fun i => (e i).pmat ℂ) hs = y.val) :
    y.Play fun i => .pulse (K i) :=
  hx.track e (fun i => PP.track_pulse _ (h i)) hy

lemma Play.transport (hx : x.Play g) {M : Mats S.toFrame R} {r : W.Fits R.bulk S.bulk} {hs}
    (hy : (x.val.rescale r).push _ M hs = y.val) :
    y.Play fun i => (g i).push _ (hs i) := by
  refine ⟨hx.mild, ?_⟩
  rw [← hy, ← hx.lat, ← Rep.rescale_lat, ← Rep.push_lat]
  refine Rep.eq_track (fun i => ?_)
  change (((g i).push _ (hs i)).pp).Track ((g i).pp.push _ (hs i)) _
  refine ⟨.refl _, fun _ _ _ => id, fun v z => ?_⟩
  simp only [PP.sol_push, PP.sol_pp]
  rw [exists_eq_left']
  exact Iff.of_eq (congrArg (· = z) (mulVec_mulVec ..).symm)

variable [HasInterchange]

lemma Play.prod (hx : x.Play g) (hy : y.Play k) :
    (x.tensor y).Play fun i => (g i).prod (k i) := by
  refine ⟨((Rep.song W R g hx.mild).prodR (Rep.song W S k hy.mild)).rad, ?_⟩
  rw [tensor_val_accurate (ex := hx.lat) (ey := hy.lat) (Rep.accurate_gen_left ..)]
  exact (Rep.eq_track (fun i => PP.track_gens (g i) (k i))).symm

lemma Play.prod_pulse (hx : x.Play fun i => .pulse (L i)) (hy : y.Play fun i => .pulse (K i)) :
    (x.tensor y).Play fun i => .pulse ((L i).prod (K i)) := by
  simpa only [Gen.pulse_prod] using! hx.prod hy
