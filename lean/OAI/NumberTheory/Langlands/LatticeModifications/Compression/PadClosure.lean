module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.PadAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StructuralAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ReadAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RayAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.TrialTools
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StagePi
import OAI.NumberTheory.Langlands.Pivot
import OAI.NumberTheory.Langlands.EntropyTensorBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Trials
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.PadHeat
import OAI.NumberTheory.Langlands.JointTensor
import OAI.NumberTheory.Langlands.EN.HeatOps

/-!
# Pads and structural identities

Pass the finite pad estimate, and several exact identities, to
compression limits.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open Langlands

open Langlands.EN Langlands.Lab _root_.Filter Topology

variable {ι B : Type} [Fintype ι] [AddCommGroup B] [Finite B]
variable {M : Lab finiteKit} {D : ALab finiteKit} {H : Geo finiteKit}
variable {w : ℝ} {m : Msg ι B M} {J : Mark ι B D} {T : ℝ} {x : State H D.lab}

lemma OK.tendsto_extract [ReadAPI] [RealAPI] (h : OK w m J T x) :
    Tendsto (fun t => extract T (Trial.input t m J T x)) (trials m J) (𝓝 (compress m J T x)) :=
  h.y.converges

variable [ReadAPI] [RealAPI] [RayAPI]


theorem padAPI : PadAPI where
  pad := by
    intro ι B _ _ _ M D H w m J T x h P f m' c err y
    let := h.good.split
    let := h.good.control
    have h' : OK w m' J T x := ⟨h.good, h.msg.pad P f, h.mark, h.caps⟩
    let X (t : Trial ι B M) := t.input m J T x
    let Y (t : Trial ι B M) := (t.pad m P f).input m' J T x
    have fin : ∃ᶠ t in trials m J, deficit T (Y t) ≤ deficit T (X t) ∧
        dist (heat (.snd ..) (extract T (Y t)) T) (extract T (X t) ⊗ₑ anchor H P T) ≤
          100 * √(T * deficit T (X t) + T * √(T * deficit T (X t) * rate H P)) := by
      apply ((trials_full_frequently h.msg h.mark).and_eventually
        (eventually_good zero_lt_one)).mono
      rintro t ⟨full, ht⟩
      let r p := t.roundG m.σ (f p)
      have hr p : r p ∈ t.stage.ground (t.msg m) := t.round_mem m _
      exact pad_heat (ht.valid.ready (t.mark_valid h.mark) h.caps full)
        ((ht.valid.pad _ r hr).ready (t.mark_valid h.mark) h.caps full)
        ⟨t.stage.a.q ∘ r, True.intro⟩ (ht.valid.tile_pad _ r hr _ _ _ _)
    have hp := Trial.tendsto_pad (J:=J) h.msg P f
    have d : dist (heat (.snd ..) y T) (compress m J T x ⊗ₑ anchor H P T) ≤ err := by
      have tc := h.calib.converges.const_mul T
      exact le_of_tendsto_of_tendsto_of_frequently
        ((tendsto_heat _ (h'.tendsto_extract.comp hp) tendsto_const_nhds).dist
          (h.tendsto_extract.tens tendsto_const_nhds))
        ((tc.add ((tc.mul_const _).sqrt.const_mul _)).sqrt.const_mul _)
        (fin.mono fun _ ht => ht.2)
    refine ⟨h', le_of_tendsto_of_tendsto_of_frequently (h'.calib.converges.comp hp)
      h.calib.converges (fin.mono fun _ ht => ht.1), d, ?_⟩
    have := (abs_entropy_sub (.snd ..) _ _).trans (mul_le_mul_of_nonneg_right d
      (Real.sqrt_nonneg _))
    rwa [entropy_heat _ _ h.nonneg, entropy_snd, lon_anchor, sub_neg_eq_add, sub_add_cancel] at this


omit [ReadAPI] [RealAPI] [RayAPI] [Finite B] in
private lemma input_pad_zero (P : Lab finiteKit) {s : Stage ι B} (hs : s.Valid m J) :
    s.input (m.pull (M' := M.prod P) Prod.fst) J T x =
      push (.assoc ..) (s.input m J T x ⊗ₑ 0) := by
  have e : m.pad P (fun _ => 0) = m.pull Prod.fst := by simp [Msg.pad, Msg.pull, Function.comp_def]
  rw [← e, ← tile_id_eq, tile_push, tile_tens]
  have hv := hs.tile_pad (T := T) (x := x) P (fun _ => 0)
    (fun _ => (s.ground m).zero_mem)
    (fun i : s.label (M.prod P) => i.1.1) (fun i => i.1.2) (fun i => i.2.1) (fun i => i.2.2)
  simp only [hs.covers.zero, add_zero] at hv
  exact hv


lemma structuralLaws (h : OK w m J T x) : StructuralLaws w m J T x where
  relabel e := by
    have h' : OK w (m.pull e.symm) J T x := ⟨h.good, h.msg.pull_gate _, h.mark, h.caps⟩
    have := trials_neBot h.msg h.mark
    have hp := Trial.tendsto_pull (m:=m) (J:=J) e.symm
    refine ⟨h', tendsto_nhds_unique (h'.tendsto_extract.comp hp) ?_,
      tendsto_nhds_unique (h'.calib.converges.comp hp) ?_⟩
    · apply (h.tendsto_extract.pushState e).congr'
      filter_upwards [eventually_good zero_lt_one] with t ht
      rw [← (joint_pull _ _ e).1]
      exact congrArg _ (ht.valid.input_pull e.symm).symm
    · apply h.calib.converges.congr'
      filter_upwards [eventually_good zero_lt_one] with t ht
      rw [← (joint_pull _ _ e).2]
      exact congrArg _ (ht.valid.input_pull e.symm).symm
  pad P := by
    intro m'
    have h' : OK w m' J T x :=
      ⟨h.good, h.msg.pull_unif _ FinLaw.map_unif_fst, h.mark, h.caps⟩
    have := trials_neBot h.msg h.mark
    have := h.good.split
    have hp := Trial.tendsto_pull (m:=m) (J:=J) (N:=M.prod P) Prod.fst
    refine ⟨h', tendsto_nhds_unique (h'.tendsto_extract.comp hp) ?_,
      tendsto_nhds_unique (h'.calib.converges.comp hp) ?_⟩
    · apply (h.tendsto_extract.tens tendsto_const_nhds).congr'
      filter_upwards [eventually_good zero_lt_one] with t ht
      rw [← (joint_append _ _ _).1]
      exact congrArg _ (input_pad_zero P ht.valid).symm
    · apply h.calib.converges.congr'
      filter_upwards [eventually_good zero_lt_one] with t ht
      rw [← (joint_append _ _ (0 : State H P)).2]
      exact congrArg _ (input_pad_zero P ht.valid).symm
  precision hv r := by
    have := h.good.control
    have h' := h.refines r hv
    have := trials_neBot h.msg hv
    refine ⟨h', h.y.precision hv r, tendsto_nhds_unique h'.calib.converges ?_⟩
    apply (h.calib.converges.mono_left (Trial.trials_refines r)).congr'
    filter_upwards [Trial.input_refines r hv h.caps] with t ht
    rw [ht]
  tags := by
    intro B' _ e m' J'
    let L : V ι ≃ₗ[ℝ] V ι := LinearEquiv.refl _ _
    let : Finite B' := Finite.of_surjective e e.surjective
    have h' : OK w m' J' T x := ⟨h.good, h.msg.push L e, h.mark.push L e, h.caps⟩
    refine ⟨h', ?_, ?_⟩
    · symm
      apply dist_le_zero.mp
      simpa using h.y.transport L e le_rfl (by norm_num) (NearId.refl _ le_rfl)
    have red : red m J T x = red m' J' T x := by
      apply dist_le_zero.mp
      simpa using h.r.transport L e le_rfl (by norm_num) (NearId.refl _ le_rfl)

    rcases eq_or_lt_of_le h.nonneg with ht|ht
    · rw [(h.calib.zero ht.symm).2.2, (h'.calib.zero ht.symm).2.2]
    have := h.mark.lattice
    have vol : volumeTerm m' J'.J = volumeTerm m J.J := by
      unfold volumeTerm
      have v : J'.J.vol = J.J.vol := by
        change (J.J.push L e).vol = _
        rw [IsML.vol_push]
        simp [L]
      rw [v]
      rfl
    have cs : calSq w m' J' T x = calSq w m J T x := by
      unfold calSq cal
      rw [vol]; rfl
    have cl : calLen w m' J' T x = calLen w m J T x := by
      unfold calLen backLen
      rw [vol]
    have r := h'.calib.reduced
    rw [cs, cl, ← red, h.calib.reduced] at r
    exact (mul_left_cancel₀ ht.ne' (add_left_cancel r)).symm


theorem structuralAPI : StructuralAPI where
  structural := structuralLaws
  pi := by
    intro I _ ι B _ _ _ M D m J H x w T good hT hn h z
    have := good.split
    have := good.control
    have hv := fun i => (h i).mark
    have hx := fun i => (h i).caps
    have ok : OK w (Msg.pi m) (Mark.pi J) T z :=
      ⟨good, Msg.Valid.pi (fun i => (h i).msg), Mark.Valid.pi hv,
        caps_tensPi (Parts.isAdd_fpi D) hT hx⟩
    have tpi := Trial.tendsto_pi (m:=m) (J:=J)
    have := fun i => trials_neBot (h i).msg (h i).mark
    have e := tendsto_eval_pi (fun i => trials (m i) (J i))
    have eg : ∀ᶠ t in Filter.pi (fun i => trials (m i) (J i)),
        ∀ i, (t i).Good (m i) (J i) 1 :=
      eventually_all.mpr fun i => (e i).eventually (eventually_good zero_lt_one)
    refine ⟨ok, tendsto_nhds_unique (ok.tendsto_extract.comp tpi) ?_,
      tendsto_nhds_unique (ok.calib.converges.comp tpi) ?_⟩
    · refine (tendsto_tensPi (.fpi M) (l := Filter.pi fun i => trials (m i) (J i))
        (x := fun t i => extract T ((t i).input (m i) (J i) T (x i)))
        (fun i => (h i).tendsto_extract.comp (e i))).congr' ?_
      filter_upwards [eg] with t ht
      dsimp only [Function.comp_apply, z]
      erw [Trial.input_pi ht hv hn hT hx, Stage.piParts, extract_pi]

    · apply (tendsto_finsetSum _ (fun i _ => (h i).calib.converges.comp (e i))).congr'
      filter_upwards [eg] with t ht
      dsimp only [Function.comp_apply, z]
      erw [Trial.input_pi ht hv hn hT hx, Stage.piParts, deficit_pi]

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
