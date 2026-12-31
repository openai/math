module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Film
public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.PorticoGap
public import OAI.NumberTheory.Langlands.Fr.FramedAPI
import OAI.NumberTheory.Langlands.Fr.Deep
import OAI.NumberTheory.Langlands.Fr.Height
import OAI.NumberTheory.Langlands.Witt.BracketTheory
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Column
import OAI.ArithmeticGeometry.Langlands.DirectedLengthGap

/-!
# Framed rails

Under a common framed upper, through-precision comparisons with respect to
its own rational-bracket sink submodules are read off the framed spans.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

open ArithmeticGeometry.Langlands

open Fr Matrix _root_.OAI.NumberTheory.Langlands.Witt Rates Digit

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {x y z : Fr p ι} {q : ℚ} {d : ℝ}

local notation "K" => Tilt p (Cp p)
local notation "R" => FrameC p
local notation "A" => AinfC p

-- As in Fr.Long
lemma box_dvd (hq : 0 ≤ q) (b : A) :
    b ∈ Witt.bracket p K q ↔ boxBracket p q ∣ b := by
  have e : ‖(boxTilt p q).val‖ = pRad p q := by rw [boxTilt_val p hq, Tilt.norm_scale]
  have hn : (boxTilt p q).val ≠ 0 := norm_pos_iff.mp (by rw [e]; exact pRad_pos _ _)
  rw [boxBracket_eq, mem_bracket_iff_dvd_of_scaled (boxTilt p q) e]
  exact ⟨_, mul_inv_cancel₀ hn, by rw [Depth, norm_inv, e, pRad_neg]⟩

lemma sink_columns (x : Fr p ι) (hq : 0 ≤ q) :
    sink q (columnsOf x) = columnsOf x ⊓ deep p ι (q * logP p) := by
  apply le_antisymm
  · refine le_inf (sink_le _ _) ?_
    intro v hv
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := mem_sink.mp hv
    rw [← map_smul, cols_deep, mul_div_cancel_right₀ _ (logP_pos p).ne']
    exact fun i => (box_dvd hq _).mpr ⟨a i, rfl⟩
  rintro _ ⟨⟨a, rfl⟩, ha⟩
  change _ ∈ deep .. at ha
  rw [cols_deep, mul_div_cancel_right₀ _ (logP_pos p).ne'] at ha
  choose b hb using fun i => (box_dvd hq _).mp (ha i)
  refine mem_sink.mpr ⟨_, ⟨b, rfl⟩, ?_⟩
  rw [← map_smul]
  exact congrArg _ (funext fun i => (hb i).symm)

lemma bracket_cancel (x : Fr p ι) (q : ℚ) {u v} (hu : u ∈ columnsOf x) (hv : v ∈ columnsOf x)
    (e : boxBracket p q • u = boxBracket p q • v) : u = v := by
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨b, rfl⟩ := hv
  rw [← map_smul, ← map_smul] at e
  have he := cols_inj x e
  exact congrArg _ (funext fun i => mul_left_cancel₀ (boxBracket_ne_zero p q) (congrFun he i))

lemma opaque_columns (h : columnsOf x ≤ columnsOf y) :
    OpaqueTo (columnsOf y) (columnsOf x) := by
  intro u q hu hx
  rcases le_total q 0 with hq|hq
  · rwa [boxBracket_nonpos p hq, one_smul] at hx
  have hm : boxBracket p q • u ∈ sink q (columnsOf y) := mem_sink.mpr ⟨_, hu, rfl⟩
  rw [sink_columns _ hq] at hm
  have hs : boxBracket p q • u ∈ sink q (columnsOf x) := by
    rw [sink_columns _ hq]
    exact ⟨hx, hm.2⟩
  obtain ⟨v, hv, e⟩ := mem_sink.mp hs
  rwa [← bracket_cancel y q (h hv) hu e]

lemma socket (h : columnsOf x ≤ columnsOf y) (hq : 0 ≤ q) :
    columnsOf x ⊔ sink q (columnsOf y) =
      columnsOf y ⊓ span (q * logP p) x := by
  rw [sink_columns _ hq, sup_comm, inf_sup_assoc_of_le _ h, sup_comm]; rfl

lemma subAt (h : columnsOf x ≤ columnsOf y) (d : ℝ) : SubAt d x y :=
  span_le.mp (sup_le_sup h le_rfl)

lemma Like.match_columns (h : Like d x y) (hx : columnsOf x ≤ columnsOf z)
    (hy : columnsOf y ≤ columnsOf z) {s w : ℝ}
    (hs : 0 < s) (hd : 0 ≤ d) (hw : w ≤ s * d) :
    Match s w (columnsOf z) (columnsOf x) (columnsOf y) := by
  intro q hq hq'
  have le : q * logP p ≤ d := by
    rcases hq' with rfl|hq'
    · simpa using hd
    · exact le_of_mul_le_mul_right (by rw [mul_comm, mul_comm d]; exact hq'.le.trans hw) hs
  have ht := h.mono le
  rw [socket hx hq, socket hy hq, ht.1.span.antisymm ht.2.span]

variable [DegreeAPI p] [SpanAPI p]

omit [SpanAPI p] in
lemma Like.degree (h : Like d x y) (hd : 0 < d) : deg x = deg y :=
  le_antisymm (h.2.deg_le hd) (h.1.deg_le hd)

omit [DegreeAPI p] [SpanAPI p] in
lemma out_columns (h : columnsOf x ≤ columnsOf y) (hq : 0 ≤ q) :
    boxOut p (columnsOf y) (columnsOf x ⊔ sink q (columnsOf y)) =
      boxOut p (span (q * logP p) y) (span (q * logP p) x) := by
  rw [socket h hq, boxOut_inf_right]
  refine le_antisymm (boxOut_mono le_sup_left le_rfl) ?_
  exact boxOut_mono_left (sup_le le_sup_left (le_trans deep_le_span le_sup_right))

lemma rail_columns (h : columnsOf x ≤ columnsOf y) :
    Rail (columnsOf y) (columnsOf x) ((deg x : ℝ) - deg y) := by
  refine ⟨h, fun {u} => opaque_columns h u, ?_, ?_⟩
  · intro q
    rcases le_total 0 q with hq|hq
    · have hd : 0 ≤ q * logP p := mul_nonneg (by positivity) (logP_pos p).le
      rw [out_columns h hq, boxOut_span hd (subAt h _)]
      exact ENNReal.ofReal_ne_top
    simp [sink, boxBracket_nonpos p hq, sup_eq_right.mpr h]
  intro q hq
  have hd : 0 ≤ q * logP p := mul_nonneg (by positivity) (logP_pos p).le
  rw [boxGap, out_columns h hq]
  exact boxGap_span hd (subAt h _)

lemma gallery_degree {r : ℕ} (a : Gallery (columnsOf x) (columnsOf y) r) :
    (deg y : ℝ) = deg x + (r : ℝ) := by
  have h := rail_columns a.le
  have k := a.rail le_rfl (opaque_columns le_rfl) h
  have e := k.gap (q := 1) (by norm_num)
  rw [boxGap, boxOut_zero le_sup_left, Rat.cast_one, one_mul, ENNReal.toReal_zero] at e
  have := (mul_eq_zero.mp e.symm).resolve_left (logP_pos p).ne'
  linarith

end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree
