module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Crest
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Flag

/-! Recoverable profiles (L¹-closed monoid). -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}


structure Swatch (D : Venue L) (p : L.Pt → ℝ) : Prop where
  cone : InCone (eta L) p
  approx {ε : ℝ} : 0 < ε → ∃ f, D.fray f p < ε

variable [SlopeTensor B.R]

namespace Budgeted
variable {p q : L.Pt → ℝ} (P : D.Budgeted)

lemma swatch_zero (D : Venue L) : D.Swatch 0 :=
  ⟨.zero, fun h => ⟨_,(D.fray_nil).trans_lt h⟩⟩

include P

lemma swatch_add (h : D.Swatch p) (k : D.Swatch q) : D.Swatch (p + q) := by
  refine ⟨h.cone.add k.cone, ?_⟩
  intro ε hε
  obtain ⟨f,hf⟩ := h.approx (half_pos hε)
  obtain ⟨g,hg⟩ := k.approx (half_pos hε)
  exact ⟨_, (P.fray_product f g h.cone k.cone).trans_lt (by linarith)⟩

lemma swatch_close (hp : InCone (eta L) p)
    (h : ∀ ε, 0 < ε → ∃ q, D.Swatch q ∧ rollGap (eta L) p q < ε) :
    D.Swatch p := by
  refine ⟨hp, ?_⟩
  intro ε hε
  obtain ⟨q,hq,d⟩ := h _ (half_pos hε)
  obtain ⟨f,hf⟩ := hq.approx (half_pos hε)
  exact ⟨_, (P.fray_lip f hp hq.cone).trans_lt (by linarith)⟩

lemma fray_nsmul (hp : InCone (eta L) p) (f) (n : ℕ) :
    ∃ g, D.fray g (n • p) ≤ n * D.fray f p := by
  induction n with
  | zero =>
    simp only [zero_smul, Nat.cast_zero, zero_mul]
    exact ⟨_,D.fray_nil.le⟩
  | succ n ih =>
    obtain ⟨g,hg⟩ := ih
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    have k : InCone (eta L) (n • p) := by simpa only [Nat.cast_smul_eq_nsmul] using hp.smul (Nat.cast_nonneg n)
    exact ⟨_, (P.fray_product g f k hp).trans (add_le_add hg le_rfl)⟩

lemma swatch_union {U V : Set L.Pt} {t} (h : D.Swatch (flag U t)) (k : D.Swatch (flag V t))
    (d : Disjoint U V) : D.Swatch (flag (U ∪ V) t) := by
  rw [flag,indicator_union_of_disjoint d]
  exact P.swatch_add h k

open Filter _root_.Topology in
lemma sequence (h : D.Swatch p) : ∃ f, D.Represents f p := by
  obtain ⟨a,_,ha,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose f hf using fun n => h.approx (ha n)
  exact ⟨f,P.rep h.cone (squeeze_zero (fun _ => P.fray_nonneg _ h.cone)
    (fun n => (hf n).le) lim)⟩

end Budgeted
end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
