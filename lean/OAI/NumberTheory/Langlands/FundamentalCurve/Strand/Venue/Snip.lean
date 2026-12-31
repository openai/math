module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Ledger.Rental

/-!
# Cutting down a gauge by a coherent quotient

If f reaches p, then to condition f towards q=p on some region and
zero elsewhere, tensor its gauge quotient with M. The error (fray)
is bounded in terms of that of f plus the integral mismatch between
the length score for M and q.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}


def Reaches (D : Venue L) (f : Gauge L.H) (p : L.Pt → ℝ) : Prop :=
  ∀ x, D.thread f x (p x) = p x

lemma Reaches.fray {f : Gauge L.H} {p : L.Pt → ℝ} (h : D.Reaches f p) :
    D.fray f p = f.mass - ∫ x, p x ∂eta L := by
  have : D.stitch f p = ∫ x, p x ∂eta L := integral_congr_ae (.of_forall h)
  rw [Venue.fray,this]
  ring

variable {A : L.H.Bundle} {M : L.H.C} {m : Mor A.obj M}

private lemma cut_gauge (e : m.Epic) (a : 0 < A.rank) (f : Gauge L.H) :
    ∃ g : Gauge L.H, g.B.rank = A.rank * f.B.rank ∧
      Nonempty (IsoA g.U.quot (M ⊗ₒ f.U.quot)) := by
  let p := (m ▷ₐ f.B.obj) ≫ₐ (M ◁ₐ f.U.proj)
  have h : p.Epic := ((L.H.rightExact_right _).map_epic e).seq (f.short M).epic
  let i := p.ker.short.epic.iso h p.ker.ker_proj
  have eq : (A.tensor f.B).rank = A.rank * f.B.rank := L.H.rank_tensor ..
  exact ⟨⟨_,_,eq.trans_gt (mul_pos a f.pos),IsTorsion.of_monic i.hom_monic⟩,eq,⟨i⟩⟩

lemma Ledger.snip [SlopeTensor B.R] {r} (P : D.Ledger r) (e : m.Epic) (a : 0 < A.rank)
    {p q : L.Pt → ℝ} (hp : InCone (eta L) p) (hq : InCone (eta L) q)
    (sel : ∀ x, q x = p x ∨ q x = 0)
    {f : Gauge L.H} (reach : D.Reaches f p) :
    ∃ g, D.fray g q ≤ D.fray f p +
      rollGap (eta L) (fun x => D.trace x M (p x) / A.rank) q := by
  obtain ⟨g,eq,⟨i⟩⟩ := cut_gauge e a f
  have mass : g.mass ≤ D.fareAt M p / A.rank + D.fray f p := by
    have h := le_of_abs_le (P.rental f e hp)
    rw [Gauge.mass,L.H.deg_iso i,eq,mul_comm,← div_div]
    change f.bill M / A.rank ≤ _
    rw [div_le_iff₀' a,mul_add,mul_div_cancel₀ _ a.ne']
    linarith
  use g
  suffices D.fareAt M p / A.rank + (∫ x, q x ∂eta L) - 2 * D.stitch g q ≤
      rollGap (eta L) (fun x => D.trace x M (p x) / A.rank) q by
    rw [fray]
    linarith
  have k := (P.trace_integrable M hp).div_const A.rank
  have t := P.thread_integrable g hq
  rw [fareAt,stitch, ← integral_div, ← integral_add' k hq.integrable, ← integral_const_mul,
    ← integral_sub (k.add hq.integrable) (t.const_mul 2)]
  refine integral_mono ((k.add hq.integrable).sub (t.const_mul 2)) (k.sub hq.integrable).abs ?_
  intro x
  simp only [Pi.add_apply]
  rcases sel x with h|h
  · rw [h]
    have b : D.trace x M (p x) / A.rank ≤ D.thread g x (p x) := by
      rw [thread,D.trace_iso _ i,eq,mul_comm, ← div_div]
      refine div_le_div_of_nonneg_right ?_ a.le
      simpa [reach x] using P.shallow (A := A) e x f (hp.nonneg x)
    linarith [neg_le_abs (D.trace x M (p x) / A.rank - p x)]
  · simpa [h,thread_zero] using le_abs_self (D.trace x M (p x) / A.rank)

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
