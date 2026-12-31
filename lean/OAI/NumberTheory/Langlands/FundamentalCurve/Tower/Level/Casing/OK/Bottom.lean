module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Casing.OK.Range
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Badge
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ED.IsScore.ScoreOps
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-!
# Low split comparisons
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Casing.OK

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level}
open ED
variable [Division]
variable {d : Type} [Fintype d]
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
variable {c : L.Casing l d} {w : ℝ} {f g : Profile q.G} {W : Width d}
variable (h : c.OK)
include h

variable [SetupPricesAPI] [L.Outlook]

lemma thick (hw : 0 < c.eff w W) (hf : l.Badge f) (e : f.mass ≤ c.eff w W) :
    (c.horn w f W).Thick := by
  rcases e.lt_or_eq with e|e
  · exact (h.epic hw hf.ok e).thick
  intro u hu
  have hs : max u 0 < f.mass :=
    max_lt (hu.trans_eq (h.rank hf.ok W)) (hw.trans_eq e.symm)
  obtain ⟨a,ha,hm⟩ := exists_between hs
  obtain ⟨g,hg,le,eg⟩ := hf.slice h.setup (max_lt_iff.mp ha).2 hm.le
  obtain ⟨k,hk⟩ := h.has hw hf.ok hg.ok le
  refine ⟨_,k,(max_lt_iff.mp ha).1.trans_eq ((h.rank hg.ok W).trans eg).symm,?_⟩
  simp only [Lip.oa, ← AF.map_seq, hk]
  exact h.epic hw hg.ok (eg.trans_lt (hm.trans_eq e))

variable [ResolutionAPI false]

public lemma inscribes (hw : 0 < c.eff w W) (hf : l.Badge f) (e : f.mass ≤ c.eff w W)
    (b : Bobbin L (c.F W).label (c.eff w W) (c.wire w W)) :
    b.Inscribes f (c.horn w f W) := by
  let := h.setup.arith
  exact ⟨e,h.thick hw hf e,h.index hw hf.ok b⟩

variable [T.Valid] [SecondCountableTopology T.K] [L.BenchKit] [L.MillLaws]

public lemma low (hf : l.Badge f) (hg : l.Badge g) (hp : 0 < f.mass)
    {U : Pattern (TimeGroup q.G)} (hu : U.IsProfile) (cp : Contact.Caps f g U.toProfile)
    (e : w = f.mass + g.mass) {u} (lt : u < f.mass) :
    ∃ W ∈ c.F.domain f.mass, Width.Positive (-W) ∧
      (c.horn w g W).Low (c.horn w f W) (U.pull (projOfLE h.le)) (windowClaim h.le f g) u := by
  have v := h.valid.score
  have z := v.zero_mem (sub_pos.mpr (max_lt lt hp))
  obtain ⟨W,d,p⟩ := (v.upper ⟨_,z⟩).down z
  rw [zero_sub] at p
  change 0 < f.mass - _ + c.F.shift W at d
  obtain ⟨a,d⟩ := max_lt_iff.mp (show max u 0 < f.mass + c.F.shift W by linarith)
  have s := v.nonneg p.nonneg
  rw [v.neg] at s
  obtain ⟨k,hk,le,ek⟩ := hf.slice h.setup d (by linarith)
  have e' : c.eff w W = k.mass + g.mass := by unfold eff; rw [e,ek]; ring
  have big := g.mass_nonneg
  have eg : g.mass < c.eff w W := by linarith
  have hw := big.trans_lt eg
  have b := h.bobbin hw hg.ok
  refine ⟨W,d,p,Bobbin.low (h.inscribes hw hk (by linarith) b)
    (h.inscribes hw hg eg.le b) (h.epic hw hg.ok eg) (h.has hw hf.ok hk.ok le)
    hu ?_ e' le (a.trans_eq ek.symm)⟩
  intro x i hx hi
  refine le_trans ?_ (cp _ _ (hx.trans_le (le x)) hi)
  exact mul_le_mul_of_nonneg_left (add_le_add (le x) le_rfl) x.scale_pos.le

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Casing.OK
