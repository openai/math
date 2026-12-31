module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene.ScenePack
public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene.RecordSize
public import OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin
public import OAI.NumberTheory.Langlands.Prelim
import OAI.NumberTheory.Langlands.Profile.Pull

/-! No separated braid loss over a wandering point, at scalar level. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene
open ArithmeticIntersections Arith

variable {B : Base} [B.R.NeutralTensor] {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {L : ℝ} {t : Tape B.P L}
    {l : t.Label G} {m : PrimeMotion B.P G}

@[expose] def Roving (l : t.Label G) (m : PrimeMotion B.P G) (x : m.Pt) : Prop :=
  ∀ ⦃w : ℝ⦄ ⦃A C⦄, l.BraidOK w 0 A C → Disjoint (tsupport A) (tsupport C) → 0 < A.mass →
    ∀ n : (t.T w).Neutral,
      Langlands.gap (m.D.wsp x (X := n.inN) (l.kernel w C)) (m.D.wsp x (X := n.inN) (l.kernel w A)) =
        t.mult * A.mass

open ScalarArtin

variable [Subsingleton G] (h : OrbitScene l m) (p : B.Prelim)
    (level : (B.artin F).IsLevel) (law : (B.artin F).ContactLaw)
include h p level law

private lemma vanishes {d : Profile G} (hd : d.ContactTest) :
    residual B.compact (m.contactIdeal d).quot = 0 := by
  let d' := d.pull (1 : F.G →ₜ* G)
  let f := TimeGroup.map (1 : F.G →ₜ* G)
  have hd' : d'.ContactTest := by
    refine ⟨hd.1.comp f.continuous, ?_⟩
    have sub : tsupport d' ⊆ f ⁻¹' tsupport d :=
      closure_minimal (fun _ hz => subset_tsupport d hz)
        ((isClosed_tsupport _).preimage f.continuous)
    exact fun hz => (show f 1 ∉ tsupport d by rw [map_one]; exact hd.2) (sub hz)
  have e : (d : TimeGroup G → ℝ) = d' ∘ TimeGroup.map proj := by
    funext z
    change d z = d (f _)
    exact congrArg d (Prod.ext rfl (Subsingleton.elim ..))
  rw [e, h.contact.project level surjective_proj (transition m) (law.cone hd')
    (image_eq_zero_of_notMem_tsupport hd'.2)]
  exact p.exhausts F (law.cone hd')

theorem roving [SlopeTensor B.R] [TotalOnKit B.R] [EvalPointKit B.R]
    [CompactSpace m.Spec]
    {x : m.Pt}
    (miss : ∀ (i : Option Nat.Primes) (e : (B.compact i).Eval) (z : TimeGroup G),
      m.D.restrictSpec e.point ≠ (z • x).toPoint) :
    Roving l m x := by
  intro w A C ok hd hp n
  obtain ⟨g,-,r⟩ := h.gauge ok hp
  have eq := h.record_size ok (r.realize h.spec.toWspLaws) (isBoundedSize_residual p.coprime)
  have zero : residual B.compact (m.contactIdeal (A.interaction C)).quot = 0 :=
    vanishes h p level law (d := A.crossing C) (crossing_test hd)
  have eq := eq.trans ((congrArg (t.mult * ·) zero).trans (mul_zero _))
  have van : x g.U.quot = 0 := by
    by_contra hn
    obtain ⟨i,e,z,hz⟩ := h.hits p.coprime (x := x) (M := g.U.quot) eq ((x.toPoint.nonneg _).lt_of_ne' hn)
    exact miss i e z hz
  refine (r.wsp_gap h.spec.toWspLaws x).trans ?_
  rw [van, sub_zero, h.rank ok.width.2.1.le]
  exact sub_sub_cancel _ _

end OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene
