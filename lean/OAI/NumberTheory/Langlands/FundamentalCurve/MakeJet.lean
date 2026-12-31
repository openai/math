module

public import OAI.NumberTheory.Langlands.FundamentalCurve.DescendGrade
public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Constructing the jet functor via a wire morphism
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Jet
open scoped Ac

section
variable {C D E : Ac.{0}} [Abel D] [Abel E] [Measured D] [Measured E]

/-- Construct a predicate morphism from pull, meet and scaling of lengths. -/
def viaScale (F : AF C D) (G : AF C E) (r : ℝ)
    (φ : ∀ {X}, Sb (F X) → Sb (G X))
    (scale : ∀ ⦃X⦄ (p : Sb (F X)), rk (φ p) = r * rk p)
    (meet : ∀ ⦃X⦄ (p q : Sb (F X)), φ (p ⊓ q) = φ p ⊓ φ q)
    (pull : ∀ ⦃X Y⦄ (f : Mor X Y) (p), φ ((F.map f).pull p) = (G.map f).pull (φ p)) :
    F.pp.Hom G.pp := by
  have mono {X} : Monotone (φ (X := X)) := by
    intro a b h
    rw [← inf_eq_left, ← meet, inf_eq_left.mpr h]
  have bot (X) : φ (⊥ : Sb (F X)) = ⊥ := by
    symm
    apply eq_of_le_of_rk_ge bot_le
    rw [scale, Sb.rk_bot, Sb.rk_bot, mul_zero]
  refine ⟨φ, ?_, bot _, ?_, fun p q => meet p q, ?_, fun f p => pull f p⟩
  · intro X
    simpa only [AF.map_zero, Mor.zero_pull] using pull (0 : Mor X X) ⊥

  · intro X p q
    change Sb (F X) at p q
    change φ (p ⊔ q) = φ p ⊔ φ q
    symm
    apply eq_of_le_of_rk_ge (sup_le (mono le_sup_left) (mono le_sup_right))
    have h := gap_eq (φ p) (φ q)
    rw [gap, ← meet, scale, scale, scale] at h
    have k := gap_eq p q
    unfold gap at k
    apply le_of_eq
    rw [scale]
    linear_combination h - r * k
  · intro X Y f p
    change Sb (F X) at p
    change φ ((F.map f).push p) = (G.map f).push (φ p)
    symm
    apply eq_of_le_of_rk_ge
    · rw [Mor.push_le_iff, ← pull]
      exact mono (Mor.push_le_iff.mp le_rfl)
    · have k (A : Ac.{0}) [Abel A] [Measured A] {X Y : A} (f : Mor X Y) (p) :
            rk (f.push p) = rk p - rk (p ⊓ f.ker) :=
        eq_sub_of_add_eq ((len A).sb_push_add f p)
      have e := pull f ⊥
      rw [Mor.pull_bot, bot, Mor.pull_bot] at e
      apply le_of_eq
      rw [scale, k, k, ← e, ← meet, scale, scale, mul_sub]
end

namespace SlotEstimates
open HStage

variable {R : Arith} [R.NeutralTensor] {W : WireClass R} {S T : HStage R W}
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G}
variable [R.Coherent] {s : Sample P G} (h : SlotEstimates l s)

omit [R.Coherent] in
private theorem coeff_map (D : T.H.Bundle) {X Y} (f : Mor X Y) :
    ((T.coeff D).seq T.H.gen).map f =
      ((T.F.bundle X).map (T.F.bundle Y) (T.H.obj.map (T.F.map f))) ▷ₐ D.gen := by
  rw [← D.map_aid, ← Bundle.map_tensor]
  rfl

include h

theorem makeJet (sec : (jetSource l).SectionLaws s) (hw : W.HasTape t)
    {c d} (hs : S.Horizontal s c) (ht : T.Valid d) (le : c ≤ d)
    (st : T.HasSlots l) [BasedLiftAPI c] [BasedTestAPI]
    {w a b} (ok : (T.slots l).GOK w a b) :
    S.HasJet T l s w a b := by
  have am := T.gok_ambient l ok
  let D := (T.slots l).grade w a b
  let r := t.mult * (b.mass - a.mass)
  let e := t.mult * (b.moment - a.moment)
  let i := S.realize.frame
  let j (X) := (T.realize.frame X).tensor (st.plate ok)
  have inj (X) := ((j X).isometry T.realize.rank_eq).injective
  have core {X} (p) : s.Core (W.ofN X) ((i X).cut p) := hs.core p
  have ex {X} (p : (S.F.bundle X).Cut) :
      ∃ q, (j X).cut q = l.gradeJet s w a b (W.ofN X) ((i X).cut p) :=
    h.descend sec hw st ht.coherent ok (core p)

  choose k hk using @ex
  have scale {X} (p : (S.F.bundle X).Cut) : rk (k p) = r * rk p := by
    rw [← (j X).rank T.realize.rank_eq, hk, h.grade_rank am (core p),
      (i X).rank S.realize.rank_eq]
  have meet {X} (p q : (S.F.bundle X).Cut) : k (p ⊓ q) = k p ⊓ k q := by
    apply inj X
    rw [hk, (j X).cut_inf, hk, hk, (i X).cut_inf]
    exact h.grade_inf am (core p) (core q)
      (by rw [← (i X).cut_inf]; exact core _)
  have pull {X Y} (f : Mor X Y) (p) :
      k ((((S.F.toAF.seq S.H.gen).map f).pull p)) =
        (((T.coeff D).seq T.H.gen).map f).pull (k p) := by
    rw [coeff_map]
    let g := R.obj.map (W.incl.map f)
    have hor : (i X).cut (((S.F.toAF.seq S.H.gen).map f).pull p) =
        ((W.ofN X).map (W.ofN Y) g).pull ((i Y).cut p) :=
      (S.realize.frame_arrow f).pull p
    apply inj X
    have rt := (T.realize.frame_arrow f).rpull (st.plate ok) (k p)
    refine Eq.trans ?_ rt.symm
    change _ = Mor.pull _ ((j Y).cut (k p))
    rw [hk, hk, hor]
    exact h.grade_pull am (core p) ⟨g,rfl⟩
      (by rw [← hor]; exact core _)

  let φ := viaScale (S.F.toAF.seq S.H.gen) ((T.coeff D).seq T.H.gen) r k
    @scale @meet @pull
  have aff : CutAffine S.F.toAF (T.coeff D) φ e D.deg := by
    intro X p hp
    have hd : (W.ofN X).d ((i X).cut p) = (S.F.bundle X).d p :=
      (i X).degree (hs.cutExact _) p
    have cy : s.Code (W.ofN X) ((i X).cut p) :=
      ⟨core p, Bundle.d_ne_bot.mp (by rwa [hd])⟩
    let B := (W.ofN X).tensor (l.slots.grade w a b)
    let v := l.gradeJet s w a b (W.ofN X) ((i X).cut p)
    have hn : (B.d v).toReal = e * ((S.F.bundle X).d p).toReal + D.deg * rk p := by
      have deg : (l.slots.grade w a b).deg = D.deg :=
        (R.deg_iso (st.plate ok).i).symm.trans (T.realize.deg_eq _)
      have t := h.grade_d am cy
      rw [deg, hd, (i X).rank S.realize.rank_eq] at t
      exact t.trans ((add_comm ..).trans (congrArg (_ + ·) (mul_comm ..)))
    refine ((j X).degree (ht.cutExact _) (k p)).symm.trans ?_
    rw [hk]
    change B.d v = _
    exact (EReal.coe_toReal (B.d_ne_top v)
      (Bundle.d_ne_bot.mpr (h.grade_rat am cy))).symm.trans (congrArg _ hn)

  obtain ⟨m,mc,ma⟩ := BasedLiftAPI.additive _ _ _ hs.generates
    (fun hc => ht.complete (le_antisymm (by simp) (hc ▸ le))) aff
  let cmp : S.CoeffComp T D m.toAddMap := ⟨fun X => (m.iso.app X).hom, m.iso.natural⟩
  apply hasJet_of_valid (j := m.toAddMap) (c := cmp)
  refine ⟨fun X => (m.iso.app X).hom_isIso, ?_, ma, ?_⟩
  · exact BasedTestAPI.scales_rank m hs.generates.generic (by
      intro X p
      rw [mc p]
      exact scale p)
  · intro X p
    change (j X).cut (m.cut p) = _
    rw [mc p]
    exact hk p

end SlotEstimates

end OAI.NumberTheory.Langlands.FundamentalCurve
