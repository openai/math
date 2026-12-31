module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Raking.Enamel
public import OAI.NumberTheory.Langlands.GaloisReciprocity.RakeAPI.Rake
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mix.SpModel

/-! # Assembling the rake theorem -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Raking

open ArithmeticIntersections Arith Place.Eval

-- Instance search for the lattice on chamber cuts needs to unfold the chamber definition.
set_option backward.isDefEq.respectTransparency.types false

variable [RankQuotients.{0}]

section

variable {R : Arith} {v : R.Place} (s : Specialization v)
    (C : R.Bundle) (x y : C.Cut)
    (h : ∀ (q : v.Eval) a b, q.specCut s a b C x ⊓ q.specCut s a b C y = ⊥)

include h

private theorem generic [EvalRank] [s.Good] : x ⊓ y = ⊥ := by
  obtain ⟨q⟩ := (inferInstance : Nonempty v.Eval)
  have hm := q.specCut_mono s 0 1 C
  have he := le_bot_iff.mp ((le_inf (hm inf_le_left) (hm inf_le_right)).trans (h q 0 1).le)
  have hr := q.rk_specCut s 0 1 C (x ⊓ y)
  rw [he, RankPP.rk_bot] at hr
  symm
  apply eq_of_le_of_rk_ge bot_le
  rw [Sb.rk_bot]
  simpa [width] using hr.ge

private theorem special (a b : ℝ) :
    s.sp a b C x ⊓ s.sp a b C y = ⊥ := by
  symm
  apply Mix.eq_local (v.isLocal_reduce ..) bot_le
  intro q
  change q.redLen a b (⊥ : (v.redPP a b).pred C) =
    q.redLen a b (s.ppSp a b (X := C) x ⊓ s.ppSp a b (X := C) y)
  rw [← (q.Q a b).len_app, ← (q.Q a b).len_app,
    RawPP.Hom.app_bot, RawPP.Hom.app_inf]
  exact congrArg _ (h q a b).symm

end

open FundamentalCurve

variable [EvalRank]
    {B : Base} {T : Tower B} {c : Backdrop T} {A : T.Atlas} [A.Valid]
    {d e : ℝ} {M : (c.seat A).Seam d e}

/-- Transversality can be checked in window chambers. -/
private theorem transverse {U : ((A.tape.T d).tensor (A.tape.T e)).Cut}
    (h : ∀ (p : Nat.Primes) [(B.compact (some p)).canSpec.Good]
      (q : (B.compact (some p)).Eval) (a b : ℝ),
      let S := q.specCut (B.compact (some p)).canSpec a b ((A.tape.T d).tensor (A.tape.T e))
      S M.D ⊓ S U = ⊥) :
    M.Transverse U := by
  have (p : Nat.Primes) : (B.compact (some p)).canSpec.Good :=
    A.tapeValid.places.spec (show p ∈ A.tape.uses by rw [A.uses]; trivial)
  constructor
  · exact generic _ _ _ _ (h default)
  · intro p _ a b
    exact special _ _ _ _ (h p) a b

variable [LevelSourceAPI] [HaveContact] [ChamberGrade] [RedSpTensor]
    [B.Valid] [T.Valid] [A.Unit]

theorem Fit.big (hf : Fit M) : M.Transverse (Sb.tensor ⊤ M.N) := by
  rw [Seat.Seam.N, seat_slot]
  obtain ⟨H, J, ht, hm, hj, he⟩ := hf.right
  apply transverse
  intro p hg q a b S
  obtain ⟨l, hl, h⟩ := enamel A q a b (hf.e_pos.le.trans hf.le) hf.e_pos.le
  refine h.flip.rake (S M.D) _ H J ?_ hj he (fun z => ?_)
  · rw [Profile.mass_pull _ _ c.q.proj_surjective, hf.mass, hm, sub_add_cancel]
  · rw [sup_comm, ← spec_cross]
    exact q.specCut_mono _ _ _ _ (ht z)

theorem Fit.small (hf : Fit M) (F : Profile c.sky.G) (hF : F.mass = d - e) :
    M.Transverse ((M.multiplier F).tensor ⊤) := by
  rw [Seat.Seam.multiplier, seat_slot]
  obtain ⟨H, J, ht, hm, hj, he⟩ := hf.left
  apply transverse
  intro p hg q a b S
  obtain ⟨l, hl, h⟩ := enamel A q a b (hf.e_pos.le.trans hf.le) hf.e_pos.le
  refine h.rake (S M.D) _ H J ?_ hj he (fun z => ?_)
  · rw [Profile.mass_pull _ _ c.q.proj_surjective, Profile.mass_add, hF, hf.mass, hm]
    ring
  · rw [← spec_cross]
    exact q.specCut_mono _ _ _ _ (ht z)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Raking

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections Arith FundamentalCurve Raking

theorem RakeAPI.template [LevelSourceAPI] [HaveContact] [RankQuotients.{0}]
    [ChamberGrade] [RedSpTensor] [EvalRank] :
    RakeAPI where
  rake _ _ _ _ _ _ _ he le M pos mass reg clear f hf hμ hν hr := by
    have h := fit he le pos mass hf hμ hν hr
    exact ⟨pos, mass, reg, clear, h.big, h.small, h.controls⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
