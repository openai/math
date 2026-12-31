module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelAPI
public import OAI.NumberTheory.Langlands.ArithLimBalance
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.TensorSbBasic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Proof of recovery rules for cuts
-/

public section

namespace OAI.NumberTheory.Langlands.UFrame

open Filter

variable {I : Type*} {U : UFrame I} {f g : I → EReal} {x y : EReal}

theorem Balances.mul (hf : U.Balances f x) (hg : U.Balances g y) :
    U.Balances (fun i => f i * g i) (x * y) := by
  rw [← EReal.coe_toReal hf.ne_top hf.ne_bot, ← EReal.coe_toReal hg.ne_top hg.ne_bot,
    ← EReal.coe_mul]
  refine ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, ?_⟩
  rw [EReal.coe_mul, EReal.coe_toReal hf.ne_top hf.ne_bot, EReal.coe_toReal hg.ne_top hg.ne_bot]
  exact (EReal.continuousAt_mul (p := (x,y)) (.inr hg.ne_bot) (.inr hg.ne_top)
    (.inl hf.ne_bot) (.inl hf.ne_top)).tendsto.comp (hf.tendsto.prodMk_nhds hg.tendsto)

end OAI.NumberTheory.Langlands.UFrame

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
variable {p : Passage U R S}
variable {A C E G : ∀ i, (R i).Bundle} {B D F H : S.Bundle}
variable {b : Bridge p A B} {d : Bridge p C D}
variable {e : Bridge p E F} {j : Bridge p G H}

namespace Bridge

variable {X : ∀ i, (A i).Cut} {Y : B.Cut} {X' : ∀ i, (C i).Cut} {Y' : D.Cut}

theorem Cut.under (h : b.Cut X Y) :
    U.Under (fun i => (A i).d (X i)) (B.d Y) := by
  let f := fun i => (A i).d (X i)
  have ht : Tendsto f U.f (𝓝 (limUnder U.f f)) := (U.ultra.map f).le_nhds_lim
  exact ⟨B.d_ne_top _, _, h.upper ht, ht⟩

private theorem eventual_rational (h : b.Recover X Y) :
    ∀ᶠ i in U.f, (A i).Rational (X i) :=
  h.balances.eventually_ne_bot.mono fun _ hi => Bundle.d_ne_bot.mp hi

theorem Recover.tensor (h : b.Recover X Y) (h' : d.Recover X' Y') :
    (b.tensor d).Recover (fun i => (X i).tensor (X' i)) (Y.tensor Y') := by
  refine (h.cut.tensor h'.cut).recover_of_balances ?_
  rw [Bundle.d_tensor h.rat h'.rat]
  exact ((h.balances.mul (.coe h'.cut.tendsto_rk)).add
    (h'.balances.mul (.coe h.cut.tendsto_rk))).congr <| by
      filter_upwards [eventual_rational h, eventual_rational h'] with i hi hi'
      exact (Bundle.d_tensor hi hi').symm

private theorem top (b : Bridge p A B) : b.Recover (fun _ => ⊤) ⊤ := by
  apply b.Cut_top.recover_of_balances
  simp only [Bundle.d_top]
  exact .coe b.tendsto_deg

theorem Cut.right (h : b.Cut X Y) (d : Bridge p C D) :
    (b.tensor d).Cut (fun i => (tRight (C i).gen).sub (X i)) ((tRight D.gen).sub Y) := by
  simpa only [Sb.tensor_top] using h.tensor d.Cut_top

theorem Cut.left (h : b.Cut X Y) (d : Bridge p C D) :
    (d.tensor b).Cut (fun i => (tLeft (C i).gen).sub (X i)) ((tLeft D.gen).sub Y) := by
  simpa only [Sb.top_tensor] using d.Cut_top.tensor h

/-- Recover a push by integral isomorphisms matching as generic arrows. -/
theorem Recover.iso (h : b.Recover X Y) (d : Bridge p C D)
    (f : ∀ i, IsoA (A i).obj (C i).obj) (g : IsoA B.obj D.obj)
    (hf : b.GenMor d (fun i => (A i).map (C i) (f i).hom) (B.map D g.hom)) :
    d.Recover (fun i => ((A i).map (C i) (f i).hom).push (X i)) ((B.map D g.hom).push Y) := by
  apply (hf.push h.cut).recover_of_balances
  simp only [Bundle.d_map_iso]
  exact h.balances

end Bridge

theorem RecoverRules.proof : RecoverRules p where
  eventual := Bridge.eventual_rational
  congr h _ e :=
    ⟨h.cut.congr e, h.rat, h.degree.congr' <| e.mono fun _ hi => congrArg _ hi⟩
  recover_top := Bridge.top
  recover_bot b := by
    apply b.Cut_bot.recover_of_balances
    simp only [Bundle.d_bot]
    exact ⟨by simp, by simp, tendsto_const_nhds⟩
  prod h h' := by
    apply (h.cut.prod h'.cut).recover_of_balances
    simp only [Bundle.d_prod]
    exact h.balances.add h'.balances
  right h b' := by simpa only [Sb.tensor_top] using h.tensor (Bridge.top b')
  left h b' := by simpa only [Sb.top_tensor] using (Bridge.top b').tensor h
  lattice {A _ _ X _ X'} _ h h' he := by
    have hi := h.cut.inf h'.cut
    have hs := h.cut.sup h'.cut
    have both := (hi.under.add hs.under).match_lower (h.balances.add h'.balances)
      (.of_forall fun i => (A i).d_add_d_le (X i) (X' i) |>.trans (add_comm ..).le) he.le
    obtain ⟨bi,bs⟩ := hi.under.split hs.under both
    exact ⟨hi.recover_of_balances bi, hs.recover_of_balances bs⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
