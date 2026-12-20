module

public import OAI.NumberTheory.ShaAV.MX.Draw
public import OAI.NumberTheory.ShaAV.MX.RI.Kit
public import OAI.NumberTheory.ShaAV.MX.Assembly.Price
import OAI.NumberTheory.ShaAV.MX.Eval.CostAux

/-!
# Obtaining the interpolation data
-/

public section

namespace SAV.MX

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Jets.Raw Filter

variable [NNData] [ArchTorusKit] [RIKit]

theorem realize
    (X : AV) [X.Standard] [X.Algebraic] [NeZero X.g]
    (F : Amb) [NumberField F] (hF : X.Defined F) :
    ∀ᶠ A in large X, F ≤ A.K → ∀ l, 2^l ∣ A.u.D → Nonempty (Draw A l) := by
  obtain ⟨S, hS, c, hc, ri⟩ := RIKit.exists_ri X F hF
  have h : ∀ᶠ q in cofinite, q ∉ S := hS.eventually_cofinite_notMem
  filter_upwards [eventually_need X h, eventually_ge_Y X c, eventually_ge_Y X S.ncard]
    with A hn hc' hs hK l hl
  obtain ⟨m, hm⟩ := ri A.K A.b hK A.pole l _ (A.point l)
    (A.point_injective l) A.point_killed (fun i => A.rat _ (A.point_mem hl i))
    A.Z A.need A.finite A.rat A.need_finite hn A.largeResidue
    (fun q hq e => A.avoid q hq e _ hl)
  let n := fun j => A.J l j - m
  have ht : Tendsto n atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(A.tendsto_J l).eventually (eventually_ge_atTop (b+m))]
      with j hj using Nat.le_sub_of_add_le hj
  refine ⟨⟨hl, m, n, fun j => Classical.epsilon (A.GoodRI l m (n j) j), ?_⟩⟩
  filter_upwards [ht.eventually (hm _ (A.T_pos l)),
    (A.tendsto_J l).eventually (eventually_ge_atTop m)] with j hj hm'
  apply Classical.epsilon_spec
  have hd : m + n j = A.J l j := Nat.add_sub_of_le hm'
  obtain ⟨R, hR, hid, hdet⟩ := hj (A.N l j) (by rw [hd]; exact A.packet_degree l j)
  refine ⟨R, hd, fun x y => (hR x y).mem,
    fun q hq e x y => (hR x y).integral e (hn q hq), ?_, hid, hdet⟩
  exact Cost.mono (cost_of_short hS (by positivity) hR)
    (A.price_RI hc hc' hs hl (Nat.sub_le ..))

end SAV.MX
