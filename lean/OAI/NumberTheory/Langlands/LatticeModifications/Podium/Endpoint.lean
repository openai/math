module

public import OAI.NumberTheory.Langlands.LatticeModifications.Podium.Shine
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Returns
import OAI.NumberTheory.Langlands.LatticeModifications.XP.Peel.PeelKS
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CostGap

/-!
# Stretching at the endpoint by continuity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Podium

open scoped Ac
open Supply PIT Emission Filter
open scoped Topology

variable {I : Type}

private lemma gap {M : Machine I} {p : Lamps M} (s : Station I)
    (bal : ∀ i, (p i).Balanced) (P Q : Plate p) (A m i) :
    plateQuote s P Q A m i =
      plateQuote s ⊤ Q A m i - plateQuote s ⊤ P A m i + plateQuote s Q P A m i := by
  simp only [plateQuote, (bal i).value, XP.Peel.defect_inf,
    show (⊤ : Plate p).cut i (A i) = ⊤ from rfl, top_inf_eq]
  rw [inf_comm]
  ring

private lemma shrink {F : Face} {a z : ℚ} {x : Qty} {f : ℚ → ℝ} {δ : ℝ}
    (pos : 0 < a) (u : XP.Live F a x z) (cont : Continuous f) (e : 0 < δ) :
    ∃ c z', (0 < c ∧ c < a) ∧ XP.Live F c x z' ∧ z' ≤ z ∧ f z - f z' < δ := by
  have h : Tendsto (fun t => f (t * z)) (𝓝[<] 1) (𝓝 (f z)) := by
    apply (cont.tendsto _).comp
    simpa using ((show Tendsto id (𝓝[<] (1 : ℚ)) (𝓝 1) from
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const z)
  have near : ∀ᶠ t in 𝓝[<] (1 : ℚ), 0 < t ∧ t < 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨t, ht, hi⟩ := (near.and
    (h.eventually (lt_mem_nhds (sub_lt_self _ e)))).exists
  refine ⟨t * a, t * z, ⟨mul_pos ht.1 pos, by simpa using mul_lt_mul_of_pos_right ht.2 pos⟩,
    ⟨u.white, mul_nonneg ht.1.le u.nonneg, ?_⟩, mul_le_of_le_one_left u.nonneg ht.2.le,
    sub_lt_comm.mp hi⟩
  rw [XP.cap, mul_assoc]
  exact mul_le_mul_of_nonneg_left u.le ht.1.le

variable {K : Ac.{0}} [Tensor K] {S : Theme I} {x : Years K S}

theorem shine (peel : XP.Peeling)
    {n} {t : XP.Narrow x} {U : UFrame I} {F : Face} {a : ℚ}
    {m : S.Records} {d : ℕ} {fare : Qty → ℚ → ℝ}
    (bal : ∀ i, (x i).lamp.Balanced)
    (bot : ∀ y, (t.duo F a m).cut y true = ⊥)
    (pos : 0 < a) (unary : ∃ r, F.slots = {r}) (aboard : Aboard (stand n m U F) (x.lamp m))
    (pledge : ∀ {c}, 0 < c → c < a → XP.Pledge (stand n m U F) n (t.punch m) d c (t.duo F c m))
    (fee : ∀ {w y A r}, XP.Live F a w y → OrdMark (stand n m U F) w A r →
      Tendsto (plateQuote (stand n m U F) ⊤ (XP.brow t m y) A r) U.f (𝓝 (fare w y)))
    (cont : ∀ w, Continuous (fare w))
    (anti : ∀ {w y z}, XP.Live F a w y → XP.Live F a w z → y ≤ z →
      OrdLE (stand n m U F) w (XP.brow t m z) (XP.brow t m y)) :
    Shine n t U F a m d fare := by
  refine ⟨pos, unary, aboard, pledge, fee, cont, anti, ?_⟩
  intro w z u w' white le
  change XP.Live F a w z at u
  have v : XP.Live F a w' z := ⟨white, u.nonneg, u.le.trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => le _) pos.le)⟩
  refine ⟨v, ?_⟩
  rintro (_|_)
  · choose! c y h using fun δ => shrink (δ := δ) pos u (cont w')
    let B δ := XP.brow t m (y δ)
    refine .limit B B ?_ ?_ ?_
    · intro δ e A r mark
      obtain ⟨-, l, yz, -⟩ := h δ e
      exact (show Tendsto _ _ _ from
        anti ⟨u.white, l.nonneg, yz.trans u.le⟩ u yz A r mark).eventually (ge_mem_nhds e)
    · intro δ e A r mark
      obtain ⟨-, l, yz, close⟩ := h δ e
      have vy : XP.Live F a w' (y δ) := ⟨white, l.nonneg, yz.trans v.le⟩
      have up : Tendsto (plateQuote (stand n m U F) (XP.brow t m z) (B δ) A r)
          U.f (𝓝 0) := anti vy v yz A r mark
      have ha := ((fee v mark).sub (fee vy mark)).add up
      rw [add_zero] at ha
      filter_upwards [ha.eventually (ge_mem_nhds close)] with i hi
      exact (gap _ bal (B δ) (XP.brow t m z) A r i).trans_le hi
    · intro δ e
      obtain ⟨⟨p, q⟩, l, -⟩ := h δ e
      exact (peel aboard bal rfl rfl rfl p unary (pledge p q) l white le false).squeeze
  · rw [bot]
    exact .bot

end OAI.NumberTheory.Langlands.LatticeModifications.Podium
