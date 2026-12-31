module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.NarrowAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.TollAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.PureNoise

/-!
# Narrow payments from toll bound and pointwise lower payment

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Arith Mixed Meters Real

theorem narrowAPI [ShelfAPI] [TollAPI] : NarrowAPI := by
  constructor
  intro ℓ _ ι _ _ _ B _ _ _ _ T s N G M hs hg hv ρ c hc hp
    m hm K hk C D E r hd he hE hi b I hI a κ w ha hκ hw hw'
  let p : Nat.Primes := ⟨ℓ, Fact.out⟩
  have hw₀ := (coat I (cap C a)).mass_nonneg.trans_lt hw
  have h := spindle_shelf hs p hw₀
  refine Shelf.payment_of_graph G D E hv.rate_eq hE hk hi h ha.le hκ.le hw.le ?_
  intro A u hu

  have hI₂ : I.len ≤ log 2 := hI.trans (by linarith [log_two_gt_d9])
  have hℓ : log 2 ≤ logPrime p := log_le_log (by norm_num) (by exact_mod_cast p.2.two_le)
  have hl := (log_pos (by norm_num : (1:ℝ) < 2)).trans_le hℓ
  have hd' : 0 ≤ log (Nat.card D) := log_nonneg (by exact_mod_cast Nat.card_pos (α := D))
  have he' : 0 < log (Nat.card E) := log_pos (by exact_mod_cast hE)
  have hc' := cap_nonneg C ha.le
  have hca i : cap C a i ≤ a := by by_cases hi : i ∈ C <;> simp [cap,hi,ha.le]

  let L := I.upper * a / κ
  let t := c * L * logPrime p / √(log (Nat.card E))
  have hL : 0 < L := div_pos (mul_pos I.upper_pos ha) hκ
  have ht : 0 < t := by unfold t; positivity
  have safe : Safe ρ c p K m t L D E A :=
    ⟨hm, ht, hL, hd, he, hE, by simp [budget,p,t], fun _ => hk _ _, fun _ => ⟨u,hu⟩⟩

  have hx := hw₀.trans_eq h.rank.symm
  let X := (s.X w).row hx
  have hdim : X.dim = w := h.rank
  refine h.payment hc' hca hκ.le hw.le (hI₂.trans hℓ) ((hp p K hw₀ hx m t D E).1 safe) ?_
  refine (TollAPI.toll hg hv p ℓ m hm D E hd hE t ht (fun i => A i⁻¹) X
    (h.slots K) I _ hc' hw.le _ hκ.le).mono ?_
  rw [hdim]
  exact toll_bound hd' he'.le hc.le hl.le hI₂ ha.le hκ.le hw'

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
