module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Caps
public import OAI.NumberTheory.RankCircuits.Tally

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Flow (Ctx Test)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {S : Scene} {P : Setup F S} {I α : Type} [Fintype I]

open scoped BigOperators
open Tally

/-- Potential at a rate s. -/
def pot (s : ℝ) (x : Desk P α) := x.ht - s * x.e

/-- Request at every place over p. -/
def req (P : Setup F S) (p : Nat.Primes) (s : ℝ) (hs : 0 ≤ s) : Flow.Request P.flow :=
  ⟨Finset.univ.map
      (⟨fun v : FinEmb F p => ⟨p,v⟩, fun _ _ e => sigma_mk_injective e⟩),
    fun _ => s, fun _ _ => hs⟩

lemma rebate (p : Nat.Primes) (s : ℝ) (hs : 0 ≤ s)
    (x : Desk P α) {A : Type} (f : α → A) :
    (req P p s hs).rebate x.ctx f =
      𝔼 v : FinEmb F p,
        (s * x.H f - x.ctx.Q (some ⟨p,v⟩) 0 (Test.exact s f)) := by
  unfold Flow.Request.rebate req
  simp only [Finset.sum_map]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Embeddings.card,
    div_eq_inv_mul, Finset.mul_sum]
  rfl

variable [Laws P]

lemma req_step {p : Nat.Primes} {s : ℝ} (hs : 0 ≤ s)
    {x y : Desk P α} {A : Type} {f : α → A} {r}
    (h : Kernel x f y r) :
    pot s y ≤ pot s x +
      𝔼 v : FinEmb F p, x.ctx.Q (some ⟨p,v⟩) 0 (Test.exact s f) := by
  have g := h.ht (req P p s hs)
  rw [rebate, Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty] at g
  cash [h.e,h.nonneg] unfold [pot]

lemma H_pair {A B C : Type} (x : Desk P α)
    (f : α → A) (g : α → B) (h : α → C)
    (factor : ∀ a b, g a = g b → h a = h b → f a = f b) :
    x.H f ≤ x.H g + x.H h :=
  le_trans (x.ctx.ent_mono (fun _ _ e => factor _ _ (Prod.mk.inj e).1 (Prod.mk.inj e).2))
    (x.ctx.ent_pair_le _ _)

/-- Input for one prime: after carrying all symbols across, each lane
of residues can be bought at full rate minus gain per lane. -/
def Sale (x : Desk P α) (f : α → I → 𝓞 K) (s : ℝ) (k : ℕ)
    (p : Nat.Primes) (gain : FinEmb F p → ℝ) : Prop :=
  ∀ y, x.Carries id y id → ∀ (v : FinEmb F p) i,
    Local.AddBound y ⟨p,v⟩ k s (fun a => f a i)
      (s * (finrank ℚ K * k * log p.val) - gain v)

def radix (ps : Finset Nat.Primes) (k : ℕ) : ℕ := ∏ p ∈ ps, p.val^k

lemma radix_pos (ps : Finset Nat.Primes) (k : ℕ) : 0 < radix ps k :=
  Finset.prod_pos fun p _ => pow_pos p.property.pos _

lemma radix_coprime {ps : Finset Nat.Primes} {p} (h : p ∉ ps) (k : ℕ) :
    (p.val^k).Coprime (radix ps k) :=
  Nat.Coprime.prod_right fun q hq =>
    ((Nat.coprime_primes p.property q.property).mpr (fun e =>
      h ((Subtype.ext e : p = q) ▸ hq))).pow _ _

variable (x : Desk P α) (f : α → I → 𝓞 K) {s : ℝ} (hs : 0 ≤ s)
    (ps : Finset Nat.Primes) (k : ℕ)
    (gain : ∀ p, FinEmb F p → ℝ)
    (sale : ∀ p ∈ ps, Sale x f s k p (gain p))

include hs sale

lemma cuts_res :
    ∃ y, x.Carries id y id ∧ y.H (mods (radix ps k) f) ≤ 0 ∧
      pot s y ≤ pot s x + Fintype.card I *
        (s * (finrank ℚ K * log (radix ps k)) - ∑ p ∈ ps, 𝔼 v, gain p v) := by
  induction ps using Finset.induction_on with
  | empty =>
    refine ⟨x, .refl _ _, ?_, by simp [radix]⟩
    simp only [radix, Finset.prod_empty]
    exact (x.ctx.ent_mono (fun _ _ _ => Subsingleton.elim ..)).trans
      (x.ctx.ent_const ()).le
  | @insert p ps hp ih =>
    obtain ⟨y,carry,hm,hy⟩ := ih (fun q h => sale _ (Finset.mem_insert_of_mem h))
    obtain ⟨z,r,hz,_⟩ := Grading.reveal y (mods (p.val^k) f)
    rw [show radix (insert p ps) k = p.val^k * radix ps k from Finset.prod_insert hp]
    refine ⟨z, carry.trans hz.carry, ?_, ?_⟩
    · refine (H_pair z _ (mods (p.val^k) f) (mods (radix ps k) f)
        (fun a b h g => funext fun i =>
          mod_mul (radix_coprime hp k) (congrFun h i) (congrFun g i))).trans ?_
      rw [hz.trivial, zero_add]
      exact (hz.dom.comp (mods (radix ps k) f)).le_ent.trans hm
    · refine (req_step (p := p) hs hz).trans ?_
      have q : (𝔼 v : FinEmb F p, y.ctx.Q (some ⟨p,v⟩) 0 (Test.exact s (mods (p.val^k) f))) ≤
          Fintype.card I * (s * (finrank ℚ K * k * log p.val) - 𝔼 v, gain p v) := by
        focus_sum
        exact fun v => grouped0 y ⟨p,v⟩ _ _ f _ (sale p (by simp) y carry v)
      rw [Finset.sum_insert hp, Nat.cast_mul, log_mul
        (by exact_mod_cast (pow_pos p.property.pos k).ne') (by exact_mod_cast (radix_pos ps k).ne'),
        Nat.cast_pow, log_pow]
      cash

lemma cuts [Nonempty I] {B W : ℝ}
    (box : ∀ a i σ, |har σ (f a i)| ≤ B / 2)
    (wide : ∃ T, Safe K (radix ps k) T ∧ B + T ≤ exp W) :
    ∃ y, x.Carries id y id ∧ y.Vanish f ∧ y.H f = 0 ∧
      pot s y ≤ pot s x + Fintype.card I *
        (s * (finrank ℚ K * (W - rdLog K / 2)) - ∑ p ∈ ps, 𝔼 v, gain p v) := by
  have := x.finite
  have := x.nonempty
  obtain ⟨T,hT,hw⟩ := wide
  obtain ⟨y,carry,hm,hy⟩ := cuts_res x f hs ps k gain sale
  obtain ⟨z,r,hz,_⟩ := Grading.reveal y f
  refine ⟨z, carry.trans hz.carry, hz.vanish, hz.trivial, ?_⟩
  have he := (H_pair y f (mods (radix ps k) f) (highs (radix ps k) f) (fun _ _ => recover_many)).trans
    (add_le_add hm ((y.H_le _).trans (hT.box hw f box)))
  cash [hz.e,hz.ht',hz.nonneg] unfold [pot]

end OAI.NumberTheory.RankCircuits.DES
