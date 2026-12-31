module

public import OAI.NumberTheory.Langlands.Tensor.Test.HiddenMoves
public import OAI.NumberTheory.Langlands.Tensor.GaugeAPI
import OAI.NumberTheory.Langlands.Tensor.Move
import OAI.NumberTheory.Langlands.Tensor.Calc

/-!
# A contraction gauge

For the capacity step of the product formula on tripods. If the law
has uniformly bounded widths and a rate is beaten by every extending
law, the rate can be attained after covector contraction.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Price

open Test

variable {X Y K : Type} [Field K] [Nonempty X] [Fintype Y]

private def supHide (p : Price X K) : Price (X ⊕ Y) K :=
  fun z => sSup (p '' hide z)

variable {p : Price X K} (hp : p.Law .trivial)

include hp

private theorem le_supHide {z : Test (X ⊕ Y) K} {u} (hu : u ∈ hide z) :
    p u ≤ supHide p z :=
  le_csSup (by
    obtain ⟨x⟩ := ‹Nonempty X›
    refine ⟨p (relabel (Sum.elim id fun _ => x) z),?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact hp.of_restricts (restricts_hide hv x)) ⟨_,hu,rfl⟩

omit hp [Nonempty X] in
private theorem supHide_le {z : Test (X ⊕ Y) K} {c} (h : ∀ u ∈ hide z, p u ≤ c) :
    supHide p z ≤ c :=
  csSup_le ((hide_nonempty _).image _) (by rintro _ ⟨u,hu,rfl⟩; exact h _ hu)

private theorem matrix_supHide : (supHide (Y:=Y) p).MatrixLaw .trivial := by
  constructor
  intro α β _ _ x M γ _ C t
  by_cases hm : M = 0
  · subst M
    have e : act (β:=β) 0 t = 0 := by ext; simp [act]
    rw [e]
    apply supHide_le
    rw [mk_zero,hide_zero]
    rintro _ rfl
    rw [hp.bot.mpr rfl]
    exact bot_le
  rw [Tariff.op_trivial hm,add_zero]
  apply supHide_le
  intro u hu
  obtain ⟨_,hv,r⟩ := (Restricts.step x C t M (Tariff.op_trivial_le M)).hide u hu
  exact (hp.of_restricts r).trans (le_supHide hp hv)

private theorem one_supHide : supHide (Y:=Y) p 1 = 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  rw [←hp.one]
  refine le_antisymm (supHide_le fun u hu => ?_) (le_supHide hp ?_)
  · simpa using hp.of_restricts (restricts_hide hu x)
  · simpa using mem_hide_inl (Y:=Y) (1 : Test X K)

private theorem inherits_ext
    {q : Price (X ⊕ Y) K} (hq : q.Law .trivial) (hi : q.Inherits (supHide p))
    (x : Test X K) : q (relabel Sum.inl x) = p x := by
  let z := relabel (Sum.inl (β:=Y)) x
  apply le_antisymm
  · have h : (supHide p).Increase 1 z (p x) := by
      intro y
      rw [one_mul,add_comm]
      apply supHide_le
      rw [hide_mul]
      rintro _ ⟨u,hu,rfl⟩
      simpa only [hp.mul] using add_le_add le_rfl (le_supHide hp hu)
    simpa [hq.one] using (hi h).eval
  · cases e : p x with
    | bot => exact bot_le
    | coe r =>
      have h : (supHide p).Increase z 1 ↑(-r) := by
        intro y
        rw [one_mul]
        apply supHide_le
        intro u hu
        have k : x * u ∈ hide (z * y) := by rw [hide_mul]; exact ⟨_,hu,rfl⟩
        refine le_trans ?_ (add_le_add (le_supHide hp k) le_rfl)
        rw [hp.mul,e,add_comm _ (p u),add_assoc,←WithBot.coe_add]
        simp
      have := add_le_add (hi h).eval (le_refl (↑r : WithBot ℝ))
      rwa [hq.one,zero_add,add_assoc,←WithBot.coe_add,neg_add_cancel,WithBot.coe_zero,add_zero] at this

variable {c : ℝ} (hc : ∀ s, p.width .trivial s ≤ c)

include hc

private theorem bin {δ} [Finite δ] (B : Format X δ) (u v : δ → K) :
    p.eval B (u+v) ≤ max (p.eval B u) (p.eval B v) + ↑(c * Real.log 2) := by
  classical
  obtain ⟨x⟩ := ‹Nonempty X›
  let s := insert x B.support
  let w := p.width .trivial s
  let t (b : Bool) := if b then u else v
  have h := hp.sum_le s (Finset.insert_nonempty _ _)
    (B.on_support.mono (Finset.subset_insert _ _)) t
  simp only [Tariff.side_trivial,mul_zero,add_zero] at h
  have e : u+v = fun a => ∑ᶠ b, t b a := by
    ext a; simp [finsum_eq_sum_of_fintype,t]
  rw [e]
  refine h.trans ?_
  obtain ⟨b,hb⟩ := soft_exists (hp.width_nonneg s) (fun b => p.eval B (t b))
  refine hb.trans (add_le_add ?_ ?_)
  · cases b <;> simp [t]
  · simp only [Nat.card_eq_fintype_card,Fintype.card_bool,Nat.cast_ofNat,WithBot.coe_le_coe]
    exact mul_le_mul_of_nonneg_right (hc s) (Real.log_pos (by norm_num)).le

private theorem gauge_supHide :
    (supHide (Y:=Y) p).Gauge .trivial (fun _ => c * Real.log 2) := by
  refine ⟨matrix_supHide hp,one_supHide hp,?_⟩
  intro α _ _ _ A _ t u z
  induction z using Test.ind with | _ C v =>
  rw [mk_mul,mk_mul,mk_mul,
    show outer (t+u) v = outer t v + outer u v by ext; simp [outer,add_mul]]
  apply supHide_le
  intro a ha
  obtain ⟨δ,_,B,g,h,rfl,hg,hh⟩ := hide_add ha
  exact (bin hp hc B g h).trans (add_le_add
    (max_le_max (le_supHide hp hg) (le_supHide hp hh)) le_rfl)

/-- If a rate strictly underbids every extending law, a power admits
local contractions attaining that rate. -/
public theorem Law.capacity [GaugeAPI] {z : Test (X ⊕ Y) K} (hz : z ≠ 0)
    (r : ℝ) (hr : ∀ q : Price (X ⊕ Y) K, q.Law .trivial →
      (∀ x, q (relabel Sum.inl x) = p x) → ↑r < q z) :
    ∃ n : ℕ, 0 < n ∧ ∃ u ∈ hide (z ^ n), ↑((n:ℝ) * r) < p u := by
  by_contra! h
  obtain ⟨q,hq,-,hi,hb⟩ := (gauge_supHide hp hc).separate hz (one_ne_zero) (d := -r) (by
    intro n
    rw [one_pow,one_supHide hp]
    rcases n.eq_zero_or_pos with rfl|hn
    · simp [one_supHide hp]
    exact (add_le_add (supHide_le (h n hn)) le_rfl).trans (by rw [←WithBot.coe_add]; simp))
  have hq' := hq.law_of_nonarch rfl
  apply (hr q hq' (inherits_ext hp hq' hi)).not_ge
  have := add_le_add hb (le_refl (↑r : WithBot ℝ))
  rwa [add_assoc,←WithBot.coe_add,neg_add_cancel,WithBot.coe_zero,add_zero,hq.one,zero_add] at this

end OAI.NumberTheory.Langlands.Tensor.Price
