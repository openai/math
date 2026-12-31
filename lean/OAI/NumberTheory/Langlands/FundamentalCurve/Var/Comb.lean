module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Network

/-!
Comb payout total estimate
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

inductive Comb : Shape → Prop
| one : Comb .one
| snoc {s} : Comb s → Comb (s.pair .leaf)

lemma exists_comb (ι : Type) [Fintype ι] :
    ∃ s, Comb s ∧ Nonempty (s.pos ≃ ι) := by
  have k (n : ℕ) : ∃ s, Comb s ∧ Fintype.card s.pos = n := by
    induction n with
    | zero => exact ⟨_, .one, Fintype.card_empty⟩
    | succ n ih =>
      obtain ⟨s,h,e⟩ := ih
      refine ⟨_, .snoc h, ?_⟩
      change Fintype.card (s.pos ⊕ Unit) = _
      rw [Fintype.card_sum, e,Fintype.card_unit]
  obtain ⟨s,h,e⟩ := k (Fintype.card ι)
  exact ⟨s,h,⟨Fintype.equivOfCardEq e⟩⟩

open scoped Ac
open Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {X E F G H I J K : N}

open Wings
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m n : Machine D.P}

namespace Network
variable {l : ℝ}

private lemma empty {ds : Empty → Desk V n} (h : Network .one l ds) :
    D.Leading n .one ∧ Bound .one l ds := by
  let c : Loom D.P n.A := .one
  have go : D.Leading n c :=
    ⟨D.scene.le .., h.rank _ (.refl _), len_tUnit _, by
      rw [Mor.monicOn_iff_rk]
      change rk ((n.amb ◁ₐ aid (cash c)).push _) = _
      rw [tMap_aid,Mor.aid_push]⟩
  refine ⟨go, ?_⟩
  have full : D.first n c l = lid (D.S.rel n) _ := go.full
  intro r L _ _ _ _ E U hu
  have e : loss (D.first n c l) U = 0 := by
    rw [loss, full, matchin, lid_sail,lid, inf_of_le_right (hu.wing _),wing_top_rank]
    change _ - _ * len N (tUnit N) = 0
    rw [len_tUnit,mul_one,sub_self]
  change Acc L r (Fintype.card Empty) (loss (D.first n c l) U)
    (fees (ι := Empty) _ _ _ _) (fees (ι := Empty) _ _ _ _)
  rw [e]
  simp [fees,Acc]

private lemma pair
    {c : Loom D.P n.A} {x : Plug D.P n.A}
    {ds : c.pos ⊕ Unit → Desk V n}
    (h : Network (c.pair (.leaf x)) l ds)
    (p : D.Leading n c) (b : Bound c l (ds ∘ Sum.inl)) :
    D.Leading n (c.pair (.leaf x)) ∧ Bound (c.pair (.leaf x)) l ds := by
  have c' := h.restrict (.inl ..)
  have x' := h.restrict (.inr ..)
  have hz : D.S.link n (c.pair (.leaf x)) ≤ both (D.S.link n c) (D.S.link n (.leaf x)) := by
    rw [D.meter.meet n c (.leaf x)
      (fun i j s t e => Sum.inl_ne_inr (h.sep (.inl i) (.inr j) s t e)), both, matchin,
      inf_comm]; exact le_rfl
  have rz := h.rank _ (.refl _)
  have p' : D.Leading n (c.pair (.leaf x)) := both.head p x'.leaf_head hz rz
  refine ⟨p',?_⟩
  obtain ⟨f,hf⟩ := c'.narrow
  obtain ⟨g,hg⟩ := x'.narrow
  have eq : D.first n (c.pair (.leaf x)) l =
      both (D.first n c l) (D.first n (.leaf x) l) :=
    both.push_eq p x'.leaf_head hz rz hf hg
  obtain ⟨w,hw⟩ := h.narrow
  have q : Head (D.S.rel n) (D.first n (c.pair (.leaf x)) l) w := p'.image hw
  intro r L hr hr1 hr' hL E U hu
  have m : Fintype.card (c.pair (.leaf x)).pos = Fintype.card c.pos + 1 := by
    change Fintype.card (c.pos ⊕ Unit) = _
    rw [Fintype.card_sum,Fintype.card_unit]
  rw [m] at hL ⊢
  have small := (pow_le_pow_right₀ h.long (Nat.le_succ _)).trans hL
  have sum (t s : ℝ) : fees ds t s U =
      fees (ds ∘ Sum.inl) t s U + (ds (.inr ())).fee t s U := by
    simp only [fees, Fintype.sum_sum_type, Fintype.sum_unique,Function.comp_apply]
  rw [sum,sum,Nat.cast_add,Nat.cast_one,eq]
  rw [eq] at q
  exact Desk.Applied.acc (x'.leaf_applied) (p.image hf) q hu hr hr1 hr' (Nat.cast_nonneg _)
    (c'.length.le.trans small) (b hr hr1 hr' small U hu)

private lemma calcAux {s} (k : Comb s) :
    ∀ (x : s.pos → Plug D.P n.A) (ds : s.pos → Desk V n),
    Network ⟨s,x⟩ l ds → D.Leading n ⟨s,x⟩ ∧ Bound ⟨s,x⟩ l ds := by
  induction k with
  | one =>
    intro x
    rw [Subsingleton.elim x Empty.elim]
    exact fun _ => empty
  | @snoc s _ ih =>
    intro x
    obtain ⟨y,z,e⟩ : ∃ y z, x = (Ctx.pair ⟨s,y⟩ (Ctx.leaf z)).lab :=
      ⟨x ∘ Sum.inl,x (.inr ()), by funext i; cases i <;> rfl⟩
    rw [e]
    intro ds h
    change Network (Ctx.pair ⟨s,y⟩ (.leaf z)) _ _ at h
    obtain ⟨p,b⟩ := ih y _ (h.restrict (.inl ..))
    exact pair h p b

/-- Total comb loss estimate. -/
lemma total {c} {ds : _ → Desk V n} (h : Network c l ds) (k : Comb c.shape)
    {r L : ℝ} (pr : 0 ≤ r) (r₁ : r ≤ 1) (rl : r ≤ l-1) (hL : l ^ Fintype.card c.pos ≤ L)
    (U : Sb (n.amb ⊗ₒ E)) (hu : D.Scope n U) :
    Acc L r (Fintype.card c.pos)
      (rk U - rk (pledge (D.S.link n c) (D.L.initial c l).map U))
      (fees ds r r U) (fees ds 1 (l-1) U) := by
  obtain ⟨p,b⟩ := calcAux k _ _ h
  obtain ⟨f,hf⟩ := h.narrow
  rw [p.pledge_rk hf]
  exact b pr r₁ rl hL U hu

end Network
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
