module

public import OAI.NumberTheory.Langlands.Tensor.Pure

/-! 
# Placed tensor dictionary: uniform increase

P1's uniform increase is the least upper bound on price increase,
allowing arbitrary spectator legs. We use the inequality predicate
`CostLE` for upper bounds (avoids subtraction with ⊥).

Here: in this setting, the least bound exists and for nonzero maps
is real. And the test may equivalently use only rectangular arrays
on the spectator (and nonzero inputs).
 -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Tensor

open scoped Classical BigOperators

namespace Price

variable {X K α β : Type} [Field K] [Finite α] [Finite β]
  {p : Price X K} {τ : Tariff K}
  {A : Format X α} {B : Format X β}
  {M : Matrix β α K}

/-- Existence and finiteness of the uniform increase
for a nonzero map. -/
theorem WeakLaw.exists_uniformIncrease (hp : p.WeakLaw τ) (hA : A.IsFull)
    (B : Format X β) (hne : M ≠ 0) :
    ∃ a : ℝ, ∀ c, p.CostLE A B M c ↔ ↑a ≤ c := by
  let s := {c | p.CostLE A B M c}
  have hcl : IsClosed s := by
    rw [isClosed_iff_frequently]
    intro c hc _ _ C t
    refine isClosed_iff_frequently.mp (isClosed_le continuous_const
      (continuous_const.add continuous_id)) c (hc.mono ?_)
    exact fun z hz => hz C t
  have hb : BddBelow s := ⟨⊥,fun _ _ => bot_le⟩
  have h : p.CostLE A B M (sInf s) := hcl.csInf_mem ⟨_,hp.coeff_cost_le ..⟩ hb
  have hn : sInf s ≠ ⊥ := by
    intro e
    have hh := hp.coeff_le hA h
    rw [e,WithBot.add_bot, le_bot_iff, hp.bot_iff] at hh
    exact hne (Matrix.ext fun i j => congrFun hh (i,j))
  obtain ⟨a,e⟩ := WithBot.ne_bot_iff_exists.mp hn
  exact ⟨a, fun _ => e.symm ▸ ⟨csInf_le hb, h.mono⟩⟩

/-- Test by rectangular spectators. -/
theorem WeakLaw.costLE_iff_legs (hp : p.WeakLaw τ) {c} :
    p.CostLE A B M c ↔
      ∀ {ι : Type} [Finite ι] (x : ι → X)
        {γ : ι → Type} [∀ i, Finite (γ i)] (t : α × (∀ i, γ i) → K),
        t ≠ 0 →
        p.eval (B.prod (.legs x)) (act M t) ≤
          p.eval (A.prod (.legs x)) t + c := by
  refine ⟨fun h _ _ _ _ _ _ _ => h _ _, ?_⟩
  intro h γ _ C t
  by_cases hz : t = 0
  · have ha : act M t = 0 := by ext; simp [hz,act]
    exact (hp.bot_iff.mpr ha).trans_le bot_le
  let x : C.support → X := Subtype.val
  let f := C.code x
  have he : C.Encodes (.legs x) f := C.on_support.encodes_code
  let t' := pad (Prod.map id f) t
  have te (a d) : t' (a,f d) = t (a,d) :=
    pad_apply ((Format.Encodes.id (A := A)).prod he).injective t (a,d)
  rw [((Format.Encodes.id (A := A)).prod he).eval p t]
  have hz' : t' ≠ 0 := by
    intro hz'
    apply hz; ext ⟨a,d⟩
    rw [← te,hz']; rfl
  refine Eq.trans_le ?_ (h x t' hz')
  refine p.eval_pad (Prod.map id f) (Format.Encodes.id.prod he) ?_ ?_
  · rintro ⟨b,d⟩; simp [act,te]
  · rintro ⟨b,j⟩ hj
    have et (a) : t' (a,j) = 0 := by
      apply pad_zero
      rintro ⟨⟨a',d⟩,had⟩
      exact hj ⟨(b,d), Prod.ext rfl (by have := congrArg Prod.snd had; exact this)⟩
    simp [act,et]

end Price

end OAI.NumberTheory.Langlands.Tensor
