module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Basic

/-!
# Envelopes

Criterion for tightening to a pattern as in `fc:gates:envelope`. At the API
level we allow envelopes that are merely continuous rather than smooth
cylindrical. This is equivalent for soft tests as smooth cylindrical
envelopes are cofinal on the pose space. On the space of compact-place
points for unary patterns one simply uses continuous envelopes.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pattern

open Set Filter

variable {X : Type*} [TopologicalSpace X]

/-- `b` is a continuous envelope of `a`. -/
structure Envelope (a b : Pattern X) : Prop where
  cutoff : b.IsCutoff
  margin : a.Margin b

/-- Sequence of envelopes tightening to a pattern. -/
structure Tightens (b : Pattern X) (F : ℕ → Pattern X) : Prop where
  envelope : ∀ n, b.Envelope (F n)
  step : ∀ n, (F (n+1)).Margin (F n)
  cofinal : ∀ U, b.Envelope U → ∃ n, (F n).Margin U

namespace Envelope

variable {a b c : Pattern X}

theorem le (h : a.Envelope b) : a ≤ b := h.margin.le

theorem of_le (h : b.Envelope c) (k : a ≤ b) : a.Envelope c :=
  ⟨h.cutoff, h.margin.of_le k⟩

theorem trans (h : a.Envelope b) (k : b.Envelope c) : a.Envelope c :=
  k.of_le h.le

theorem ne_zero (h : a.Envelope b) (ha : a ≠ 0) : b ≠ 0 :=
  fun k ↦ ha (le_antisymm (h.le.trans_eq k) (zero_le _))

end Envelope

namespace Tightens

variable {b : Pattern X} {F : ℕ → Pattern X}

theorem antitone (h : b.Tightens F) : Antitone F :=
  antitone_nat_of_succ_le fun n ↦ (h.step n).le

theorem margin (h : b.Tightens F) {m n} (hm : m < n) : (F n).Margin (F m) :=
  (h.step m).of_le (h.antitone hm)

theorem eventually_margin (h : b.Tightens F) {U : Pattern X} (hU : b.Envelope U) :
    ∀ᶠ n in atTop, (F n).Margin U := by
  rcases h.cofinal U hU with ⟨n,hn⟩
  exact eventually_atTop.2 ⟨n,fun _ hm ↦ hn.of_le (h.antitone hm)⟩

theorem subseq (h : b.Tightens F) {s : ℕ → ℕ} (hs : StrictMono s) :
    b.Tightens (fun n ↦ F (s n)) where
  envelope n := h.envelope (s n)
  step n := h.margin (hs (Nat.lt_succ_self n))
  cofinal U hU := by
    rcases h.cofinal U hU with ⟨n,hn⟩
    exact ⟨n,hn.of_le (h.antitone (hs.id_le n))⟩

end Tightens

end OAI.NumberTheory.Langlands.FundamentalCurve.Pattern
