module

public import OAI.NumberTheory.RankCircuits.PF.Query
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic

/-! Elementary rules for raw query costs. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open OAI.NumberTheory.ExtendedRiemannHypothesis
open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

lemma Box.mul {L : Layout S X} {g h} (hg : Box L g) (hh : Box L h) :
    Box L (fun x => g x * h x) :=
  ⟨hg.1.mul hh.1, fun x => by dsimp; cash [hg.2 x, hh.2 x]⟩

namespace Market

def fee (P : Market V S) : ℝ := P.m * P.c + P.μ * log 2

def spread (P : Market V S) : ℝ := 2 * P.fee / log 2

@[scoped cash_rule rhs] lemma fee_pos (P : Market V S) : 0 < P.fee := by
  cash [P.mpos, P.cpos, P.μpos] unfold [fee]

@[scoped cash_rule rhs] lemma spread_pos (P : Market V S) : 0 < P.spread := by
  cash [P.fee_pos] unfold [spread]

/-- Already including the kβ part of the budget. -/
def Quote (P : Market V S) (M : Layout V A) (u : A → UnitAddCircle) (b : ℝ) : Prop :=
  ∀ τ, P.Serves M u τ (b + P.μ * τ * log 2)


variable {M : Layout V A} {u v : A → UnitAddCircle} {b c : ℝ}

lemma Quote.mono (h : P.Quote M u b) (e : b ≤ c) : P.Quote M u c :=
  fun τ => (h τ).mono (by cash)

lemma Quote.adjust (h : P.Quote M u b) (he : ∀ a, v a = u a) (e : b ≤ c) :
    P.Quote M v c :=
  (funext he).symm ▸ h.mono e

variable [Fintype V] [Nonempty V]

lemma quote_sum {I : Type} [Fintype I] {u : I → A → UnitAddCircle} {d : ℕ}
    (hd : Fintype.card I ≤ 2^d) (h : ∀ i, P.Quote M (u i) b) :
    P.Quote M (fun a => ∑ i, u i a) (b + P.fee * d) :=
  fun τ => (Tune.serves_sum hd (fun i => h i (τ+d))).mono (by cash unfold [fee])

lemma Quote.add (hu : P.Quote M u b) (hv : P.Quote M v c) :
    P.Quote M (fun a => u a + v a) (max b c + P.fee) := by
  let w : Bool → _ := fun b => if b then u else v
  have h (i : Bool) : P.Quote M (w i) (max b c) := by
    cases i
    · exact hv.mono (le_max_right ..)
    · exact hu.mono (le_max_left ..)
  simpa [w] using quote_sum (d := 1) (by simp) h

end Market

namespace Session

variable [Fintype X] [Fintype Y] [Fintype V] [Nonempty V]
  (s : Session P K) {T : X → K} {U : Y → K}
  {L : Layout S X} {N : Layout S Y} {M : Layout V A}


omit [Fintype V] [Nonempty V] in
lemma upper (ht : T ≠ 0) {b : ℝ}
    (h : ∀ {A : Type} (M : Layout V A) {g}, Box ((M.map P.inc).prod L) g →
      ∀ {χ β}, Admits s.v χ β → P.Quote M (reply g χ T) (b + s.k * β)) :
    s.q L T ≤ b :=
  by
    refine Good.bound ?_ ht
    intro A M g hg χ β hχ τ
    exact (h M hg hχ τ).mono (by cash)

lemma ask (ht : T ≠ 0) {g χ β}
    (hg : Box ((M.map P.inc).prod L) g) (hχ : Admits s.v χ β) :
    P.Quote M (reply g χ T) (s.q L T + s.k * β) :=
  fun τ => (s.good L ht M hg hχ τ).mono (by cash)

lemma q_iso_le (ht : T ≠ 0) (hu : U ≠ 0)
    (e : Y ≃ X) (he : N.Local L e) (h : ∀ y, T (e y) = U y) :
    s.q L T ≤ s.q N U := by
  refine s.upper ht ?_
  intro A M g hg χ β hχ
  have hf : ((M.map P.inc).prod N).Local ((M.map P.inc).prod L) (fun a => (a.1,e a.2)) :=
    fun _ _ _ h => ⟨h.1, he _ h.2⟩
  exact (s.ask hu (hg.pull hf) hχ).adjust (by simp only [reply, ← e.sum_comp, h, implies_true]) le_rfl

lemma q_collapse (ht : T ≠ 0) (f : S → S) (hf : f ∘ P.inc = P.inc) :
    s.q L T ≤ s.q (L.map f) T := by
  refine s.upper ht ?_
  intro A M g hg χ β hχ
  refine s.ask ht ⟨?_,hg.2⟩ hχ
  simpa [Layout.map_prod, ← Layout.map_comp, hf] using hg.1.map f

variable (L)

lemma q_add {U : X → K} (ht : T ≠ 0) (hu : U ≠ 0) (ha : T + U ≠ 0) :
    s.q L (T + U) ≤ max (s.q L T) (s.q L U) + P.fee := by
  refine s.upper ha ?_
  intro A M g hg χ β hχ
  exact ((s.ask ht hg hχ).add (s.ask hu hg hχ)).adjust
    (by simp [reply, Finset.sum_add_distrib]) (by cash)


lemma q_smul_le (ht : T ≠ 0) {z : K} (hz : z ≠ 0) :
    s.q L (z • T) ≤ s.q L T + s.k * log (s.v z) := by
  refine s.upper (smul_ne_zero hz ht) ?_
  intro A M g hg χ β hχ
  exact (s.ask ht hg (hχ.mul (Real.exp_log (s.v.pos hz)).ge)).mono (by cash)

lemma q_smul (ht : T ≠ 0) {z : K} (hz : z ≠ 0) :
    s.q L (z • T) = s.q L T + s.k * log (s.v z) := by
  have h := s.q_smul_le L (smul_ne_zero hz ht) (inv_ne_zero hz)
  rw [inv_smul_smul₀ hz, map_inv₀, Real.log_inv] at h
  exact le_antisymm (s.q_smul_le L ht hz) (by cash)

variable (N)

lemma q_inc_lower (ht : T ≠ 0) (hu : U ≠ 0) :
    s.q L T + s.k * s.ht U ≤ s.q (L.prod N) (tmul T U) := by
  classical
  obtain ⟨y,hy,e⟩ := (s.ht_spec hu).2
  have h := s.q_smul L ht hy
  rw [e, Real.log_exp] at h
  rw [← h]
  refine s.upper (smul_ne_zero hy ht) ?_
  intro A M g hg χ β hχ
  let R := (M.map P.inc).prod (L.prod N)
  have hf : R.Local ((M.map P.inc).prod L) (fun a => (a.1,a.2.1)) :=
    fun _ _ _ e => ⟨e.1, e.2.1⟩
  have hf' : R.Local N (fun a => a.2.2) := fun _ _ _ e => e.2.2

  have hf'' : R.Local N (fun _ => y) := fun _ _ _ _ => Layout.refl ..
  refine (s.ask (tmul_ne_zero ht hu) ((hg.pull hf).mul (box_eq hf'' hf')) hχ).adjust ?_ le_rfl
  simp [reply, Fintype.sum_prod_type, mul_ite, ite_smul, mul_comm (U y)]

lemma q_inc_upper (ht : T ≠ 0) (hu : U ≠ 0) :
    s.q (L.prod N) (tmul T U) ≤ s.q L T + s.k * s.ht U + P.spread * fmt Y := by
  refine s.upper (tmul_ne_zero ht hu) ?_
  intro A M g hg χ β hχ
  have hf (y : Y) : ((M.map P.inc).prod L).Local ((M.map P.inc).prod (L.prod N))
      (fun a => (a.1,a.2,y)) := fun _ _ _ e => ⟨e.1,e.2,Layout.refl ..⟩
  have h := Market.quote_sum (card_le_bits Y) (fun y =>
    s.ask ht (hg.pull (hf y)) (hχ.mul ((s.ht_spec hu).1 y)))
  apply h.adjust
  · simp [reply, Fintype.sum_prod_type_right, mul_comm]
  · cash [P.fee_pos, bits_le Y, P.fee * bits Y] unfold [Market.spread]


end Session

namespace Market

def tensor (P : Market V S) (K : Type) [Field K] : P.Y → K :=
  fun y => P.pat y

lemma tensor_ne_zero (P : Market V S) (K : Type) [Field K] :
    P.tensor K ≠ 0 := by
  obtain ⟨y,hy⟩ := P.hits
  exact Function.ne_iff.mpr ⟨y, by simp [tensor, hy]⟩

end Market

lemma Session.q_pattern [Fintype V] [Nonempty V] (s : Session P K) (hk : s.k = 0) (n) :
    s.q ((P.L.map P.inc).pow n) (tpow (P.tensor K) n) ≤ P.m * n := by
  refine Good.bound ?_ (tpow_ne_zero (P.tensor_ne_zero K) n)
  intro A M g hg χ β hχ τ
  have hg' : Box (M.prod (P.L.pow n)) g := by
    apply Box.descend P
    rwa [Layout.map_prod, Layout.pow, Layout.map_pi]
  refine Tune.Serves.mono (b := P.m*n) ?_ (by cash [P.μpos])
  have e y : tpow (P.tensor K) n y = P.word n y • (1:K) := by
    simp [Market.tensor, Pattern.word]
  unfold reply
  simpa only [e, map_nsmul, smul_smul] using P.serves_pattern hg' (χ 1) τ

end OAI.NumberTheory.RankCircuits.PF
