module

public import OAI.NumberTheory.RankCircuits.PF.Stable
public import OAI.NumberTheory.RankCircuits.QPrice.Basic

/-! Tangency and differences using actual QPrices. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

open OAI.NumberTheory.ExtendedRiemannHypothesis

section

variable {v : AbsoluteValue K ℝ} {na k} (p : QPrice S v na k)

def value : Goods S K → ℝ := descend (fun L T => p.real L T)

lemma value_pack [Finite X] (L : Layout S X) {T : X → K} (ht : T ≠ 0) :
    value p (pack L ht) = p.real L T := by
  let := Fintype.ofFinite X
  refine descend_pack _ ?_ L ht
  intro X Y _ _ L N T U _ _ e he h
  unfold QPrice.real
  rw [p.val_equiv e he h]

lemma value_mul (a b : Goods S K) :
    value p (a*b) = value p a + value p b := by
  obtain ⟨X,_,L,T,ht,rfl⟩ := presentation a
  obtain ⟨Y,_,N,U,hu,rfl⟩ := presentation b
  rw [pack_mul,value_pack,value_pack,value_pack,p.real_tmul L N ht hu]

lemma value_pow (a : Goods S K) (n : ℕ) :
    value p (a^n) = n * value p a := by
  induction n with
  | zero => have h := value_mul p 1 1; rw [one_mul] at h; rw [pow_zero]; cash
  | succ n ih => rw [pow_succ,value_mul]; cash

end

namespace Session

abbrev Prices (s : Session P K) := QPrice S s.v s.na s.k

open scoped Classical


private def quoteVal (p : Goods S K → ℝ) [Finite X] (L : Layout S X) (T : X → K) :
    WithBot ℝ :=
  if ht : T ≠ 0 then (p (pack L ht) : ℝ) else (⊥ : WithBot ℝ)

variable [Fintype V] [Nonempty V] [Fintype S] [Nonempty S]

private def price {s : Session P K} {p} (hp : s.Stable p) : s.Prices where
  val := quoteVal p
  val_eq_bot := by simp [quoteVal]
  val_tmul := by
    intro X Y _ _ L N T U
    rcases eq_or_ne T 0 with rfl|ht
    · rw [show tmul 0 U = (0 : X × Y → K) by ext; simp]
      simp [quoteVal]
    rcases eq_or_ne U 0 with rfl|hu
    · rw [show tmul T 0 = (0 : X × Y → K) by ext; simp]
      simp [quoteVal]
    unfold quoteVal
    rw [dite_eq_left ht, dite_eq_left hu, dite_eq_left (tmul_ne_zero ht hu),
      ← pack_mul, hp.mul, WithBot.coe_add]
  val_smul := by
    intro X _ L z T
    rcases eq_or_ne T 0 with rfl|ht
    · simp [quoteVal]
    rcases eq_or_ne z 0 with rfl|hz
    · simp [quoteVal,logBot,scaleBot]
    unfold quoteVal
    rw [dite_eq_left ht,dite_eq_left (smul_ne_zero hz ht), hp.smul L ht hz]
    simp [logBot,scaleBot,hz,add_comm]
  mono_kernel := by
    intro X Y _ _ L N T U f hf hi he
    unfold quoteVal
    split
    · next hu =>
        have ht : T ≠ 0 := by rintro rfl; apply hu; ext; simp [he]
        rw [dite_eq_left ht, WithBot.coe_le_coe]
        exact hp.kernel ht hu hf hi he
    · exact bot_le

  binary _ _ := by
    refine ⟨P.fee, ?_⟩
    intro X _ L _ T U
    have hfee : (0 : WithBot ℝ) ≤ ↑P.fee := WithBot.coe_le_coe.mpr P.fee_pos.le
    rcases eq_or_ne T 0 with rfl|ht
    · rw [zero_add]
      exact (le_max_right ..).trans (le_add_of_nonneg_right hfee)
    rcases eq_or_ne U 0 with rfl|hu
    · rw [add_zero]
      exact (le_max_left ..).trans (le_add_of_nonneg_right hfee)
    unfold quoteVal
    rw [dite_eq_left ht,dite_eq_left hu]
    split
    · next ha =>
        rw [← WithBot.coe_max, ← WithBot.coe_add, WithBot.coe_le_coe]
        exact hp.add L ht hu ha
    · exact bot_le

lemma supports (s : Session P K) {B : Type*} [TopologicalSpace B] [CompactSpace B]
    [Nonempty B] {f : B → Stock (Goods S K)} {score : B → ℝ}
    (h : Auction f score) :
    ∃ (p : s.Prices) (a : B),
      (∀ b, s.Q (f b) + score b ≤ s.Q (f a) + score a) ∧
      (∀ b, bill (value p) (f b) + score b ≤ bill (value p) (f a) + score a) := by
  obtain ⟨p,a,hp,h1,h2⟩ := s.tangent h
  refine ⟨price hp,a,h1,?_⟩
  suffices value (price hp) = p by simpa only [this]
  funext g
  obtain ⟨X,_,L,T,ht,rfl⟩ := presentation g
  rw [value_pack]
  change (quoteVal p L T).unbotD 0 = _
  rw [quoteVal,dite_eq_left ht]
  rfl


lemma compare (s : Session P K) {x y : Stock (Goods S K)} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {c : ℝ} (h : ∀ p : s.Prices, bill (value p) x ≤ bill (value p) y + c) :
    s.Q x ≤ s.Q y + c := by
  by_contra! hh
  obtain ⟨d,hd,hd'⟩ := exists_between (show c < s.Q x - s.Q y from by cash)
  let f (t : unitInterval) := t.val • x + (1-t.val) • y
  let cost (t : unitInterval) := -t.val * d
  have ha : Auction f cost := by
    refine ⟨?_, fun t => ?_, by unfold cost; fun_prop, ?_⟩
    · exact ((Offers.const x).smul continuous_subtype_val).add
        ((Offers.const y).smul (continuous_const.sub continuous_subtype_val))
    · exact add_nonneg (smul_nonneg t.prop.1 hx) (smul_nonneg (sub_nonneg.mpr t.prop.2) hy)
    · intro a b t h0 h1
      have hm : t * a + (1-t)*b ∈ Set.Icc (0:ℝ) 1 := by
        constructor <;> cash [a.prop.1, a.prop.2, b.prop.1, b.prop.2]
      refine ⟨⟨_,hm⟩,?_,?_⟩
      · dsimp [f]; module
      · dsimp [cost]; cash
  obtain ⟨p,t,h1,h2⟩ := s.supports ha

  specialize h2 0
  simp [f,cost] at h2
  have ht : t.val = 0 := by cash [t.prop.1, h p]
  specialize h1 1
  simp [f,cost,ht] at h1
  cash

lemma mono (s : Session P K) {x y : Stock (Goods S K)} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ p : s.Prices, bill (value p) x ≤ bill (value p) y) :
    s.Q x ≤ s.Q y := by
  simpa only [add_zero] using s.compare (c := 0) hx hy (by simpa only [add_zero])

omit [Fintype S] [Nonempty S] in
lemma Q_collapse (s : Session P K) {x : Stock (Goods S K)} (hx : 0 ≤ x)
    (f : S → S) (hf : f ∘ P.inc = P.inc) :
    s.Q x ≤ s.Q (ship (name f) x) := by
  obtain ⟨a,ha⟩ := P.realize hx
  apply le_of_tendsto_of_tendsto' (s.limit ha) (s.limit (ha.map (name f)))
  intro n
  refine mul_le_mul_of_nonneg_left ?_ (P.ρpos _).le
  obtain ⟨X,_,L,T,ht,e⟩ := presentation (a n)
  rw [e,name_pack,raw_pack,raw_pack]
  exact s.q_collapse ht f hf

omit [Fintype S] [Nonempty S] in
lemma Q_pattern (s : Session P K) (hk : s.k = 0) {r : ℝ} (hr : 0 ≤ r) :
    s.Q (r • lot (pack (P.L.map P.inc) (P.tensor_ne_zero K))) ≤ P.m * r := by
  obtain ⟨k,h⟩ := P.exists_rate hr
  apply le_of_tendsto_of_tendsto' (s.limit (.pow h _)) (h.const_mul _)

  intro n
  rw [pack_pow, raw_pack]
  cash [s.q_pattern hk (k n), P.ρpos n]

end Session
end OAI.NumberTheory.RankCircuits.PF
