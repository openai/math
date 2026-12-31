module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stability.Price
public import OAI.NumberTheory.Langlands.IndepPair.PairSlice
import Mathlib.Tactic.LinearCombination

/-!
# Carving out a spectator interval by two sweeps
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stability

variable {L N : Type}

variable {M : Type}
variable [CompleteLattice L] [Ranked L] [CutOK L] [MetricSpace L] [RankMetric L]
variable [CompleteLattice M] [Ranked M]
variable [CompleteLattice N] [Ranked N] [CutOK N] [MetricSpace N] [RankMetric N]

/-- Spectator extension where we have a regular rectangle formula.
For every regular tilt from the main factor, we assume the
upper bound for the envelope of the extension. -/
structure Inert (P : IndepPair L M N) (p : Price L) (R : M → Prop) (Q : Price N) : Prop where
  top : R ⊤
  rect {a c} : p.R a → R c → Q.R (P.rect a c)
  price {a c} : p.R a → R c → Q.d (P.rect a c) = rk c * p.d a
  global {J : CutTilt L} (hJ : J.Uses p.R) (t : ℝ) {v} : Q.R v →
    Q.q (J.refMap P.left) t v ≤ rk (⊤ : M) * p.g J t

namespace Inert

variable {P : IndepPair L M N} {p : Price L} {R : M → Prop} {Q : Price N}
variable (H : Inert P p R Q) {a b : L} {c d : M}
include H

lemma right_reg (hc : R c) : Q.R (P.right c) := by simpa using H.rect p.top hc

lemma q_rect (ha : p.R a) (hc : R c) (J : CutTilt L) (t : ℝ) :
    Q.q (J.refMap P.left) t (P.rect a c) = rk c * p.q J t a := by
  have e : (J.refMap P.left).bonus (P.rect a c) = rk c * J.bonus a := by
    induction J with
    | nil => simp
    | cons x J ih =>
      have e : P.rect a c ⊓ P.left x.2 = P.rect (a ⊓ x.2) c := by
        rw [← P.rect_top, P.rect_inf_rect, inf_top_eq]
      simp only [CutTilt.refMap_cons, CutTilt.bonus_cons, e, P.rk_rect, ih]
      ring
  rw [Price.q, Price.q, H.price ha hc, e, P.rk_rect]
  ring

lemma q_right (hc : R c) (J : CutTilt L) (t : ℝ) :
    Q.q (J.refMap P.left) t (P.right c) = rk c * p.q J t ⊤ := by
  rw [← P.top_rect, H.q_rect p.top hc]

variable [CutOK M]

/-- Spectator prefix. Sweep from positive strikes and clamp by intersection.
Notably, the prefix need not even be regular. -/
theorem upper_prefix (d : M) {J : CutTilt L} (hJ : J.Uses p.R) (t : ℝ)
    {v} (hv : Q.R v) (hd : v ≤ P.right d) :
    Q.q (J.refMap P.left) t v ≤ rk d * p.g J t := by
  refine sweep p.R (fun v => Q.R v ∧ v ≤ P.right d) (p.q J)
    (Q.q (J.refMap P.left)) rk rk (p.g J) (rk d) (rk (⊤ : M))
    (rk_nonneg _) (rk_nonneg _) ?_ ?_ ⟨rk (⊤ : L),fun _ => rk_mono le_top⟩ ?_
    (fun _ _ => p.dom J _) (p.sharp J) (p.good J) ?_ t v ⟨hv,hd⟩
  · intros; unfold Price.q; ring
  · intros; unfold Price.q; ring
  · obtain ⟨T,hT⟩ := Q.high (J.refMap P.left)
    exact ⟨T,fun t ht v hv => hT t ht v hv.1⟩
  · rintro s x hx y ⟨hy,hyd⟩
    have hx' := H.rect hx H.top
    refine ⟨y ⊓ P.rect x ⊤, ⟨Q.inf hy hx',inf_le_left.trans hyd⟩, ?_, ?_⟩
    · rw [mul_comm, ← P.rk_rect]
      exact rk_mono (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans hyd))
    · linear_combination
        Q.q_supermod (J.refMap P.left) s hy hx' +
        H.global hJ s (Q.sup hy hx') -
        H.q_rect hx H.top J s

/-- Spectator interval. Sweep from negative strikes and clamp by union.
Use the spectator prefix result on the intersection. -/
theorem upper_interval (hd : R d) (k : c ≤ d)
    {J : CutTilt L} (hJ : J.Uses p.R) (t : ℝ) {v} (hv : Q.R v)
    (hv₀ : P.right c ≤ v) (hv₁ : v ≤ P.right d) :
    Q.q (J.refMap P.left) t v ≤ rk c * p.q J t ⊤ + (rk d - rk c) * p.g J t := by
  let K := J.refMap P.left
  suffices Q.q K (- -t) v - Q.q K (- -t) (P.right d)
      ≤ (rk d - rk c) * (p.g J (- -t) - p.q J (- -t) ⊤) by
    rw [neg_neg, H.q_right hd] at this
    linear_combination this
  refine sweep p.R (fun v => Q.R v ∧ P.right c ≤ v ∧ v ≤ P.right d)
    (fun t x => p.q J (-t) x - p.q J (-t) ⊤)
    (fun t v => Q.q K (-t) v - Q.q K (-t) (P.right d))
    (fun x => rk (⊤ : L) - rk x) (fun v => rk (P.right d) - rk v)
    (fun t => p.g J (-t) - p.q J (-t) ⊤) _ (rk d)
    (sub_nonneg.mpr (rk_mono k)) (rk_nonneg _) ?_ ?_ ?_ ?_
    (fun _ _ hx => sub_le_sub (p.dom J _ hx) le_rfl) ?_
    (fun _ => sub_nonneg.mpr (p.dom J _ p.top)) ?_ (-t) v ⟨hv,hv₀,hv₁⟩
  · intros; unfold Price.q; ring
  · intros; unfold Price.q; ring
  · exact ⟨rk (⊤ : L),fun _ => sub_le_self _ (rk_nonneg _)⟩
  · have eq : Q.d (P.right d) = 0 := by
      rw [← P.top_rect, H.price p.top hd, p.total, mul_zero]
    exact ⟨0,fun t ht v hv => sub_nonpos.mpr (Q.low K _ (neg_nonpos.mpr ht) hv.1 eq hv.2.2)⟩
  · intro t ε hε
    obtain ⟨x,hx,hx'⟩ := p.sharp J (-t) ε hε
    exact ⟨x,hx,by linear_combination hx'⟩
  · rintro s x hx y ⟨hy,hy₀,hy₁⟩
    have hz := H.rect hx hd
    refine ⟨y ⊔ P.rect x d,
      ⟨Q.sup hy hz,hy₀.trans le_sup_left,sup_le hy₁ inf_le_right⟩, ?_, ?_⟩
    · have e := rk_sup_add_rk_inf (P.rect ⊤ c) (P.rect x d)
      rw [P.rect_inf_rect, top_inf_eq, inf_eq_left.mpr k,
        P.rk_rect, P.rk_rect, P.rk_rect, P.top_rect] at e
      rw [P.rk_right]
      have le := rk_mono (sup_le_sup hy₀ (le_refl (P.rect x d)))
      linear_combination le - e
    · linear_combination
        Q.q_supermod K (-s) hy hz +
        H.upper_prefix d hJ (-s) (Q.inf hy hz) (inf_le_left.trans hy₁) -
        H.q_rect hx hd J (-s)

/-- Remove the spectator floor except over the cut `b`. -/
theorem upper_band (hb : p.R b) (hc : R c) (hd : R d) (k : c ≤ d)
    {J : CutTilt L} (hJ : J.Uses p.R) (t : ℝ) {v} (hv : Q.R v)
    (hv₀ : P.rect b c ≤ v) (hv₁ : v ≤ P.rect b d) :
    Q.q (J.refMap P.left) t v ≤ rk c * p.q J t b + (rk d - rk c) * p.g J t := by
  have e : v ⊓ P.right c = P.rect b c :=
    le_antisymm (le_inf (inf_le_left.trans (hv₁.trans inf_le_left)) inf_le_right)
      (le_inf hv₀ inf_le_right)
  have sm := Q.q_supermod (J.refMap P.left) t hv (H.right_reg hc)
  rw [e, H.q_right hc, H.q_rect hb hc] at sm
  have le := H.upper_interval hd k hJ t (Q.sup hv (H.right_reg hc)) le_sup_right
    (sup_le (hv₁.trans inf_le_right) (P.right_mono k))
  linear_combination sm + le

/-- Upper bound pinned to a main interval. This allows a smaller upper edge
`y ≤ b` to deduce the stripe equality. -/
theorem upper_pin (hb : p.R b) (hc : R c) (hd : R d) (k : c ≤ d)
    {x y} (hx : p.R x) (hy : p.R y) (h : x ≤ y) (hyb : y ≤ b)
    {J : CutTilt L} (hJ : J.Uses p.R) (t : ℝ)
    {u : ℝ} (hu : ∀ z, p.R z → x ≤ z → z ≤ y → p.q J t z ≤ u)
    {v} (hv : Q.R v) (hv₀ : P.rect x d ⊔ P.rect b c ≤ v)
    (hv₁ : v ≤ P.rect y d ⊔ P.rect b c) :
    Q.q (J.refMap P.left) t v ≤ rk c * p.q J t b + (rk d - rk c) * u := by
  have lo := le_sup_right.trans hv₀
  have hi := hv₁.trans (P.cell_le hyb k)
  have e : v ⊓ P.left x = P.rect x d :=
    le_antisymm (le_inf inf_le_right (inf_le_left.trans (hi.trans inf_le_right)))
      (le_inf (le_sup_left.trans hv₀) inf_le_left)
  have f : gap v (P.left y) = gap b y * rk c := by
    have e' : v ⊔ P.left y = P.rect b c ⊔ P.left y :=
      le_antisymm (sup_le (hv₁.trans (sup_le
        (inf_le_left.trans le_sup_right) le_sup_left)) le_sup_right)
        (sup_le_sup lo le_rfl)
    rw [gap_eq,e', ← gap_eq, gap, ← P.rect_top, P.rect_inf_rect, inf_top_eq,
      P.rk_rect, P.rk_rect, gap, sub_mul]
  refine small_error (rk d - rk c) ?_
  intro ε hε
  obtain ⟨m,hm⟩ := p.anchor J t hx hy h hu hε
  have hJ' : (Price.pin J m x y).Uses p.R := by
    simp [Price.pin,hx,hy,hJ]
  have up := H.upper_band hb hc hd k hJ' (t+m) hv lo hi
  rw [show (Price.pin J m x y).refMap P.left =
    Price.pin (J.refMap P.left) m (P.left x) (P.left y) from rfl,
    Q.q_pin, e, f, P.rk_rect, p.q_pin, inf_eq_right.mpr (h.trans hyb)] at up
  linear_combination up + mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr (rk_mono k))

/-- Equality for a stripe follows by pinning a singleton and applying supermodularity. -/
theorem q_stripe (ha : p.R a) (hb : p.R b) (hc : R c) (hd : R d) (h : a ≤ b) (k : c ≤ d)
    {J : CutTilt L} (hJ : J.Uses p.R) (t : ℝ) :
    Q.q (J.refMap P.left) t (P.rect a d ⊔ P.rect b c) =
      rk c * p.q J t b + (rk d - rk c) * p.q J t a := by
  have e₀ := H.rect ha hd
  have e₁ := H.rect hb hc
  apply le_antisymm
  · exact H.upper_pin hb hc hd k ha ha le_rfl h hJ t
      (fun z _ l r => by rw [r.antisymm l]) (Q.sup e₀ e₁) le_rfl le_rfl
  · have h' := Q.q_supermod (J.refMap P.left) t e₀ e₁
    rw [P.rect_inf_rect, inf_eq_left.mpr h, inf_eq_right.mpr k,
      H.q_rect ha hd, H.q_rect hb hc, H.q_rect ha hc] at h'
    linear_combination h'

end Inert
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stability

/-! ## Slice -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stability

variable {L N : Type}

namespace Price

variable [CompleteLattice L] [Ranked L] [CutOK L] [MetricSpace L] [RankMetric L]
variable (p : Price L) {a b : L} {h : a ≤ b} (J : CutTilt (RankIcc h)) (t : ℝ)

def bid (x : RankIcc h) : ℝ := p.d x - p.d a + J.bonus x - t * rk x

def call : ℝ := ⨆ x : {x : RankIcc h // p.R x}, p.bid J t x

/-- Difference of ambient objectives in an interval.
The tilt can be computed using references clamped to the interval. -/
theorem bid_cut {J : CutTilt L} (x : RankIcc h) :
    p.bid (J.refMap (RankIcc.cut h)) t x = p.q J t x - p.q J t a := by
  have H (c : L) : rk (x ⊓ RankIcc.cut h c) = rk (x.val ⊓ c) - rk (a ⊓ c) := by
    rw [RankIcc.rk_eq, RankIcc.val_inf, RankIcc.val_cut,
      ← inf_sup_assoc_of_le _ x.lower, ← inf_assoc,
      inf_eq_left.mpr (inf_le_left.trans x.upper), ← gap_eq, gap]
    rw [inf_comm _ a, ← inf_assoc, inf_eq_left.mpr x.lower]
  have B : (J.refMap (RankIcc.cut h)).bonus x = J.bonus x - J.bonus a := by
    induction J with
    | nil => simp
    | cons z J ih =>
      simp only [CutTilt.refMap_cons,CutTilt.bonus_cons,ih,H]
      ring
  rw [bid,q,q,B,RankIcc.rk_eq]
  ring

theorem bid_eq (x : RankIcc h) :
    p.bid J t x =
      p.q (J.refMap RankIcc.val) t x - p.q (J.refMap RankIcc.val) t a := by
  have e : RankIcc.cut h ∘ RankIcc.val = id := funext (RankIcc.cut_val h)
  rw [← p.bid_cut t x, ← CutTilt.refMap_comp, e, CutTilt.refMap_id]

theorem bid_le {x : RankIcc h} (hx : p.R x) : p.bid J t x ≤ p.call J t := by
  unfold call
  refine le_ciSup (f := fun x : {x : RankIcc h // p.R x} => p.bid J t x) ?_ ⟨x,hx⟩
  obtain ⟨U,hU⟩ := p.q_bound (J.refMap RankIcc.val) t
  refine ⟨U - p.q (J.refMap RankIcc.val) t a,?_⟩
  rintro _ ⟨⟨x,hx⟩, rfl⟩
  simp only [p.bid_eq]
  exact sub_le_sub (hU _ hx) le_rfl

theorem call_le (ha : p.R a) {u} (hu : ∀ x : RankIcc h, p.R x → p.bid J t x ≤ u) :
    p.call J t ≤ u := by
  have : Nonempty {x : RankIcc h // p.R x} := ⟨⊥,ha⟩
  exact ciSup_le fun x => hu x x.prop

theorem call_sharp (ha : p.R a) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : RankIcc h, p.R x ∧ p.call J t ≤ p.bid J t x + ε := by
  by_contra! hc
  exact (sub_lt_self (p.call J t) hε).not_ge <|
    p.call_le J t ha fun x hx => le_sub_iff_add_le.mpr (hc x hx).le

end Price
namespace Inert

variable {M : Type}
variable [CompleteLattice L] [Ranked L] [CutOK L] [MetricSpace L] [RankMetric L]
variable [CompleteLattice M] [Ranked M] [CutOK M]
variable [CompleteLattice N] [Ranked N] [CutOK N] [MetricSpace N] [RankMetric N]

variable {P : IndepPair L M N} {p : Price L} {R : M → Prop} {Q : Price N}
variable (H : Inert P p R Q) {a b : L} {c d : M}
include H

/-- Cell call with spectator. Formulated with propositional endpoint
equalities to use also after swapping factors. -/
theorem call (ha : p.R a) (hb : p.R b) (hc : R c) (hd : R d) (h : a ≤ b) (k : c ≤ d)
    (J : CutTilt (RankIcc h)) (hJ : J.Uses fun x => p.R x) (t : ℝ)
    {l r} (he : l ≤ r) (f : RankIcc h → RankIcc he)
    (hl : l = P.rect a d ⊔ P.rect b c) (hr : r = P.rect b d)
    (hf : ∀ x, (f x).val = P.rect x d ⊔ P.rect b c) :
    Q.call (J.refMap f) t = p.call J t * (rk d - rk c) := by
  let I := J.refMap RankIcc.val
  let K := I.refMap P.left
  have ef : RankIcc.cut he ∘ P.left ∘ RankIcc.val = f := by
    ext x
    simp only [Function.comp_apply,RankIcc.val_cut,hf]
    rw [hl,hr,IndepPair.rect, ← inf_assoc, inf_eq_left.mpr (P.left_mono x.upper)]
    change P.rect x.val d ⊔ _ = _
    rw [← sup_assoc,sup_eq_left.mpr (P.rect_mono x.lower le_rfl)]
  have e : J.refMap f = K.refMap (RankIcc.cut he) := by
    rw [← ef,CutTilt.refMap_comp,CutTilt.refMap_comp]
  have hI : I.Uses p.R := (J.uses_refMap ..).mpr hJ
  have base : Q.q K t l = rk c * p.q I t b + (rk d - rk c) * p.q I t a := by
    rw [hl]
    exact H.q_stripe ha hb hc hd h k hI t
  rw [e]
  apply le_antisymm
  · refine Q.call_le _ _ (hl.symm ▸ Q.sup (H.rect ha hd) (H.rect hb hc)) ?_
    intro v hv
    rw [Q.bid_cut,base]
    have ub : ∀ z, p.R z → a ≤ z → z ≤ b →
        p.q I t z ≤ p.call J t + p.q I t a := by
      intro z hz h₀ h₁
      have hh := p.bid_le J t (x := ⟨z,h₀,h₁⟩) hz
      rw [p.bid_eq] at hh
      exact sub_le_iff_le_add.mp hh
    have u := H.upper_pin hb hc hd k ha hb h le_rfl hI t ub hv
      (hl.ge.trans v.lower) ((v.upper.trans hr.le).trans le_sup_left)
    linear_combination u
  · refine small_error (rk d - rk c) ?_
    intro ε hε
    obtain ⟨x,hx,hx'⟩ := p.call_sharp J t ha ε hε
    rw [p.bid_eq] at hx'
    have hy : Q.R (f x) := by
      rw [hf]
      exact Q.sup (H.rect hx hd) (H.rect hb hc)
    have z := Q.bid_le (K.refMap (RankIcc.cut he)) t hy
    rw [Q.bid_cut,base,hf] at z
    linear_combination z - H.q_stripe hx hb hc hd x.upper k hI t +
      mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr (rk_mono k))

theorem stripe (ha : p.R a) (hb : p.R b) (hc : R c) (hd : R d) (h : a ≤ b) (k : c ≤ d) :
    Q.d (P.rect a d ⊔ P.rect b c) + Q.d (P.rect a c) =
      Q.d (P.rect a d) + Q.d (P.rect b c) := by
  have z := H.q_stripe ha hb hc hd h k (CutTilt.uses_nil _) 0
  simp only [Price.q,CutTilt.refMap_nil,CutTilt.bonus_nil,zero_mul,add_zero,sub_zero] at z
  rw [z,H.price ha hd,H.price hb hc,H.price ha hc]
  ring

end Inert
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stability
