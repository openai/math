module

public import OAI.NumberTheory.RankCircuits.PF.Compare
public import OAI.Geometry.Convex.FiniteSimplex

/-!
# Finite games

The tangency theorem in terms of a pair of games over domestic stocks;
difference inequality with the first game acting as a shared reservoir.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}


/-- Nonnegative weights on the finite set of moves, with total weight one. -/
abbrev Toss (I : Type) [Fintype I] : Type := OAI.finiteSimplex I


variable {I J : Type} [Fintype I] [Fintype J]

namespace Toss
variable (μ : Toss I)
variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

instance : FunLike (Toss I) I ℝ where
  coe μ := μ.val
  coe_injective := Subtype.val_injective

theorem total : ∑ i, μ i = 1 := μ.property.2

instance : CompactSpace (Toss I) :=
  isCompact_iff_compactSpace.mp (OAI.isCompact_finiteSimplex I)

def avg (f : I → E) := ∑ i, μ i • f i

lemma avg_congr {f g : I → E} (h : ∀ i, μ i ≠ 0 → f i = g i) :
    μ.avg f = μ.avg g :=
  Finset.sum_congr rfl fun i _ => by
    rcases eq_or_ne (μ i) 0 with z|z
    · simp [z]
    rw [h i z]

lemma const (x : E) : μ.avg (fun _ => x) = x := by
  rw [avg,← Finset.sum_smul,μ.total,one_smul]

lemma linear (p : E →ₗ[ℝ] F) (f : I → E) :
    p (μ.avg f) = μ.avg (fun i => p (f i)) := by simp [avg]

lemma add (f g : I → E) : μ.avg (fun i => f i + g i) = μ.avg f + μ.avg g := by
  simp [avg, smul_add, Finset.sum_add_distrib]

lemma sub (f g : I → ℝ) : μ.avg (fun i => f i - g i) = μ.avg f - μ.avg g := by
  simp [avg, mul_sub, Finset.sum_sub_distrib]

lemma mul (c : ℝ) (f : I → ℝ) : μ.avg (fun i => c * f i) = c * μ.avg f := by
  simp only [avg,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by cash


lemma nn (i) : 0 ≤ μ i := μ.property.1 i

lemma mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : μ.avg f ≤ μ.avg g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.nn i)

lemma le {f : I → ℝ} {c} (h : ∀ i, f i ≤ c) : μ.avg f ≤ c :=
  (μ.mono h).trans_eq (μ.const c)

lemma ge {f : I → ℝ} {c} (h : ∀ i, c ≤ f i) : c ≤ μ.avg f :=
  (μ.const c).symm.trans_le (μ.mono h)

lemma maximal {f : I → ℝ} (h : ∀ i, f i ≤ μ.avg f) {i} (hi : μ i ≠ 0) :
    ∀ j, f j ≤ f i := by
  by_contra! bad
  obtain ⟨j,hj⟩ := bad
  have hh : μ.avg f < μ.avg (fun _ => μ.avg f) :=
    Finset.sum_lt_sum
      (fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.nn i))
      ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (hj.trans_le (h j)) ((μ.nn i).lt_of_ne hi.symm)⟩
  rw [const] at hh
  exact lt_irrefl _ hh

open scoped Classical

def point (i : I) : Toss I := OAI.finiteSimplex.vertex i

lemma point_avg (i : I) (f : I → E) : (point i).avg f = f i := by
  classical
  change (∑ j, (Pi.single i (1 : ℝ) : I → ℝ) j • f j) = f i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    rw [Pi.single_eq_of_ne h, zero_smul]
  · simp


def blend (ν : Toss I) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Toss I :=
  ⟨fun i => t * μ i + (1 - t) * ν i, by
    constructor
    · intro i
      exact add_nonneg (mul_nonneg h0 (μ.nn i))
        (mul_nonneg (sub_nonneg.mpr h1) (ν.nn i))
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, μ.total, ν.total]
      ring⟩

lemma blend_avg (ν : Toss I) (t : ℝ) (h0 h1) (f : I → E) :
    (μ.blend ν t h0 h1).avg f = t • μ.avg f + (1-t) • ν.avg f := by
  change (∑ i, (t * μ i + (1-t) * ν i) • f i) = _
  simp only [add_smul,mul_smul,avg,Finset.sum_add_distrib,Finset.smul_sum]

def bind (ν : I → Toss J) : Toss J :=
  ⟨fun j => μ.avg (fun i => ν i j),
    fun j => μ.ge (fun i => (ν i).nn j), by
      dsimp only [avg]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,Toss.total,smul_eq_mul,mul_one]⟩

lemma bind_avg (ν : I → Toss J) (f : J → E) :
    (μ.bind ν).avg f = μ.avg (fun i => (ν i).avg f) := by
  change (∑ j, (∑ i, μ i * ν i j) • f j) = _
  simp only [avg, Finset.sum_smul, mul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]

def map (g : I → J) := μ.bind (point ∘ g)

lemma map_avg (g : I → J) (f : J → E) :
    (μ.map g).avg f = μ.avg (fun i => f (g i)) := by
  simp only [map,bind_avg,Function.comp_apply,point_avg]

end Toss


abbrev Bundle (S K : Type) [Field K] := Stock (Domestic S K)

structure Game (S K : Type) [Field K] (I : Type) where
  lot : I → Bundle S K
  nn : ∀ i, 0 ≤ lot i
  score : I → ℝ

abbrev Ticket (S K : Type) [Field K] := Bundle S K →ₗ[ℝ] ℝ

def Air.ticket (a : Air K) {k : ℝ} (p : QPrice S a.v a.na k) : Ticket S K :=
  (bill (value p)).comp (ship a.embed)

lemma Air.ticket_pack (a : Air K) {k : ℝ} (p : QPrice S a.v a.na k) [Finite X]
    (L : Layout S X) {T : X → K} (h : T ≠ 0) (ht) :
    a.ticket p (lot (dpack L h ht)) = p.real L (a.σ ∘ T) := by
  rw [ticket,LinearMap.comp_apply,ship_lot,bill_lot,embed_pack,value_pack]

namespace Game

def zero (S K : Type) [Field K] : Game S K Unit where
  lot := fun _ => 0
  nn := fun _ => le_rfl
  score := fun _ => 0

variable (G : Game S K I) (H : Game S K J)

def stock (μ : Toss I) := μ.avg G.lot

lemma stock_nn (μ : Toss I) : 0 ≤ G.stock μ :=
  Finset.sum_nonneg fun i _ => smul_nonneg (μ.nn i) (G.nn i)


lemma offers : Offers G.stock :=
  Offers.sum (fun i _ => (Offers.const _).smul
    ((continuous_apply i).comp continuous_subtype_val))

lemma score_cont : Continuous fun μ : Toss I => μ.avg G.score :=
  continuous_finsetSum _ (fun i _ =>
    (((continuous_apply i).comp continuous_subtype_val).smul continuous_const))

def reward (p : Ticket S K) (i : I) := p (G.lot i) + G.score i

lemma reward_avg (p : Ticket S K) (μ : Toss I) :
    μ.avg (G.reward p) = p (G.stock μ) + μ.avg G.score := by
  rw [stock,Toss.linear,← Toss.add]; rfl

def play (p : Ticket S K) := ⨆ i, G.reward p i

lemma le_play (p : Ticket S K) (i : I) : G.reward p i ≤ G.play p :=
  le_ciSup (Set.finite_range _).bddAbove i

def winnings (a : Air K) (k : Temp P) (μ : Toss I) (ν : Toss J) : ℝ :=
  a.Q k (G.stock μ + H.stock ν) + (μ.avg G.score + ν.avg H.score)

def pot (a : Air K) (k : Temp P) : ℝ :=
  ⨆ e : Toss I × Toss J, G.winnings H a k e.1 e.2

def solo (a : Air K) (k : Temp P) (μ : Toss I) :=
  a.Q k (G.stock μ) + μ.avg G.score

lemma winnings_zero (a : Air K) (k : Temp P) (μ : Toss I) (ν : Toss Unit) :
    G.winnings (zero S K) a k μ ν = G.solo a k μ := by
  simp [winnings,solo,stock,zero,Toss.const]


private lemma auction (a : Air K) :
    Auction (fun e : Toss I × Toss J => ship a.embed (G.stock e.1 + H.stock e.2))
      (fun e => e.1.avg G.score + e.2.avg H.score) := by
  refine ⟨((G.offers.comp continuous_fst).add (H.offers.comp continuous_snd)).via _,
    fun _ => ship_nn _ (add_nonneg (G.stock_nn _) (H.stock_nn _)),
    (G.score_cont.comp continuous_fst).add (H.score_cont.comp continuous_snd), ?_⟩
  rintro ⟨μ,ν⟩ ⟨u,v⟩ t h0 h1
  refine ⟨(μ.blend u t h0 h1, ν.blend v t h0 h1), ?_, ?_⟩
  · rw [← map_smul,← map_smul,← map_add]
    simp only [stock,Toss.blend_avg,smul_add]
    rw [add_add_add_comm]
  · simp only [Toss.blend_avg,smul_eq_mul]
    cash

section
variable [Nonempty I] [Nonempty J] [Fintype V] [Nonempty V] [Fintype S] [Nonempty S]
variable (a : Air K) (k : Temp P)

lemma winner :
    ∃ (p : QPrice S a.v a.na k) (μ : Toss I) (ν : Toss J),
      (∀ u v, G.winnings H a k u v ≤ G.winnings H a k μ ν) ∧
      (∀ i, G.reward (a.ticket p) i ≤ μ.avg (G.reward (a.ticket p))) ∧
      (∀ j, H.reward (a.ticket p) j ≤ ν.avg (H.reward (a.ticket p))) := by
  obtain ⟨p,⟨μ,ν⟩,hm,hr⟩ := (a.session k).supports (G.auction H a)

  change QPrice S a.v a.na k at p
  have h (u : Toss I) (v : Toss J) :
      u.avg (G.reward (a.ticket p)) + v.avg (H.reward (a.ticket p)) ≤
        μ.avg (G.reward (a.ticket p)) + ν.avg (H.reward (a.ticket p)) := by
    rw [reward_avg,reward_avg,reward_avg,reward_avg]
    rw [add_add_add_comm]
    conv_rhs => rw [add_add_add_comm]
    rw [← map_add,← map_add]
    exact hr (u,v)
  refine ⟨p,μ,ν,fun u v => hm (u,v),fun i => ?_,fun j => ?_⟩
  · simpa only [Toss.point_avg,add_le_add_iff_right] using h (.point i) ν
  · simpa only [Toss.point_avg,add_le_add_iff_left] using h μ (.point j)

lemma le_pot (μ : Toss I) (ν : Toss J) :
    G.winnings H a k μ ν ≤ G.pot H a k := by
  obtain ⟨_,u,v,h,_⟩ := G.winner H a k
  unfold pot
  apply le_ciSup (f := fun e : Toss I × Toss J => G.winnings H a k e.1 e.2) _ (μ,ν)
  exact ⟨_,by rintro _ ⟨_,rfl⟩; exact h ..⟩

lemma pot_attained : ∃ μ ν, G.pot H a k = G.winnings H a k μ ν := by
  obtain ⟨_,u,v,h,_⟩ := G.winner H a k
  exact ⟨u,v,le_antisymm (ciSup_le fun _ => h ..) (G.le_pot H a k u v)⟩


lemma solo_le (μ : Toss I) : G.solo a k μ ≤ G.pot (zero S K) a k := by
  rw [← winnings_zero _ _ _ _ (.point ())]
  exact G.le_pot ..

lemma solo_attained : ∃ μ, G.pot (zero S K) a k = G.solo a k μ := by
  obtain ⟨μ,ν,h⟩ := G.pot_attained (zero S K) a k
  exact ⟨μ,h.trans (G.winnings_zero ..)⟩

end

/-- Choose between G (extra charge b) and H. -/
def either (b : ℝ) : Game S K (I ⊕ J) where
  lot := Sum.elim G.lot H.lot
  nn := by rintro (i|j); exact G.nn _; exact H.nn _
  score := Sum.elim (fun i => G.score i - b) H.score

variable [Nonempty I] [Nonempty J] [Fintype V] [Nonempty V] [Fintype S] [Nonempty S]

/-- Difference estimate via either/or. First-game (reservoir) policy is
nearly optimal solo, exactly optimal at the witness prices. -/
lemma difference {J' : Type} [Fintype J'] [Nonempty J'] (H' : Game S K J')
    (a : Air K) (k : Temp P)
    {B : ℝ} (h : ∀ j, bulk (H.lot j) ≤ B) (h' : ∀ j, bulk (H'.lot j) ≤ B)
    {b : ℝ} (hb : b < G.pot H a k - G.pot H' a k) :
    ∃ (p : QPrice S a.v a.na k) (μ : Toss I),
      (∀ u, G.solo a k u ≤ G.solo a k μ + P.spread * B) ∧
      (∀ i, G.reward (a.ticket p) i ≤ μ.avg (G.reward (a.ticket p))) ∧
      b ≤ H.play (a.ticket p) - H'.play (a.ticket p) := by
  let M := H.either H' b
  obtain ⟨p,μ,ν,hm,hr,hν⟩ := G.winner M a k
  refine ⟨p,μ,?_,hr,?_⟩
  · intro u
    have hbnd : bulk (M.stock ν) ≤ B := by
      rw [stock,Toss.linear]
      apply ν.le
      rintro (j|j)
      · exact h j
      · exact h' j
    cash -zeta [hm u ν,mul_le_mul_of_nonneg_left hbnd P.spread_pos.le,
      (a.Q_inc k (G.stock_nn u) (M.stock_nn ν)).1,
      (a.Q_inc k (G.stock_nn μ) (M.stock_nn ν)).2] unfold [winnings,solo]

  suffices ∃ j, ν (.inl j) ≠ 0 by
    obtain ⟨j,hj⟩ := this
    have hh : H'.play (a.ticket p) ≤ M.reward (a.ticket p) (.inl j) :=
      ciSup_le (fun i => ν.maximal hν hj (.inr i))
    dsimp only [M,either,reward,Sum.elim_inl] at hh
    cash [H.le_play (a.ticket p) j] unfold [reward]

  by_contra! hz
  let r := Sum.elim (fun _ : J => Classical.ofNonempty) (id : J' → J')
  have er : G.winnings H' a k μ (ν.map r) = G.winnings M a k μ ν := by
    have e1 : H'.stock (ν.map r) = M.stock ν := by
      unfold stock; rw [Toss.map_avg]
      exact ν.avg_congr (by rintro (i|i) hi; exact (hi (hz i)).elim; rfl)
    rw [winnings,winnings,e1,Toss.map_avg]
    congr 2
    exact ν.avg_congr (by rintro (i|i) hi; exact (hi (hz i)).elim; rfl)

  obtain ⟨u,v,eq⟩ := G.pot_attained H a k
  have el : G.winnings M a k u (v.map Sum.inl) = G.winnings H a k u v - b := by
    simp only [winnings,stock,Toss.map_avg,M,either,Sum.elim_inl,Toss.sub,Toss.const]
    cash
  cash -zeta [G.le_pot H' a k μ (ν.map r), hm u (v.map Sum.inl)]

lemma pot_product [NumberField K] (k : Temp P) (hk : 0 < k.val)
    (s : Finset (FinPlace K)) :
    ∑ _ ∈ spots s, G.pot H (cold K) P.frozen ≤
      ∑ w ∈ spots s, G.pot H (warm w) k := by
  obtain ⟨μ,ν,h⟩ := G.pot_attained H (cold K) P.frozen
  rw [h]
  apply le_trans _ (Finset.sum_le_sum (fun _ _ => G.le_pot H _ k μ ν))
  unfold winnings
  simp only [Finset.sum_add_distrib]
  apply add_le_add _ (le_refl _)
  exact Air.Q_product k hk s (add_nonneg (G.stock_nn _) (H.stock_nn _))

end Game
end OAI.NumberTheory.RankCircuits.PF
