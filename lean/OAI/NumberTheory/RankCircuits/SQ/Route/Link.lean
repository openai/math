/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Route.Signal
public import OAI.NumberTheory.RankCircuits.SQ.Route.Arc

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} {q : Sweep k I}

/-- First card high, second low. -/
structure Link (q : Sweep k I) (i j : I) : Prop where
  apart : q.group i ≠ q.group j
  cross : z.PoolCross (q.s j) (q.s i)

abbrev links (q : Sweep k I) (i j) := z.hits (q.s j) (q.s i)

instance light (q : Sweep k I) (i j) : k.g.Light (q.links i j) where
  bound := by
    have b := HitSide.card_le .lo (q.s j) (q.s i) (q.links i j) (fun _ => z.hits_eligible)
    xtrop only [b,q.good i,q.good j]

variable {p : HPrime} {i j : I}

/-- Every hit pays, Link not needed. -/
theorem pays_link (m : p ∈ q.links i j) : p ∈ k.roof.pays := by
  refine (k.pays_iff p).mpr ⟨z.hits_has m,fun h => ?_⟩
  xtrop only [(z.hits_eligible m).num,q.good i,q.good j,k.gaps_R,k.gaps_g,h]

theorem single_link {i'} (m : p ∈ q.links i j) (m' : p ∈ q.links i' j) :
    q.group i = q.group i' := by
  by_contra h
  have inc : ∀ k', p ∈ q.links k' j →
      (q.s k').a ≤ p.num * (q.s j).a ∧ p.num * (q.s j).b ≤ (q.s k').b :=
    fun k' hp => (HitSide.eligible_iff .lo (q.s j) (q.s k') p).mp (z.hits_eligible hp)
  have lt : p.num * (q.s j).a < p.num * (q.s j).b := by xtrop
  rcases q.apart h with e|e
  · exact not_le_of_gt lt (((inc i m).2.trans e).trans (inc i' m').1)
  · exact not_le_of_gt lt (((inc i' m').2.trans e).trans (inc i m).1)

theorem Link.big (l : q.Link i j) (m : p ∈ q.links i j) : ¬ p.num ≼ 1 := by
  xtrop only [(z.hits_eligible m).num,l.cross.small]

theorem Link.lit (l : q.Link i j) (m : p ∈ q.links i j) : k.Lit p where
  has := z.hits_has m
  canon := k.coat_big (l.big m)
  away := by rintro rfl; exact l.big m k.num₀
  bounded := by xtrop only [(z.hits_eligible m).num,q.good i,q.good j]

theorem Link.arc (l : q.Link i j) (m : p ∈ q.links i j) :
    k.Arc p 1 (q.s j) (q.s i) (HitSide.lo.low (q.s j) (q.s i) p)
      (HitSide.lo.high (q.s j) (q.s i) p) :=
  ⟨z.hits_pairing m,l.lit m,HitSide.low_sub ..,HitSide.high_sub ..,
   q.good j,q.good i⟩

namespace Run

variable [Soundness]
variable (u : q.Run)

def down (i j) := Scale.sumOn (q.links i j) (u.tab i j)
def up (i j) := Scale.sumOn (q.links i j) (u.tab j i)

def claim (i j : I) (s : HFinset hPrimes) (p : HPrime) :=
  q.game.avg fun e =>
    if p ∈ s ∧ q.game.active j e then u.reserve i p e else 0

@[legal] theorem legal_claim : Legal u.claim := by unfold claim; legal

theorem claim_eq (i j s p) :
    u.claim i j s p = if p ∈ s then u.tab i j p else 0 := by
  unfold claim tab
  by_cases h : p ∈ s
  · simp only [h,true_and,↓reduceIte]
  · simp only [h,false_and,↓reduceIte]
    focus_sum
    exact fun _ => rfl

theorem claim_sum (i j) {s : HFinset hPrimes} [z.G.Light s]
    (sub : s ⊆ k.roof.pays) :
    Scale.sumOn k.roof.pays (u.claim i j s) = Scale.sumOn s (u.tab i j) := by
  simp_rw [show u.claim i j s = _ from funext (u.claim_eq i j s)]
  apply Scale.sumOn_mask
  · legal
  · exact fun _ => ⟨fun h => ⟨sub h,h⟩,And.right⟩
  · legal

variable {J : Type*} [Fintype J]

private theorem capped (i : I) (f : J → I) (inj : Function.Injective f)
    (s : J → HFinset hPrimes) (p)
    (one : ∀ a b, p ∈ s a → p ∈ s b → q.group (f a) = q.group (f b)) :
    ∑ a, u.claim i (f a) (s a) p ≤ u.fund i p := by
  unfold claim fund
  focus_sum +swap [q.game.avg]
  intro e
  by_cases yes : ∃ a, p ∈ s a ∧ q.game.active (f a) e
  · obtain ⟨a,m⟩ := yes
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a),ite_eq_left m]
    exact fun b _ ne => ite_eq_right (fun n =>
      ne (inj (q.game.unique n.2 m.2 (one b a n.1 m.1))))
  · rw [Finset.sum_eq_zero (fun a _ => ite_eq_right (fun m => yes ⟨a,m⟩))]
    exact u.reserve_nonneg ..

theorem up_sum (j) (f : J → I) (inj : Function.Injective f) :
    ∑ a, u.up (f a) j ≤ u.credit j := by
  have eq (i) : u.up i j = Scale.sumOn k.roof.pays (u.claim j i (q.links i j)) :=
    (u.claim_sum j i (fun _ => pays_link)).symm
  simp_rw [eq,credit_eq]
  focus_sum +swap [Scale.sumOn k.roof.pays]
  intro p
  exact u.capped j f inj _ _ (fun _ _ => single_link)

theorem down_sum_plus (i) (f : J → I) (inj : Function.Injective f)
    (co : ∀ a b, q.group (f a) = q.group (f b)) (l : ∀ a, q.Link i (f a))
    (stop : Finset HPrime) (good : ∀ p ∈ stop, p ∈ k.roof.pays ∧ p.num ≼ 1) :
    (∑ a, u.down i (f a)) + ∑ p ∈ stop, u.fund i p ≤ u.credit i := by
  have eq (j) : u.down i j = Scale.sumOn k.roof.pays (u.claim i j (q.links i j)) :=
    (u.claim_sum i j (fun _ => pays_link)).symm
  have other : ∑ p ∈ stop, u.fund i p =
      ∑ p ∈ stop, Scale.sumOn k.roof.pays (fun t => if p = t then u.fund i p else 0) :=
    Finset.sum_congr rfl fun p m => (Scale.sumOn_spike _ (good p m).1 _).symm
  simp_rw [eq,credit_eq]
  rw [other]
  focus_sum +swap [Scale.sumOn k.roof.pays]
  intro p
  rw [Finset.sum_ite_eq']
  split
  next m =>
    rw [Finset.sum_eq_zero,zero_add]
    intro a _
    rw [claim_eq,ite_eq_right (fun h => (l a).big h (good p m).2)]
  next =>
    rw [add_zero]
    exact u.capped i f inj _ _ (fun a b _ _ => co a b)

end Run

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep
