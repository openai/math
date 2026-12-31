module

public import OAI.NumberTheory.Langlands.Tensor.Branching.Round
import OAI.Optimization.Langlands.Branching.Board.Face

/-!
# Retaining budgets through branching

In the conic case choose one homogeneous supporting price maximizing
a prescribed test, simultaneously retaining all round budgets.
This uses the abstract face argument and two facts:

* twisting a single test with the same deck in the global and local
  reservoirs transfers budgets for raw twisted prices;
* this estimate survives passage to the stabilized rates.

All local witnesses here are defective as in `Round`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Branching.Reservoir

open Filter Set Finset

variable {X K : Type} [Field K] {a : Atlas X} {τ : Tariff K}

private theorem rate_ticket (s : Reservoir a τ) (x : Ticket X K) (r : ℝ) :
    s.Rate x.val r ↔
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j) (d : Deck (a.I j)) q, s.admits j q →
      value q (d.roll (a.f j) x) ≤ d.mass*r + C*d.err := by
  refine exists_congr (fun C => and_congr_right fun _ => forall_congr' fun j =>
    forall_congr' fun d => forall_congr' fun q => forall_congr' fun hq => ?_)
  rw [← WithBot.coe_le_coe (a:=value _ _), ←value_cast (s.law hq)]
  rfl

private theorem value_le {s : Reservoir a τ} {p} (hp : s.Supports p)
    {x : Ticket X K} {r : ℝ} (hr : s.Rate x.val r) :
    value p x ≤ r := by
  rw [← WithBot.coe_le_coe, ←value_cast hp.law]
  exact (hp.le _).trans hr.env_le

variable {s : Reservoir a (Tariff.trivial (K:=K))}

@[expose] public def Funded (s : Reservoir a (Tariff.trivial (K:=K))) (R : Round K) : Prop :=
  ∀ j p, s.admits j p → R.Budget p

variable {R : Round K} (h : s.Funded R)

private def loc (h : s.Funded R) (i : R.Place) : Reservoir a (R.tariff i) where
  admits j q := ∃ p, s.admits j p ∧ Local p (R.tariff i) q
  law := by rintro _ _ ⟨_,_,hq⟩; exact hq.law
  na := R.na i
  bound := by
    rintro j _ ⟨p,hp,hq⟩ _ _
    exact (hq.gap_le (s.law hp) (R.na i) _ _).trans (s.bound hp _ _)
  exists_price j := by
    obtain ⟨p,hp⟩ := s.exists_price j
    obtain ⟨q,hq,-⟩ := h j p hp 1
    exact ⟨_,p,hp,hq i⟩

private theorem rate_loc {x : Ticket X K} {r : ℝ} (hr : s.Rate x.val r)
    (i : R.Place) :
    (loc h i).Rate x.val (r + fee (R.tariff i) x) := by
  obtain ⟨C,hC,hr⟩ := (s.rate_ticket _ _).mp hr
  refine (rate_ticket _ _ _).mpr ⟨C,hC,?_⟩
  rintro j d q ⟨p,hp,hq⟩
  have k := hq.dominated (d.roll (a.f j) x)
  rw [deficit, fee_roll,R.na,zero_mul,zero_add] at k
  linarith [hr j d p hp]

private theorem rate_back (x : Ticket X K) (r : R.Place → ℝ)
    (hr : ∀ i, (loc h i).Rate x.val (r i)) :
    s.Rate x.val (R.cost x + ∑ i, R.weight i * (r i - fee (R.tariff i) x)) := by
  simp only [rate_ticket] at hr ⊢
  choose C hC hr using hr
  refine ⟨R.overhead + ∑ i, R.weight i * C i,
    add_nonneg R.nonneg (sum_nonneg fun i _ => mul_nonneg (R.pos i).le (hC i)), ?_⟩
  intro j d p hp
  obtain ⟨q,hq,hb⟩ := h j p hp (d.roll (a.f j) x)
  replace hb := hb.trans (R.cost_roll d _ _)
  unfold deficit at hb
  simp only [fee_roll, R.na,zero_mul,zero_add] at hb
  simp_rw [mul_sub] at hb
  rw [sum_sub_distrib,sum_sub_distrib, ←sum_mul,R.total,one_mul] at hb
  have b := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hr i j d (q i) ⟨p,hp,hq i⟩) (R.pos i).le
  rw [add_mul,sum_mul,mul_add,mul_sum]
  simp only [mul_add, sum_add_distrib] at b
  simp only [mul_sub, mul_left_comm d.mass,sum_sub_distrib,←mul_assoc _ _ d.err] at b ⊢
  linarith

private theorem dominated {x : Ticket X K} {p q} (hp : s.Supports p)
    (ha : s.Attains p x.val) {i : R.Place} (hq : (loc h i).Supports q) :
    0 ≤ deficit p q (R.tariff i) x := by
  rw [deficit, sub_nonneg]
  refine le_of_forall_gt_imp_ge_of_dense (fun r hr => ?_)
  obtain ⟨n,hn,k⟩ := ((eventually_gt_atTop 0).and
    (ha r (by rwa [value_cast hp.law,WithBot.coe_lt_coe]))).exists
  have v := value_le (x:=x^n) hq (rate_loc h (x:=x^n) k i)
  rw [value_pow hq.law, fee_pow] at v
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n)
  linarith

private theorem cost {p} (hp : s.Supports p)
    (x : Ticket X K) (q : R.Place → Price X K)
    (hq : ∀ i, (loc h i).Supports (q i)) (ha : ∀ i, (loc h i).Attains (q i) x.val) :
    ∑ i, R.weight i * deficit p (q i) (R.tariff i) x ≤ R.cost x := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have hi (i) := ha i (value (q i) x + ε)
    (by rw [value_cast (hq i).law,WithBot.coe_lt_coe]; linarith)
  obtain ⟨n,hn,k⟩ := ((eventually_gt_atTop 0).and (eventually_all.mpr hi)).exists
  have v := value_le (x:=x^n) hp (rate_back h (x^n) _ k)
  rw [value_pow hp.law, R.cost_pow] at v
  simp_rw [fee_pow, ←mul_sub, mul_left_comm _ (n:ℝ)] at v
  rw [←mul_sum, ←mul_add] at v
  replace v := le_of_mul_le_mul_left v (by positivity)
  unfold deficit
  simp only [mul_sub,sum_sub_distrib,mul_add,sum_add_distrib] at v ⊢
  rw [←sum_mul,R.total,one_mul] at v ⊢
  linarith

variable [SMul ℝ X]

open Optimization.Langlands.Branching

private abbrev G (s : Reservoir a (Tariff.trivial (K:=K))) :=
  {p // s.Supports p ∧ p.Homogeneous}

private def game (s : Reservoir a (Tariff.trivial (K:=K))) :
    Board (Ticket X K) (G s) where
  score x g := value g.1 x
  cont := continuous_value continuous_subtype_val (fun g => g.2.1.law)
  plus := (· * ·)
  score_plus _ _ g := value_mul g.2.1.law _ _
  dil x n := x.map (((n:ℝ) + 1) • ·)
  score_dil x n g := by
    apply WithBot.coe_eq_coe.mp
    rw [← value_cast g.2.1.law, WithBot.coe_mul,← value_cast g.2.1.law]
    exact homogeneous_relabel.mp g.2.2 _ (by positivity) _

private def session (h : s.Funded R) :
    (game s).Session R.Place (∀ i, {q // (loc h i).Supports q}) where
  loc x i w := value (w i).1 x - fee (R.tariff i) x
  cont x i := ((continuous_value continuous_subtype_val
    (fun q : {q // (loc h i).Supports q} => q.2.law) x).comp (continuous_apply i)).sub
      continuous_const
  weight := R.weight
  pos := R.pos
  cost := R.cost
  loc_plus x y i w := by
    dsimp [game]
    rw [value_mul (w i).2.law, fee_mul]
    ring
  cost_plus x y := (R.cost_mul x y).le
  cost_dil x n := (R.cost_map _ x).le

variable [Nonempty X] [GaugeAPI]

private theorem passes (hs : s.Conic) :
    (session h).Passes Set.univ := by
  intro x
  choose q hq ha using fun i => (loc h i).attain x.val
  refine ⟨fun i => ⟨q i,hq i⟩, ?_,fun g _ => cost h g.2.1 x q hq ha⟩
  intro y i
  obtain ⟨p,hp,hm,hp'⟩ := hs.attain y.val
  exact ⟨⟨p,hp,hm⟩, Set.mem_univ _, sub_nonneg.mp (dominated h hp hp' (hq i))⟩

public theorem Conic.harvest (hs : s.Conic) (x : Ticket X K) :
    ∃ p, s.Supports p ∧ p.Homogeneous ∧ s.Attains p x.val ∧
      ∀ R, s.Funded R → R.Budget p := by
  obtain ⟨p,hp,hm,ha⟩ := hs.attain x.val
  let g₀ : G s := ⟨p,hp,hm⟩
  have : Nonempty (G s) := ⟨g₀⟩
  have : CompactSpace (G s) := isCompact_iff_compactSpace.mp
    (s.compact.inter_right isClosed_homogeneous)
  obtain ⟨g,hg,hgame⟩ := (game s).select x
  have hg₀ : value p x ≤ value g.1 x := hg g₀
  rw [← WithBot.coe_le_coe,←value_cast hp.law,←value_cast g.2.1.law] at hg₀
  refine ⟨g.1,g.2.1,g.2.2,fun _ k => ha _ (hg₀.trans_lt k),?_⟩
  intro R h x
  have comp (i) : CompactSpace {q // (loc h i).Supports q} :=
    isCompact_iff_compactSpace.mp (loc h i).compact
  obtain ⟨q,hq,hc⟩ := hgame (session h) (passes h hs) x
  refine ⟨fun i => (q i).1, fun i => ⟨(q i).2.law,fun y => ?_⟩,hc g rfl⟩
  obtain ⟨_,rfl,k⟩ := hq y i
  exact sub_nonneg.mpr k

end OAI.NumberTheory.Langlands.Tensor.Branching.Reservoir
