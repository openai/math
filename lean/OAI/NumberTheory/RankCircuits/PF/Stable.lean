module

public import OAI.NumberTheory.RankCircuits.PF.Tangent
public import OAI.NumberTheory.RankCircuits.PF.Kernel

/-!
# Exchange rules

Any price respecting exchanges obeys all the required laws.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

open OAI.NumberTheory.ExtendedRiemannHypothesis Filter Topology

namespace Session

variable {s : Session P K} {p : Goods S K → ℝ}

lemma Stable.one_way {x y g} (hp : s.Stable p)
    (h : ∀ b, 0 ≤ b → ∀ r : ℝ, 0 < r →
      s.Q (b + r • x) + r*g ≤ s.Q (b + r • y)) :
    bill p x + g ≤ bill p y := by
  rw [← max_self (bill p y)]
  exact hp x y y g (fun b hb r hr =>
    ⟨0,le_rfl,zero_le_one, by simpa using h b hb r hr⟩)

variable [Fintype V] [Nonempty V]

lemma Stable.mul (hp : s.Stable p) (x y : Goods S K) :
    p (x*y) = p x + p y := by
  have he (b) (hb : 0 ≤ b) (r : ℝ) (hr : 0 < r) :
      s.Q (b + r • lot (x*y)) = s.Q (b + r • (lot x + lot y)) := by
    obtain ⟨a,ha⟩ := P.realize hb
    obtain ⟨k,hk⟩ := P.exists_rate hr.le
    refine tendsto_nhds_unique (s.limit (ha.mul (.pow hk (x*y)))) ?_
    simpa only [smul_add, mul_pow] using s.limit (ha.mul ((Rate.pow hk x).mul (.pow hk y)))

  have h1 := hp.one_way (x := lot (x*y)) (y := lot x + lot y) (g := 0)
    (fun b hb r hr => by simp [he b hb r hr])
  have h2 := hp.one_way (x := lot x + lot y) (y := lot (x*y)) (g := 0)
    (fun b hb r hr => by simp [he b hb r hr])
  simp only [map_add,bill_lot,add_zero] at h1 h2
  exact le_antisymm h1 h2

omit [Fintype V] [Nonempty V] in
private lemma binary_many {x y z : Goods S K} {g : ℝ}
    (h : ∀ a, s.raw (a*x) + g ≤ max (s.raw (a*y)) (s.raw (a*z)))
    (a : Goods S K) (k : ℕ) :
    ∃ i j : ℕ, i+j=k ∧
      s.raw (a * x^k) + k*g ≤ s.raw (a * (y^i * z^j)) := by
  induction k generalizing a with
  | zero => exact ⟨0,0,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨i,j,e,hk⟩ := ih (a*x)
    rw [show a*x*x^k = a * x^(k+1) by rw [pow_succ]; ac_rfl,
        show a*x*(y^i*z^j) = a*(y^i*z^j)*x by ac_rfl] at hk
    rcases le_max_iff.mp (h (a*(y^i*z^j))) with h|h
    · refine ⟨i+1,j,by omega, ?_⟩
      rw [pow_succ y, show a*(y^i*y*z^j) = a*(y^i*z^j)*y by ac_rfl]
      cash
    · refine ⟨i,j+1,by omega, ?_⟩
      rw [pow_succ z, ← mul_assoc (y^i), ← mul_assoc]
      cash


lemma Stable.binary {x y z : Goods S K} {g : ℝ}
    (hp : s.Stable p)
    (h : ∀ a, s.raw (a*x) + g ≤ max (s.raw (a*y)) (s.raw (a*z))) :
    p x + g ≤ max (p y) (p z) := by
  rw [← bill_lot p x, ← bill_lot p y, ← bill_lot p z]
  apply hp
  intro b hb r hr
  obtain ⟨a,ha⟩ := P.realize hb
  obtain ⟨k,hk⟩ := P.exists_rate hr.le
  choose i j e hh using fun n => binary_many h (a n) (k n)
  obtain ⟨u,tu⟩ := limit_between (tendsto_const_nhds (x := 0)) hk
    (f := fun n => P.ρ n * i n) (Eventually.of_forall (fun n =>
      by constructor <;> cash [P.ρpos n,e n]))
  have tv : Tendsto (fun n => P.ρ n * j n) P.ultra (𝓝 (r-u)) :=
    (hk.sub tu).congr (fun n => by cash [e n])
  have hupos := ge_of_tendsto' tu (show ∀ n, 0 ≤ P.ρ n * i n from fun n => by cash [P.ρpos n])
  have hvpos := ge_of_tendsto' tv (show ∀ n, 0 ≤ P.ρ n * j n from fun n => by cash [P.ρpos n])
  refine ⟨u/r, by cash, by cash, ?_⟩
  rw [smul_add, smul_smul, smul_smul, show r*(u/r) = u by cash, show r*(1-u/r) = r-u by cash]

  apply le_of_tendsto_of_tendsto'
    ((s.limit (ha.mul (.pow hk x))).add (hk.mul_const g))
    (s.limit (ha.mul ((Rate.pow tu y).mul (.pow tv z))))
  intro n
  cash [hh n,P.ρpos n]

lemma Stable.equal {x y : Goods S K} {g : ℝ}
    (hp : s.Stable p)
    (h : ∀ a, s.raw (a*x) = s.raw (a*y) + g) :
    p x = p y + g := by
  have h1 := hp.binary (x := x) (g := -g) (y := y) (z := y) (fun a => by cash [h a])
  have h2 := hp.binary (x := y) (g := g) (y := x) (z := x) (fun a => by cash [h a])
  cash

lemma Stable.smul (hp : s.Stable p) [Finite X] (L : Layout S X)
    {T : X → K} (ht : T ≠ 0) {z : K} (hz : z ≠ 0) :
    p (pack L (smul_ne_zero hz ht)) = p (pack L ht) + s.k * log (s.v z) := by
  refine hp.equal (fun a => ?_)
  obtain ⟨Y,_,N,W,hw,rfl⟩ := presentation a
  let := Fintype.ofFinite X
  rw [pack_mul, pack_mul, raw_pack, raw_pack,
    show tmul W (z • T) = z • tmul W T by ext; simp [mul_left_comm]]
  exact s.q_smul _ (tmul_ne_zero hw ht) hz


lemma Stable.add (hp : s.Stable p) [Finite X] (L : Layout S X)
    {T U : X → K} (ht : T ≠ 0) (hu : U ≠ 0) (ha : T + U ≠ 0) :
    p (pack L ha) ≤ max (p (pack L ht)) (p (pack L hu)) + P.fee := by
  rw [← sub_le_iff_le_add, sub_eq_add_neg]
  refine hp.binary (fun a => ?_)
  obtain ⟨Y,_,N,W,hw,rfl⟩ := presentation a
  let := Fintype.ofFinite X
  have e : tmul W (T+U) = tmul W T + tmul W U := by ext; simp [mul_add]
  rw [pack_mul,pack_mul,pack_mul,raw_pack,raw_pack,raw_pack,e,← sub_eq_add_neg,
    sub_le_iff_le_add]
  exact s.q_add _ (tmul_ne_zero hw ht) (tmul_ne_zero hw hu)
    (e ▸ tmul_ne_zero hw ha)


omit [Fintype V] [Nonempty V] in
private lemma log_small {k : ℕ → ℕ} {r}
    (hk : Tendsto (fun n => P.ρ n * k n) P.ultra (𝓝 r)) :
    Tendsto (fun n => P.ρ n * log (k n+1)) P.ultra (𝓝 0) := by
  have h := (P.ρsmall.mul (hk.add P.ρsmall)).sqrt.const_mul 2
  simp only [zero_mul,Real.sqrt_zero,mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => mul_nonneg (P.ρpos n).le (Real.log_nonneg (by cash))) ?_
  intro n
  have l := Real.log_le_rpow_div (x := k n+1) (by cash) (ε := 1/2) (by cash)
  rw [← Real.sqrt_eq_rpow] at l
  cash [P.ρpos n, P.ρ n * √(k n+1) - √(P.ρ n * (P.ρ n * k n + P.ρ n)),
    P.ρ n * √(k n+1) + √(P.ρ n * (P.ρ n * k n + P.ρ n)), (P.ρ n)^2] over ℝ

lemma Stable.kernel (hp : s.Stable p) [Fintype S] [Nonempty S] [Fintype X] [Fintype Y]
    {L : Layout S X} {N : Layout S Y}
    {T : X → K} {U : Y → K} (ht : T ≠ 0) (hu : U ≠ 0)
    {f : X × Y → K} (hf : (L.prod N).Pure f)
    (h : ∀ x, ColumnBound s.v s.na 1 (fun y => f (x,y)))
    (hu' : ∀ y, U y = ∑ x, T x * f (x,y)) :
    p (pack N hu) ≤ p (pack L ht) := by
  rw [← bill_lot p, ← bill_lot p (pack L ht), ← add_zero (bill p _)]
  apply hp.one_way

  intro b hb r hr
  obtain ⟨a,ha⟩ := P.realize hb
  obtain ⟨k,hk⟩ := P.exists_rate hr.le
  rw [mul_zero,add_zero]
  let C := P.spread * (Fintype.card (X × Y) + bits Y * Fintype.card S : ℕ)
  have hlim := (s.limit (ha.mul (.pow hk (pack L ht)))).add ((log_small hk).const_mul C)
  rw [mul_zero,add_zero] at hlim
  apply le_of_tendsto_of_tendsto' (s.limit (ha.mul (.pow hk (pack N hu)))) hlim
  intro n
  obtain ⟨Z,_,R,W,hw,e⟩ := presentation (a n)
  rw [e, pack_pow, pack_pow, pack_mul, pack_mul, raw_pack, raw_pack]
  rw [mul_left_comm C, ← mul_add]
  exact mul_le_mul_of_nonneg_left (s.q_exchange ht hu hf h hu' (k n) R hw) (P.ρpos n).le

end Session
end OAI.NumberTheory.RankCircuits.PF
