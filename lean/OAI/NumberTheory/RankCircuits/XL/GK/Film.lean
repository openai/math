module

public import OAI.NumberTheory.RankCircuits.XL.GK.Amplify

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Analytic Analytic.FieldChart
open scoped LaurentSeries PowerSeries
open PowerSeries hiding X

open Finset

def Paid (b n : ℕ) : Prop := ∀ q : Primes, q.val ∣ n → q.val < b

open Classical in
private def paid (b n m : ℕ) : Finset ℕ := (Ico n m).filter (Paid b)

private lemma paid_bound {m H : ℕ} (hm : m ≤ 2^H) (b : ℕ) :
    (paid b 1 m).card ≤ (H+1)^b := by
  classical
  let S := paid b 1 m
  have hn (n : ↥S) : n.val ≠ 0 := Nat.ne_zero_of_lt
    (mem_Ico.mp (mem_filter.mp n.property).1).1

  have flag (n : ↥S) (p : ℕ) (h : n.val.factorization p ≠ 0) : p.Prime ∧ p < b := by
    have hs := Finsupp.mem_support_iff.mpr h
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hs
    exact ⟨hs.1,(mem_filter.mp n.property).2 ⟨p,hs.1⟩ hs.2.1⟩
  let f (n : ↥S) (i : Fin b) : Fin (H+1) := ⟨n.val.factorization i.val, by
    by_cases z : n.val.factorization i.val = 0
    · simp [z]
    refine Nat.lt_succ_iff.mpr (Nat.factorization_le_of_le_pow
      ((mem_Ico.mp (mem_filter.mp n.property).1).2.le.trans (hm.trans ?_)))
    gcongr; exact (flag n _ z).1.two_le⟩
  have inj : Function.Injective f := by
    intro x y e
    refine Subtype.ext (Nat.eq_of_factorization_eq (hn x) (hn y) fun p => ?_)
    by_cases h : p < b
    · exact congrArg Fin.val (congrFun e ⟨p,h⟩)
    have z (n : ↥S) : n.val.factorization p = 0 := by
      by_contra a; exact h (flag n p a).2
    rw [z,z]
  simpa using Fintype.card_le_of_injective f inj

private lemma fiber_cost {G A : Type*} [AddGroup G] [Finite A]
    (S : Finset G) (code : S → A) {P : G → Prop}
    (h : ∀ x y : ↥S, code x = code y → P (x.val-y.val))
    {m : ℕ} (bound : ∀ T : Finset G, (∀ x ∈ T, P x) → T.card ≤ m) :
    S.card ≤ Nat.card A * m := by
  classical
  cases nonempty_fintype A
  rw [Nat.card_eq_fintype_card,← card_univ, ← smul_eq_mul,← sum_const]
  have e := sum_card_fiberwise_eq_card_filter univ univ code
  rw [filter_true_of_mem (by simp),card_univ,Fintype.card_coe] at e
  rw [← e]
  apply sum_le_sum
  intro a _
  let t := univ.filter (fun x => code x = a)
  change t.card ≤ m
  rcases t.eq_empty_or_nonempty with z | ⟨y,hy⟩
  · simp [z]
  let f : S ↪ G := ⟨fun x => x.val-y.val,
    fun _ _ e => Subtype.ext (sub_left_inj.mp e)⟩
  rw [← card_map (f:=f)]
  apply bound
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
  exact h z y ((mem_filter.mp hz).2.trans (mem_filter.mp hy).2.symm)

private lemma tuple_cost {G ι A : Type*} [Finite ι]
    (S : Finset G) (f : G → ι → A) (hinj : Set.InjOn f ↑S)
    {m : ℕ}
    (bound : ∀ i, ∀ T : Finset A, (∀ y ∈ T, ∃ x ∈ S, f x i = y) → T.card ≤ m) :
    S.card ≤ m ^ Nat.card ι := by
  classical
  cases nonempty_fintype ι
  let T (i : ι) := S.image (fun x => f x i)
  let s := Fintype.piFinset T
  have sub : S.image f ⊆ s := by
    intro _ hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact Fintype.mem_piFinset.mpr fun _ => mem_image.mpr ⟨x,hx,rfl⟩
  rw [← card_image_iff.mpr hinj]
  refine (card_le_card sub).trans ?_
  unfold s; rw [Fintype.card_piFinset,Nat.card_eq_fintype_card,← card_univ, ← prod_const]
  exact Finset.prod_le_prod fun i _ => bound i _ fun _ hy => mem_image.mp hy

private def Costs {G : Type*} (P : G → Prop) (m : ℕ) : Prop :=
  ∀ S : Finset G, (∀ x ∈ S, P x) → S.card ≤ m

private lemma reel {G : Type*} {P : ℕ → G → Prop} {M H : ℕ} (b : ℕ)
    (hm : 0 < M) (hm' : M ≤ 2^H)
    {tail : ℕ} (ht : Costs (P M) tail)
    (free : ∀ n : ℕ, 0 < n → ∀ q : Primes, b ≤ q.val → q.val ∣ n →
      ∀ x, P n x → P (n+1) x)
    {price : ℕ} (hp : 0 < price)
    (step : ∀ n : ℕ, 0 < n → ∀ c, Costs (P (n+1)) c → Costs (P n) (price*c)) :
    Costs (P 1) (price ^ ((H+1)^b) * tail) := by
  classical
  have aux (n) (hn : n ≤ M) (npos : 0 < n) :
      Costs (P n) (price ^ (paid b n M).card * tail) := by
    induction hn using Nat.decreasingInduction with
    | self => simpa [paid]
    | of_succ n hn ih =>
      specialize ih (by omega)
      have e : Ico n M = insert n (Ico (n+1) M) := by
        ext x; simp; omega
      unfold paid
      rw [e,filter_insert]
      split
      · rw [card_insert_of_notMem (by simp),pow_succ',mul_assoc]
        exact step n npos _ ih
      · rename_i h
        unfold Paid at h
        push Not at h
        obtain ⟨q,hq,hb⟩ := h
        exact fun S hs => ih S (fun x hx => free n npos q hb hq x (hs x hx))
  intro S hs
  refine (aux 1 hm (by decide) S hs).trans ?_
  gcongr
  exact paid_bound hm' b

lemma film [Canvas] {p : Primes} {N : ℕ} [NeZero N] (hn : 10 ≤ N) (hp : p.val ≤ N)
    {L : Subfield ℂ} [NumberField L] (hl : HasRoots L N)
    (d : ∃ D, Lamp L N D)
    {G ι : Type*} [AddGroup G] [Finite ι]
    (P : G → Prop) (w : G → ι → V p)
    (sub : ∀ x y, P x → P y → P (x-y))
    (ws : ∀ x y i, w (x-y) i = w x i - w y i)
    (inj : ∀ x y, P x → P y → (∀ i, w x i = w y i) → x = y)
    (seen : ∀ x, P x → ∀ i, Seen L N (w x i))
    (b : ℕ)
    (free : ∀ n : ℕ, 0 < n → ∀ q : Primes, b ≤ q.val → q.val ∣ n →
      ∀ x, P x → (∀ i, Hidden N n (w x i)) → ∀ i, Hidden N (n+1) (w x i))
    {H : ℕ} (hh : N^10 ≤ 2^H)
    (S : Finset G) (hs : ∀ x ∈ S, P x) :
    S.card ≤ p.val ^ ((dim L * (H+1)^b + (1+N*29+dim L))*Nat.card ι) := by
  have pc := p.prop.two_le
  let Q (n) (x) := P x ∧ ∀ i, Hidden N n (w x i)
  let tail := p.val ^ (1+N*29+dim L)
  have t : 2*N^29*dim L ≤ tail := by
    rw [show tail = _ from pow_add .., pow_add,pow_one,pow_mul]
    have h (n : ℕ) : n ≤ p.val ^ n := (Nat.lt_pow_self pc).le
    gcongr
    all_goals exact h _
  have ht : Costs (Q (N^10)) (tail ^ Nat.card ι) := by
    intro T hT
    refine tuple_cost T w (fun x hx y hy h =>
      inj x y (hT x hx).1 (hT y hy).1 (congrFun h)) ?_
    intro i U hU
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine (amplified hn hp hl d (Subtype.val : U → V p)
      Subtype.val_injective ?_ ?_).trans t
    · rintro ⟨y,hy⟩
      obtain ⟨x,hx,rfl⟩ := hU y hy
      exact seen x (hT x hx).1 i
    · rintro ⟨y,hy⟩
      obtain ⟨x,hx,rfl⟩ := hU y hy
      exact (hT x hx).2 i
  rw [add_mul,mul_right_comm (dim L),pow_add,pow_mul _ _ ((H+1)^b),
    pow_mul _ (1+N*29+dim L)]
  refine reel b (NeZero.pos _) hh ht (fun n nn q hq dn x hx =>
    ⟨hx.1, free n nn q hq dn x hx.1 hx.2⟩)
    (pow_pos p.prop.pos _) ?_ S (fun x hx => ⟨hs x hx, fun i =>
      let ⟨_,fine,_⟩ := seen x (hs x hx) i
      fine.start (by omega) hl⟩)
  intro n nn c hc T hT
  choose r read code spells using fun (x : ↥T) i =>
    let ⟨_,fine,_⟩ := seen x (hT x x.property).1 i
    fine.digit (by omega) hl nn ((hT x x.property).2 i)

  have : Finite (Alphabet L p.val) := Nat.finite_of_card_ne_zero (by
    rw [card_Alphabet]; exact pow_ne_zero _ p.prop.ne_zero)
  rw [pow_mul,dim,← card_Alphabet, ← Nat.card_fun]
  refine fiber_cost T code (fun x y e =>
    ⟨sub _ _ (hT _ x.property).1 (hT _ y.property).1, ?_⟩) hc
  intro i
  rw [ws]
  exact (read x i).grow_sub (read y i) nn
    (spellsNear_close (spells x i) (by rw [e]; exact spells _ _))

/-- Constants for the final estimate, allowing automatic weakening from `film`. -/
lemma envelope_cash (p : Primes) (B k b slots : ℕ) :
    ∃ C : ℕ, ∀ r N d : ℕ, N ≤ B*p.val^r → d ≤ k*N → ∃ H : ℕ, N^10 ≤ 2^H ∧
      (d * (H+1)^b + (1+N*29+d))*slots ≤ C*p.val^r*(r+1)^C := by
  let h := (B+p.val)*10+1
  let C := (k*B*h^b + (1+B*29+k*B))*slots
  refine ⟨max C b, fun r N d hn hd => ?_⟩
  let H := (B+p.val*r)*10
  have hl : H+1 ≤ h*(r+1) := by dsimp [h,H]; nlinarith
  have op : 1 ≤ p.val^r := pow_pos p.prop.pos r
  have or : 0 < (r+1)^b := by positivity
  refine ⟨H, ?_, ?_⟩
  · dsimp [H]
    rw [pow_mul,pow_add,pow_mul]
    gcongr
    refine hn.trans ?_
    gcongr <;> exact (Nat.lt_pow_self (by decide)).le
  · have kd : d ≤ k*(B*p.val^r) := hd.trans (Nat.mul_le_mul_left _ hn)
    calc
      _ ≤ ((k*(B*p.val^r)) * (h*(r+1))^b + (p.val^r+B*p.val^r*29+
        k*(B*p.val^r))*((r+1)^b))*slots := by
          gcongr
          apply le_trans _ (Nat.le_mul_of_pos_right _ or)
          gcongr
      _ = C*p.val^r*(r+1)^b := by unfold C; rw [mul_pow h]; ring
      _ ≤ _ := by gcongr <;> simp

end OAI.NumberTheory.RankCircuits.XL.GK
