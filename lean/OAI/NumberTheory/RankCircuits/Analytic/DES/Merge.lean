module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Cuts
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Batches
public import OAI.NumberTheory.RankCircuits.Place.Inertia

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Tally
open scoped BigOperators

/-- Test rectangle of primes and powers for an incoming band. -/
structure Cut where
  ps : Finset Nat.Primes
  js : Finset ℕ+

def Cut.unram (c : Cut) (K : Type) [Field K] [NumberField K] : Finset Nat.Primes :=
  c.ps.filter fun p => ¬ (p.val : ℤ) ∣ discr K

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {S : Scene} {P : Setup F S}
  (ι : K →+* F)
  {α I : Type}

def paint (σ : Gal(K/ℚ)) : K →+* F := ι.comp σ.toAlgHom.toRingHom

/-- Frobenius shift. -/
def step [IsGalois ℚ K] {p : Nat.Primes} (v : FinEmb F p) (j : ℕ+) :=
  frobeniusAt (v.comp ι)^j.val

variable [IsGalois ℚ K]

/- Indicator of a color match. -/
open scoped Classical in
def matchFee (g σ τ : Gal(K/ℚ)) : ℝ :=
  if g * σ = τ then 1 else 0

def slice (c : Cut) (A B : Band) {p : Nat.Primes} (v : FinEmb F p) (σ τ : Gal(K/ℚ)) :=
  log p.val * ∑ j ∈ c.js, matchFee (step ι v j) σ τ * A.overlapMu B ((p.val : ℝ)^j.val)

def saving (c : Cut) (A B : Band) (σ τ : Gal(K/ℚ)) :=
  ∑ p ∈ c.unram K, 𝔼 v : FinEmb F p, slice ι c A B v σ τ

omit [NumberField F] in
lemma hit {p : Nat.Primes} (v : FinEmb F p) (j : ℕ+) (σ τ : Gal(K/ℚ))
    (h : step ι v j * σ = τ) (a : 𝓞 K) :
    ‖v (paint ι τ a) - v (paint ι σ a) ^ (p.val ^ j.val)‖ < 1 := by
  subst τ
  have e := pad_frob_iter (v.comp ι) j.val (σ • a)
  rw [← map_pow] at e
  have := (mem_padCenter _ _).mp (Ideal.Quotient.eq.mp e)
  change ‖(v.comp ι) ((step ι v j * σ) a - σ a ^ (p.val ^ j.val))‖ < 1 at this
  rw [map_sub, map_pow] at this
  exact this

omit [NumberField F] in
lemma collect (c : Cut) (A B : Band) {p : Nat.Primes} (v : FinEmb F p) (σ τ : Gal(K/ℚ)) :
    ∃ J : Finset ℕ,
      (∀ j ∈ J, 0 < j) ∧
      (∀ j ∈ J, ∀ a : 𝓞 K, ‖v (paint ι τ a) - v (paint ι σ a) ^ (p.val ^ j)‖ < 1) ∧
      slice ι c A B v σ τ = log p.val *
        ∑ j ∈ J, A.overlapMu B ((p.val : ℝ)^j) := by
  classical
  refine ⟨(c.js.filter (fun j => step ι v j * σ = τ)).map
    ⟨fun j : ℕ+ => j.val,Subtype.val_injective⟩, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hj
    exact k.pos
  · intro j hj
    obtain ⟨k,h,rfl⟩ := Finset.mem_map.mp hj
    exact hit ι v k σ τ (Finset.mem_filter.mp h).2
  · simp [Finset.sum_filter, slice, matchFee, ite_mul]
    left
    exact Finset.sum_congr rfl fun _ _ => rfl

structure Ordered (b : ℝ → Band) (t : Finset ℝ) : Prop where
  ratio : ∀ i ∈ t, (b i).b ≤ 2*(b i).a
  sep : ∀ i ∈ t, ∀ j ∈ t, i < j → (b i).b < (b j).a

lemma Ordered.subset {b : ℝ → Band} {t u : Finset ℝ}
    (h : Ordered b t) (g : u ⊆ t) : Ordered b u :=
  ⟨fun _ i => h.ratio _ (g i), fun _ i _ j => h.sep _ (g i) _ (g j)⟩

def orderTotal (m : ℝ → ℕ) (t : Finset ℝ) (j : ℝ) := m j + ∑ i ∈ t, m i

/-- Sufficient conditions at one merge. -/
structure Ready (K : Type) [Field K] [NumberField K] (b : ℝ → Band) (m : ℝ → ℕ)
    (t : Finset ℝ) (j : ℝ) (c : Cut) (s w : ℝ) : Prop where
  sorted : Ordered b (insert j t)
  above : ∀ i ∈ t, i < j
  pos : 0 < s
  depth : ∀ p ∈ c.unram K, orderTotal m t j * log p.val < s * (b j).a
  wide : ∃ T ≤ exp w, Safe K (radix (c.unram K) (orderTotal m t j)) T

def paid (K : Type) [Field K] [NumberField K] (w j : ℝ) : ℝ :=
  finrank ℚ K * (w + j + 2*exp (-j) - rdLog K / 2)

def point (s : ℝ) (x : Batch P K) := x.h - s * x.e

variable [Laws P] [Spectrum.WAPI] [Rebates P]
variable {b : ℝ → Band} {m : ℝ → ℕ} {t : Finset ℝ} {j : ℝ} {c : Cut} {s w : ℝ}
  (σ : ℝ → Gal(K/ℚ))

omit [Laws P] in
lemma sale_ready (r : Ready K b m t j c s w)
    (x : Desk P α) (f g : α → I → 𝓞 K)
    (hf : ∀ i ∈ t, ∀ l, PowerTag (paint ι (σ i)) (b i) (m i) x (fun a => f a l))
    (hg : ∀ l, PowerTag (paint ι (σ j)) (b j) (m j) x (fun a => g a l))
    (p : Nat.Primes) (hp : p ∈ c.unram K) :
    Sale x (f-g) s (orderTotal m t j) p (fun v =>
      ∑ i ∈ t, m i * (m j : ℝ) * slice ι c (b i) (b j) v (σ i) (σ j)) := by
  intro y carry v l
  have hj := Finset.mem_insert_self j t
  have hi (i : t) : i.val ∈ insert j t := Finset.mem_insert_of_mem i.property
  choose J pos hit price using fun i => collect ι c (b i) (b j) v (σ i) (σ j)
  beta_reduce
  rw [← Finset.sum_attach]
  simp_rw [price]
  have rebate := Rebates.rebate (P := P) K p (Finset.mem_filter.mp hp).2 v
  convert! rebate.multi y (fun i : t => b i) (b j)
    (fun i => r.sorted.ratio _ (hi i)) (r.sorted.ratio _ hj)
    (fun i k ne => (lt_or_gt_of_ne (fun e => ne (Subtype.ext e))).imp
      (r.sorted.sep _ (hi i) _ (hi k))
      (r.sorted.sep _ (hi k) _ (hi i)))
    (fun i => r.sorted.sep _ (hi i) _ hj (r.above _ i.property))
    (fun i => m i) (m j) (fun i => paint ι (σ i)) (paint ι (σ j))
    (fun a => f a l) (fun a => g a l)
    (fun i => (hf i i.property l).carry (carry.comp (fun a => f a l)))
    ((hg l).carry (carry.comp (fun a => g a l)))
    (orderTotal m t j) (by simp [orderTotal, Finset.sum_attach])
    s r.pos (r.depth p hp)
    (fun i => J i) (fun i => pos _) (fun i => hit _) using 1
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by cash

lemma merge_common [Fintype I] [Nonempty I] (r : Ready K b m t j c s w)
    (x y : Batch.On P K I) (cx : x.batch.Cube w) (cy : y.batch.Cube (w+j))
    (tx : ∀ i ∈ t, x.batch.Tagged (paint ι (σ i)) (b i) (m i))
    (ty : y.batch.Tagged (paint ι (σ j)) (b j) (m j)) :
    ∃ z : Batch P K,
      z.Cube w ∧
      (∀ i ∈ insert j t, z.Tagged (paint ι (σ i)) (b i) (m i)) ∧
      point s z ≤ point s x.batch + point s y.batch + s * paid K w j -
        ∑ i ∈ t, m i * (m j : ℝ) * saving ι c (b i) (b j) (σ i) (σ j) := by
  let d := x.desk.pair y.desk
  let f (a : x.α × y.α) := x.signal a.1
  let g (a : x.α × y.α) := y.signal a.2
  have tf (i) (hi : i ∈ t) (l) :
      PowerTag (paint ι (σ i)) (b i) (m i) d (fun a => f a l) :=
    (tx i hi l).carry ((x.desk.carry_fst y.desk).comp fun a => x.signal a l)
  have tg (l) : PowerTag (paint ι (σ j)) (b j) (m j) d (fun a => g a l) :=
    (ty l).carry ((x.desk.carry_snd y.desk).comp fun a => y.signal a l)
  obtain ⟨T,ht,safe⟩ := r.wide
  have bd : ∀ a l σ, |har σ ((f-g) a l)| ≤ (exp w + exp (w+j)) / 2 := by
    intro a l σ
    change |har σ (x.batch.signal a.1 l - y.batch.signal a.2 l)| ≤ _
    rw [map_sub]
    cash [cx a.1 l σ, cy a.2 l σ]
  have wide : exp w + exp (w+j) + T ≤ exp (w+j + 2*exp (-j)) := by
    rw [exp_add (w+j), exp_add, exp_neg]
    cash [exp_pos w, exp_pos j, add_one_le_exp (2*(exp j)⁻¹)]
  let gain p (v : FinEmb F p) :=
    ∑ i ∈ t, m i * (m j : ℝ) * slice ι c (b i) (b j) v (σ i) (σ j)
  obtain ⟨k,carry,hv,h0,hpot⟩ := cuts d (f-g) r.pos.le _ _ gain
    (sale_ready ι σ r d f g tf tg) bd ⟨T,safe,wide⟩
  obtain ⟨z,hz,_⟩ := k.image_batch f
  refine ⟨z.batch,hz.cube (fun a => cx a.1),?_,?_⟩
  · intro i hi
    apply hz.tagged
    intro l
    rcases Finset.mem_insert.mp hi with e | hi
    · subst i
      exact ((tg l).carry (carry.comp fun a => g a l)).of_vanish_sub (hv.comp fun v => v l)
    exact (tf i hi l).carry (carry.comp fun a => f a l)
  have he : k.e ≤ k.H f := by
    rw [← add_zero (k.H f), ← h0]
    refine H_pair k id _ _ fun a b h h' => Prod.ext (x.inj h) (y.inj ?_)
    change f a - _ = f b - _ at h'
    rwa [h, sub_right_inj] at h'
  have sum : (∑ p ∈ c.unram K, 𝔼 v, gain p v) =
      ∑ i ∈ t, m i * (m j : ℝ) * saving ι c (b i) (b j) (σ i) (σ j) := by
    unfold gain saving
    focus_sum +swap [t.sum]
    intro
    focus_sum; intro; focus_sum; intro; rfl
  rw [sum] at hpot
  have hd : pot s d ≤ pot s x.desk + pot s y.desk := by
    cash [x.desk.ht_pair y.desk, x.desk.e_pair y.desk] unfold [pot]
  have n : 0 < (Fintype.card I : ℝ) := by positivity
  have scale (u : Batch.On P K I) :
      (Fintype.card I : ℝ) * point s u.batch = pot s u.desk := by
    change (Fintype.card I : ℝ) * (u.desk.ht / Fintype.card I - s * (u.desk.e / Fintype.card I)) = _
    cash unfold [pot]
  have hz' : Fintype.card I * point s z.batch ≤ pot s k := by
    have : (Fintype.card I : ℝ) * z.batch.e = k.H f := by cash only [n,hz.e]
    cash only [n,this,hz.h,r.pos,he] unfold [pot,point]
  cash only [n,hz',scale x,scale y,hd,hpot] unfold [paid]

lemma merge (r : Ready K b m t j c s w)
    (x y : Batch P K) (cx : x.Cube w) (cy : y.Cube (w+j))
    (tx : ∀ i ∈ t, x.Tagged (paint ι (σ i)) (b i) (m i))
    (ty : y.Tagged (paint ι (σ j)) (b j) (m j)) :
    ∃ z : Batch P K,
      z.Cube w ∧
      (∀ i ∈ insert j t, z.Tagged (paint ι (σ i)) (b i) (m i)) ∧
      point s z ≤ point s x + point s y + s * paid K w j -
        ∑ i ∈ t, m i * (m j : ℝ) * saving ι c (b i) (b j) (σ i) (σ j) := by
  have hx := x.copy_spread (Equiv.refl (x.I × y.I))
  have hy := y.copy_spread (Equiv.prodComm x.I y.I)
  obtain ⟨z,c,t,h⟩ := merge_common ι σ r
    (x.spread (Equiv.refl (x.I × y.I))) (y.spread (Equiv.prodComm x.I y.I))
    (hx.cube cx) (hy.cube cy)
    (fun i hi => hx.tagged (tx i hi)) (hy.tagged ty)
  exact ⟨z,c,t,h.trans (by cash only [hx.e,hx.h,hy.e,hy.h] unfold [point])⟩

end OAI.NumberTheory.RankCircuits.DES
