module

public import OAI.NumberTheory.Transcendence.Modularity.Volume.Diamond
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Applications
public import OAI.NumberTheory.Transcendence.Modularity.Volume.GrowthPairing
public import OAI.NumberTheory.Transcendence.Modularity.Galois.Frob

/-! # Two slots of diamond variables per auxiliary prime

This file chooses diamond directions on the auxiliary panel
and proves quadratic recurrences for the trace in those directions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Volume.Growth

open Nat (Primes)
open Arith Arith.Local Pat

abbrev Slots (Q : Finset Primes) := Q × Bool

/-- Two slots with tame quotient generators, killing -1. -/
structure Pair (p : Primes) (u : ℕ) (Q : Finset Primes) where
  maps : Bool → Panel.Diamonds p u (Slots Q) Q
  gen : ∀ c q (h : q ∈ Q), ∃ x, maps c q h (GLq.rf q x) = Delta.gen (⟨q,h⟩, c)
  sign : ∀ c q (h : q ∈ Q), maps c q h (-1) = 1

variable {p : Primes} {u : ℕ} {Q : Finset Primes}

private theorem slot (q : Primes) (hq : q.val ≡ 1 [MOD p.val^(u+1)])
    (z : Delta p u (Slots Q)) :
    ∃ f : (ZMod q)ˣ →* Delta p u (Slots Q),
      (∃ x, f (GLq.rf q x) = z) ∧ f (-1) = 1 := by
  obtain ⟨r,hr⟩ := IsCyclic.exists_monoid_generator (α := (ZMod q)ˣ)
  obtain ⟨x,hx⟩ := GLq.surjective_rf q r
  have ord : p.val^(u+1) ∣ orderOf r := by
    rw [orderOf_eq_card_of_forall_mem_powers hr, Nat.card_eq_fintype_card,
      Fintype.card_units, ZMod.card]
    exact (Nat.modEq_iff_dvd' q.2.pos).mp hq.symm
  have hz := orderOf_dvd_of_pow_eq_one (Delta.pow_pow_eq_one z)
  have hz' := hz.trans ((pow_dvd_pow p.val u.le_succ).trans ord)
  have hr' : ∀ a, a ∈ Subgroup.zpowers r := by
    intro a
    obtain ⟨k,rfl⟩ := hr a
    exact ⟨k, zpow_natCast ..⟩
  let f := monoidHomOfForallMemZpowers hr' hz'
  have hf : f r = z := monoidHomOfForallMemZpowers_apply_gen ..
  refine ⟨f,⟨x, by rw [hx, hf]⟩, ?_⟩
  obtain ⟨k,hk⟩ := hr (-1)
  change r ^ k = -1 at hk
  have hk' : p.val^(u+1) ∣ 2*k :=
    ord.trans (orderOf_dvd_of_pow_eq_one (by rw [pow_mul', hk]; simp))
  rw [← hk, map_pow, hf, ← orderOf_dvd_iff_pow_eq_one]
  refine hz.trans ?_
  by_cases hp : p.val = 2
  · rw [← hp, pow_succ'] at hk'
    exact (mul_dvd_mul_iff_left p.2.ne_zero).mp hk'
  · exact (Nat.Coprime.pow_left u ((Nat.coprime_primes p.2 Nat.prime_two).mpr hp)).dvd_of_dvd_mul_left
      ((pow_dvd_pow p.val u.le_succ).trans hk')

theorem exists_pair (hQ : ∀ q ∈ Q, q.val ≡ 1 [MOD p.val^(u+1)]) :
    Nonempty (Pair p u Q) := by
  choose f hf hs using fun (c : Bool) q h =>
    slot (Q := Q) q (hQ q h) (Delta.gen (⟨q,h⟩, c))
  exact ⟨⟨f,hf,hs⟩⟩

abbrev Pair.aux (d : Pair p u Q) (P : Panel) :=
  P.tw Q (d.maps false) (d.maps true)
abbrev Pair.tw (d : Pair p u Q) (P : Panel) :=
  P.twSystems Q (d.maps false) (d.maps true)

variable [Packets] [Weighted] [GLq.Theory]
variable {P : Panel} {ρ : Res p} {e : Entry} {r : GR GQ (OBar p)}
variable (d : Pair p u Q)

private theorem art_vals (hf : P.Fresh p Q) (hρ : ρ.Good)
    (hr : e.Attached ρ r) {χ} (hh : (d.aux P χ).Hits p e)
    {q} (hq : q ∈ Q) (x : ℤ_[q]ˣ) :
    let σ := loc q (art q (GLq.uq q x))
    let y (c) := χ (d.maps c q hq (GLq.rf q x))
    (r.tr σ : Qpbar p) = y false + y true ∧
      ((r.det σ).val : Qpbar p) = y false * y true := by
  have hit := hh q
  rw [Pair.aux, Panel.tw_mem _ _ _ _ hq] at hit
  have hh' := hr.dia hρ (hf.ne hq) hit x (isArt_art _)
  constructor <;> apply (ιp p).injective
  · rw [map_add]; exact hh'.1
  · rw [map_mul]; exact hh'.2

/-- The auxiliary panel gives samples. -/
theorem Pair.sample (hf : P.Fresh p Q) (hρ : ρ.Good)
    (hr : e.Attached ρ r) (he : e.Residual ρ)
    {χ} (hh : (d.aux P χ).Hits p e)
    {x} (hm : e.m ≤ D x) (hi : e.i ≤ D x) :
    Sample ρ P x Q e r := by
  refine ⟨he,hr,hm,hi,fun q hq => ?_,fun q hq => ?_,fun q hq => ?_⟩
  · have hit := hh q
    rwa [Pair.aux, Panel.tw_out _ _ _ _ hq] at hit
  · have hit := hh q
    rw [Pair.aux, Panel.tw_mem _ _ _ _ hq] at hit
    refine ⟨_,_,u,?_,?_,hit⟩ <;> ext <;> rw [MonoidHom.pow_apply, Panel.character_pow] <;> rfl
  · have h := (art_vals d hf hρ hr hh hq (-1)).2
    have hu : GLq.uq q (-1) = -1 := Units.ext (by rw [GLq.val_uq]; simp)
    have hf' : GLq.rf q (-1) = -1 := Units.ext (by simp)
    simp only [hu,hf',d.sign,map_one,one_mul] at h
    exact Units.ext (Subtype.ext h)

variable {O : Type} [CommRing O] [Algebra O (OBar p)] [Algebra O (Qpbar p)]

/-- Trace formula. -/
def Formula {I J : Type} [Fintype I] {s : I → GR GQ (OBar p)}
    (μ : DChar p u J → I → ℕ)
    (τ : tester O s →ₗ[O] Lambda p u J O) : Prop :=
  ∀ χ x, Lambda.eval χ (τ x) =
    ∑ i, (2 : Qpbar p) * μ χ i * (tester.eval O s i x : Qpbar p)

omit [Packets] [Weighted] [GLq.Theory] in
private theorem quad {K : Type} [CommRing K] (y : Bool → K) (c : Bool) (m z : K) :
    y c ^ 2 * (m * z) = y c * (m * ((y false + y true) * z)) +
      m * (-(y false * y true) * z) := by cases c <;> ring

theorem Pair.recur (hf : P.Fresh p Q) (hρ : ρ.Good) (ht : P.Tame p)
    {I : Type} [Fintype I] {s : I → GR GQ (OBar p)}
    (hi : Function.Injective (algebraMap O (Qpbar p)))
    (e : I → Entry) (hr : ∀ i, (e i).Attached ρ (s i))
    {τ : tester O s →ₗ[O] Lambda p u (Slots Q) O}
    (hτ : Formula (fun χ i => (d.aux P χ).mult p (e i)) τ) (j : Slots Q) :
    ∃ a b, ∀ t, g j ^ 2 * τ t = g j * τ (a*t) + τ (b*t) := by
  rcases j with ⟨⟨q,hq⟩,c⟩
  obtain ⟨x,hx⟩ := d.gen c q hq
  let σ := loc q (art q (GLq.uq q x))
  refine ⟨tester.tr _ s σ, -tester.det _ s σ, fun t => ?_⟩
  refine Lambda.ext_of_eval (Qpbar p) hi (fun χ => ?_)
  rw [map_add,map_mul,map_pow,map_mul,g,Lambda.eval_diamond,hτ χ,hτ χ,hτ χ,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hm : (d.aux P χ).mult p (e i) = 0
  · simp [hm]
  have hh : (d.aux P χ).Hits p (e i) :=
    (ht.tw _ _ _).mult_pos.mp (Nat.pos_of_ne_zero hm)
  obtain ⟨ht',hd'⟩ := art_vals d hf hρ (hr i) hh hq x
  rw [map_mul,map_mul,map_neg,tester.eval_tr,tester.eval_det]
  push_cast
  rw [ht',hd',← hx]
  exact quad (fun c => χ (d.maps c q hq (GLq.rf q x))) c _ _

end OAI.NumberTheory.Transcendence.Modularity.Volume.Growth
