module

public import OAI.NumberTheory.Langlands.Tensor.CalibrationAPI
public import OAI.NumberTheory.Langlands.Tensor.EnvelopeAPI
public import OAI.NumberTheory.Langlands.Tensor.WidthAPI
public import OAI.NumberTheory.Langlands.Tensor.PlacementAPI
import OAI.NumberTheory.Langlands.Tensor.Box
import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Copy
import OAI.NumberTheory.Langlands.Tensor.Test.Relabel
import OAI.NumberTheory.Langlands.Tensor.ComparisonCompact
import OAI.NumberTheory.Langlands.Tensor.WidthBasic
import OAI.NumberTheory.Langlands.Tensor.GaussianMore
import OAI.NumberTheory.Langlands.Tensor.Price.Translation
import OAI.NumberTheory.Langlands.Tensor.Sums
import OAI.NumberTheory.Langlands.Tensor.TopologyContinuity
import OAI.NumberTheory.Langlands.WeightSum

/-!
# Calibration by parity checks

P1 `tensor:adelic`. Goal: for any single tensor over the number field,
produce local prices (arbitrary finite list of places, one scale each)
with

* admissibility: domination by geometric price plus norm, incl.
  inherited operator cost bounds;
* calibration: diagonal widths agree;
* deficit: weighted sum of deficits from the upper bound (normalized
  by the local scale) bounded by height.

This is `Calibration.single` at the end. We follow the parity method
including use of an envelope.

1. Packing savings: if a tensor partitions into isomorphic boxes
   each as expensive geometrically as the whole, get admissible
   prices with an **improved** deficit budget — the height of a part.
2. Decoding lemma: a price lower bound for sparse tensors in terms
   of reading layouts.
3. Parity checks on shared-label tensors give packings on translated
   products; here we verify the geometric cost by decoding.
4. Applying this to products including many diagonals yields calibrated
   prices in a compact limit.
-/

noncomputable section

/-!
## Packing savings

If a tensor can be partitioned into m boxes of entries, all isomorphic
and as expensive geometrically as the whole, we claim an improved gap
budget with saving log(m)/2. This file: combinatorial definitions.
-/

namespace OAI.NumberTheory.Langlands.Tensor.Calibration

variable {X K : Type} [Field K]

/-- Partition t into boxes indexed by J, each a copy of u. -/
structure Partition {α β} (A : Format X α) (t : α → K)
    (B : Format X β) (u : β → K) (J : Type) where
  e : J × β ≃ α
  coeff : ∀ j b, t (e (j,b)) = u b
  fmt : ∀ j x a b, A.eqAt x (e (j,a)) (e (j,b)) ↔ B.eqAt x a b
  box : ∀ j, A.IsBox (Set.range (fun b => e (j,b)))

/-- Realizable saving. -/
def Packs (H : Price X K) (x : Test X K) (r : ℝ) : Prop :=
  ∃ (α β J : Type) (_ : Finite α) (_ : Finite β) (_ : Finite J) (_ : Nonempty J)
    (A : Format X α) (t : α → K) (B : Format X β) (u : β → K)
    (_ : Partition A t B u J),
    A.IsFull ∧ Test.mk A t = x ∧ H.eval A t ≤ H.eval B u ∧
      Real.log (Nat.card J) / 2 = r

namespace Partition

variable {α β J α' β' J' : Type}
  {A : Format X α} {B : Format X β} {t : α → K} {u : β → K}
  {A' : Format X α'} {B' : Format X β'} {t' : α' → K} {u' : β' → K}

def refl (A : Format X α) (t : α → K) : Partition A t A t Unit where
  e := Equiv.punitProd α
  coeff _ _ := rfl
  fmt _ _ _ _ := Iff.rfl
  box _ a _ := ⟨a,rfl⟩

def prod (p : Partition A t B u J) (q : Partition A' t' B' u' J') :
    Partition (A.prod A') (outer t t') (B.prod B') (outer u u') (J × J') where
  e := (Equiv.prodProdProdComm _ _ _ _).trans (p.e.prodCongr q.e)
  coeff j b := congrArg₂ (· * ·) (p.coeff j.1 b.1) (q.coeff j.2 b.2)
  fmt j x a b := and_congr (p.fmt j.1 x a.1 b.1) (q.fmt j.2 x a.2 b.2)
  box j a h := by
    obtain ⟨b,hb⟩ := p.box j.1 a.1 fun x => by
      obtain ⟨_, ⟨c,rfl⟩, hc⟩ := h x
      exact ⟨_,⟨c.1,rfl⟩,hc.1⟩
    obtain ⟨d,hd⟩ := q.box j.2 a.2 fun x => by
      obtain ⟨_, ⟨c,rfl⟩, hc⟩ := h x
      exact ⟨_,⟨c.2,rfl⟩,hc.2⟩
    exact ⟨(b,d), Prod.ext hb hd⟩

def pow (p : Partition A t B u J) (n : ℕ) :
    Partition (A.pow n) (tpow t n) (B.pow n) (tpow u n) (Fin n → J) where
  e := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => J) (fun _ => β)).symm.trans
    (Equiv.arrowCongr (Equiv.refl _) p.e)
  coeff j b := by
    change tpow t n (fun i => p.e (j i,b i)) = _
    simp only [tpow, tpi, p.coeff]
  fmt j x a b := forall_congr' fun i => p.fmt (j i) x (a i) (b i)
  box j a h := by
    choose b hb using fun i => p.box (j i) (a i) fun x => by
      obtain ⟨_, ⟨c,rfl⟩, hc⟩ := h x
      exact ⟨_,⟨c i,rfl⟩,hc i⟩
    exact ⟨b, funext hb⟩

theorem cost {H : Price X K} {τ} [Finite α] [Finite β] (p : Partition A t B u J)
    (hh : H.MatrixLaw τ) (z : α → K) (j : J) :
    H.eval B (fun b => z (p.e (j,b))) ≤ H.eval A z := by
  let f : β ↪ α := ⟨fun b => p.e (j,b), fun _ _ h => congrArg Prod.snd (p.e.injective h)⟩
  change H.eval B (z ∘ f) ≤ _
  rw [← show A.pull f = B from Format.ext (p.fmt j)]
  exact hh.box_pull f (p.box j) z

end Partition
theorem full_pi {ι : Type} [Finite ι] {α : ι → Type} {A : ∀ i, Format X (α i)}
    (h : ∀ i, (A i).IsFull) : (Format.pi A).IsFull := by
  intro x a b
  choose c h₁ h₂ using fun i => h i x (a i) (b i)
  exact ⟨c,h₁,fun y hy i => h₂ i y hy⟩

theorem packs_trivial (H : Price X K) (x : Test X K) : Packs H x 0 := by
  have : ∀ {α} [Finite α] (A : Format X α) (t : α → K), A.IsFull → Packs H (Test.mk A t) 0 :=
    fun {α} _ A t h => ⟨α, α, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
      A, t, A, t, .refl A t, h, rfl, le_rfl, by simp⟩
  induction x using Test.ind with
  | _ A t =>
    rw [A.on_support.encodes_code.mk]
    exact this _ _ (Format.isFull_legs _)

variable {H : Price X K} {τ : Tariff K}

theorem Packs.mul (hh : H.WeakLaw τ) {x y} {r s} (p : Packs H x r) (q : Packs H y s) :
    Packs H (x * y) (r + s) := by
  obtain ⟨α,β,J, _,_,_,_, A,t,B,u,P,h,rfl,l,rfl⟩ := p
  obtain ⟨α',β',J', _,_,_,_, A',t',B',u',Q,h',rfl,l',rfl⟩ := q
  refine ⟨α × α', β × β', J × J', inferInstance, inferInstance, inferInstance, inferInstance,
    A.prod A', outer t t', B.prod B', outer u u', P.prod Q, ?_, (Test.mk_mul ..).symm, ?_, ?_⟩
  · intro x a b
    obtain ⟨c,ha,hb⟩ := h x a.1 b.1
    obtain ⟨d,ha',hb'⟩ := h' x a.2 b.2
    exact ⟨(c,d), ⟨ha,ha'⟩, fun y hy => ⟨hb y hy,hb' y hy⟩⟩
  · unfold outer
    rw [hh.prod, hh.prod]
    exact add_le_add l l'
  · rw [Nat.card_prod, Nat.cast_mul, Real.log_mul _ _, add_div]
    all_goals exact_mod_cast Nat.card_pos.ne'

theorem packs_prod (hh : H.WeakLaw τ) {I : Type} {x : I → Test X K} {r : I → ℝ}
    (p : ∀ i, Packs H (x i) (r i)) (s : Finset I) :
    Packs H (∏ i ∈ s, x i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using packs_trivial H 1
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi]; exact (p i).mul hh ih


end OAI.NumberTheory.Langlands.Tensor.Calibration

/-!
## Gap budget with packing savings

P1 (`tensor:checks` method, variant). Produce envelope witnesses
for a tensor that admits a packing. We apply the height condition
to one part. First split a power of the whole tensor at each place
into a cheap tensor plus an error. Then at each place, restrict to
the best part to get an analogous split for the same power of the
part tensor; this automatically adjusts the norm bound by the
required amount. Thus the deficit budget has the smaller height.

For producing splits from envelope decomposition costs, we save
a step by using high soft parameters instead of word grouping
("short decompositions") — each piece will be cheap either for
geometry or for the norm, relative to suitable soft weights.
-/

namespace OAI.NumberTheory.Langlands.Tensor.Calibration

open Langlands

open Filter Topology Price

variable {X K α β J : Type} [Field K] [Finite α] [Finite β]
  {H q : Price X K} {τ : Tariff K}

/-- Admissible local prices prior to calibrating their widths. -/
def Admit (H : Price X K) (τ : Tariff K) (q : Price X K) : Prop :=
  q.WeakLaw τ ∧ q.DominatedBy H (.id _) τ

def normPrice (τ : Tariff K) : Price X K :=
  Test.lift (fun _ t => τ.vec t)
    (fun f h => τ.vec_pad f h.injective h.coeff h.zero)

def start (H : Price X K) (τ : Tariff K) : Price X K :=
  fun x => H x + normPrice τ x

theorem normPrice_mk (τ : Tariff K) (A : Format X α) (t : α → K) :
    normPrice τ (Test.mk A t) = τ.vec t := Test.lift_mk ..

theorem start_eval (H : Price X K) (τ : Tariff K) (A : Format X α) (t : α → K) :
    (start H τ).eval A t = H.eval A t + τ.vec t :=
  congrArg (H.eval A t + ·) (normPrice_mk ..)

theorem start_cost {A : Format X α} {B : Format X β} {M : Matrix β α K} {c}
    (h : H.CostLE A B M c) :
    (start H τ).CostLE A B M (c + τ.op M) := by
  intro γ _ C t
  rw [start_eval, start_eval, add_add_add_comm _ _ c]
  exact add_le_add (h C t) ((τ.vec_act _ _).trans_eq (add_comm ..))

theorem start_matrix (h : H.WeakLaw .trivial) (τ : Tariff K) :
    (start H τ).MatrixLaw τ := by
  constructor
  intro α β _ _ x M
  have k := (h.matrix x M).mono (Tariff.op_trivial_le M)
  simpa only [zero_add] using start_cost (τ := τ) k

theorem start_one (h : H.WeakLaw .trivial) (τ : Tariff K) : start H τ 1 = 0 := by
  change H 1 + _ = _
  rw [h.one, zero_add, Test.one_def, normPrice_mk,
    τ.vec_single () _ (by simp), Tariff.charge_one]

theorem start_subadd (h : H.WeakLaw .trivial) (τ : Tariff K) : (start H τ).Subadd := by
  intro x y
  change H (x*y) + normPrice τ (x*y) ≤ H x + normPrice τ x + (H y + normPrice τ y)
  rw [h.mul, add_add_add_comm (H x) (normPrice τ x)]
  induction x using Test.ind
  induction y using Test.ind
  rw [Test.mk_mul, normPrice_mk, normPrice_mk, normPrice_mk, τ.vec_outer]

theorem start_admit (h : H.WeakLaw .trivial) (w : q.WeakLaw τ)
    (k : q.InheritsCost (start H τ)) : Admit H τ q := by
  refine ⟨w, DominatedBy.of_full w ?_⟩
  intro α β _ _ A B hA _ M
  change q.CostLE _ _ M (_ + τ.op M)
  exact k hA (start_cost (h.coeff_cost rfl A B M))

private theorem either {x y a b : WithBot ℝ} (h : x + y ≤ a + b) :
    x ≤ a ∨ y ≤ b := by
  cases x <;> cases y <;> try simp
  cases a <;> cases b <;> simp only [WithBot.bot_add, WithBot.add_bot, ← WithBot.coe_add,
    WithBot.coe_le_coe, le_bot_iff, WithBot.coe_ne_bot] at *
  by_contra! e
  exact not_lt_of_ge h (add_lt_add e.1 e.2)

/-- Cutting at two thresholds. -/
theorem cut (h : H.Law .trivial) {s : Finset X} (hs : s.Nonempty)
    {A : Format X α} (hA : A.On s) {t : α → K} {r a b : ℝ}
    (k : (start H τ).SplitsBelow (H.width .trivial s + (τ.side + τ.side)) A t ↑r)
    (hr : r ≤ a + b) :
    ∃ z, H.eval A z ≤ ↑a ∧ τ.vec (t - z) ≤ ↑b := by
  classical
  obtain ⟨ι,_,u,e,g⟩ := k
  have hw := h.width_nonneg s
  have hv := add_nonneg τ.side_nonneg τ.side_nonneg
  obtain ⟨l,p,m,c⟩ := soft_exists_credit (add_nonneg hw hv) (fun i => (start H τ).eval A (u i))
  let low := fun i => H.eval A (u i) ≤ ↑a + ↑(H.width .trivial s) * wlog (l i)
  have high (i) (hi : ¬low i) : τ.vec (u i) ≤ ↑b + ↑(τ.side + τ.side) * wlog (l i) := by

    apply Or.resolve_left _ hi
    unfold low
    apply either
    rw [← start_eval, add_add_add_comm, ← coe_add_mul hw hv, ← WithBot.coe_add]
    exact (c i).trans (add_le_add (g.le.trans (WithBot.coe_le_coe.mpr hr)) le_rfl)
  let z := fun i => if low i then u i else 0
  refine ⟨fun x => ∑ᶠ i, z i x, (h.sum_le s hs hA z).trans ?_, ?_⟩
  · rw [show (Tariff.trivial (K := K)).side = 0 from rfl, mul_zero, add_zero]
    apply soft_le_credit hw l p m
    intro i
    unfold z
    split
    · exact ‹low i›
    · rw [h.bot_iff.mpr rfl]; exact bot_le
  · let := Fintype.ofFinite ι
    rw [show t - (fun x => ∑ᶠ i, z i x) = ∑ i, (u i - z i) by
      ext x
      simp [← e, finsum_eq_sum_of_fintype, Finset.sum_apply, Finset.sum_sub_distrib]]
    refine (τ.vec_sum _).trans (soft_le_credit hv l p m ?_)
    intro i
    by_cases hi : low i
    · simp [z,hi]
    · simpa only [z, ite_eq_right hi, sub_zero] using high i hi

variable {A : Format X α} {t : α → K} {B : Format X β} {u : β → K}

namespace Partition

omit [Finite α] [Finite β] in
theorem nz (p : Partition A t B u J) (ht : t ≠ 0) : u ≠ 0 := by
  intro hu
  apply ht
  funext x
  obtain ⟨⟨j,b⟩,rfl⟩ := p.e.surjective x
  exact (p.coeff ..).trans (congrFun hu b)

variable [Finite J]

theorem slices (p : Partition A t B u J) (τ : Tariff K) (z : α → K) :
    τ.vec z = soft τ.side (fun j => τ.vec (fun b => z (p.e (j,b)))) :=
  (τ.vec_equiv (t := z ∘ p.e) p.e (fun _ => rfl)).symm.trans (τ.vec_slices _)

variable [Nonempty J]

theorem vec (p : Partition A t B u J) (τ : Tariff K) :
    τ.vec t = τ.vec u + ↑(τ.side * Real.log (Nat.card J)) := by
  rw [p.slices]
  simp only [p.coeff, soft_const τ.side_nonneg]

theorem transfer (p : Partition A t B u J) (h : H.WeakLaw .trivial)
    (z : α → K) {a} (k : τ.vec (t - z) ≤ τ.vec t + a) :
    ∃ y, H.eval B y ≤ H.eval A z ∧ τ.vec (u - y) ≤ τ.vec u + a := by
  obtain ⟨j,hj⟩ := Finite.exists_min (fun j => τ.vec (fun b => (t - z) (p.e (j,b))))

  refine ⟨_, p.cost h.toMatrixLaw z j, ?_⟩
  rw [p.slices, p.vec, add_right_comm] at k
  have k' := (soft_mono (w := τ.side)
    (f := fun _ => τ.vec (fun b => (t - z) (p.e (j,b)))) hj).trans k
  rw [soft_const τ.side_nonneg, WithBot.add_le_add_iff_right WithBot.coe_ne_bot] at k'
  simp only [Pi.sub_apply, p.coeff] at k'
  exact k'

end Partition

/-- Deficit on a test. -/
def D (H : Price X K) (τ : Tariff K) (q : Price X K)
    (x : Test X K) : ℝ :=
  ((H x).unbotD 0 + (normPrice τ x).unbotD 0 - (q x).unbotD 0) / τ.scale

/-- A local witness to test on the `u`-tensor in HeightBound. -/
theorem part_local [EnvelopeAPI] [Nonempty X] (h : H.Law .trivial)
    [Finite J] [Nonempty J] (p : Partition A t B u J)
    (hf : A.IsFull) (he : H.eval A t ≤ H.eval B u) (ht : t ≠ 0)
    (τ : Tariff K) :
    ∃ q, Admit H τ q ∧ ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n in atTop, ∃ y,
        H.eval (B.pow n) y ≤ ↑(n * ((H.eval B u).unbotD 0 - δ)) ∧
        τ.vec (tpow u n - y) ≤
          τ.vec (tpow u n) + ↑(n * (2*δ - τ.scale * D H τ q (Test.mk A t))) := by
  classical
  let s := insert (Classical.arbitrary X) A.support
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have ha : A.On s := A.on_support.mono (Finset.subset_insert ..)
  let w := H.width .trivial s + (τ.side + τ.side)
  have hw : 2 * τ.side ≤ w := by
    rw [two_mul]; exact le_add_of_nonneg_left (h.width_nonneg s)
  obtain ⟨q,weak,_,inheritCost,g⟩ := (start_matrix h.toWeakLaw τ).envelope
    (start_one h.toWeakLaw τ) (start_subadd h.toWeakLaw τ) hw (Test.mk A t)
  refine ⟨q,start_admit h.toWeakLaw weak inheritCost,fun δ hδ => ?_⟩
  let r := (q.eval A t).unbotD 0 + δ
  have hq : q.eval A t < ↑r := by
    calc
      _ = ↑((q.eval A t).unbotD 0) := (coe_unbotD (weak.bot_iff.not.mpr ht) 0).symm
      _ < _ := WithBot.coe_lt_coe.mpr (lt_add_of_pos_right _ hδ)
  obtain ⟨N,hN⟩ := g r hq
  filter_upwards [eventually_ge_atTop N] with n hn
  let a := (H.eval B u).unbotD 0 - δ
  let c := 2*δ - τ.scale * D H τ q (Test.mk A t)
  let b := (τ.vec t).unbotD 0 + c
  have le : n * r ≤ n * a + n * b := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)

    have he' : (H.eval A t).unbotD 0 ≤ (H.eval B u).unbotD 0 := by
      rw [← WithBot.coe_le_coe, coe_unbotD (h.bot_iff.not.mpr ht),
        coe_unbotD (h.bot_iff.not.mpr (p.nz ht))]
      exact he
    simp only [r, a, b, c, D, normPrice_mk, mul_div_cancel₀ _ τ.scale_ne, Price.eval] at he' ⊢
    linarith only [he']
  have ha' : (A.pow n).On s := fun _ hx _ _ i => ha hx _ _
  obtain ⟨z,hz,k⟩ := cut h hs ha'
    (hN n hn (full_pi (fun _ => hf)) (Test.mk_pow A t n)) le
  rw [show b = (τ.vec t).unbotD 0 + c from rfl, mul_add, WithBot.coe_add,
    WithBot.coe_mul, WithBot.coe_natCast, coe_unbotD (τ.vec_eq_bot.not.mpr ht),
    ← τ.vec_pow] at k
  obtain ⟨y,hy,k'⟩ := (p.pow n).transfer h.toWeakLaw z k
  exact ⟨y,hy.trans hz,k'⟩

theorem vec_one [Nonempty α] (τ : Tariff K) :
    τ.vec (fun _ : α => 1) = ↑(τ.side * Real.log (Nat.card α)) := by
  rw [τ.vec_eq]
  simp only [Tariff.charge_one, soft_const τ.side_nonneg, zero_add]

variable [NumberField K]

theorem height_one [Nonempty α] :
    height (fun _ : α => (1 : K)) = Real.log (Nat.card α) / 2 := by
  simp only [height, Place.logF_eq, vec_one, WithBot.unbotD_coe]
  let i : NumberField.InfinitePlace K ↪ Place K := ⟨_, fun _ _ => Place.infinite_inj.mp⟩
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.map i), Finset.sum_map]
  · change ∑ v : NumberField.InfinitePlace K,
      v.toPlace.weight * (1/2 * Real.log (Nat.card α)) = _
    rw [← Finset.sum_mul, Place.sum_weight_infinite]
    ring
  · rintro (v | v) hv
    · exact (hv (by change _ * (0 * _) = 0; rw [zero_mul, mul_zero])).elim
    · exact Finset.mem_map_of_mem i (Finset.mem_univ v)

theorem Partition.height_eq [Finite J] [Nonempty J] (p : Partition A t B u J) (ht : t ≠ 0) :
    height t = Real.log (Nat.card J) / 2 + height u := by
  rw [← height_one (K := K), ← height_outer _ (p.nz ht)]
  · unfold height
    congr 1
    funext v
    rw [Place.logF_eq, Place.logF_eq, p.vec, Tariff.vec_outer, vec_one, add_comm (v.tariff.vec u)]
  · exact fun e => one_ne_zero (congrFun e (Classical.arbitrary J))

def ht (x : Test X K) : ℝ :=
  ∑ᶠ v : Place K, v.weight * (normPrice v.tariff x).unbotD 0

theorem ht_mk (A : Format X α) (t : α → K) : ht (Test.mk A t) = height t := by
  simp only [ht, normPrice_mk, height, Place.logF_eq]

/-- Local choices. -/
structure Places (K I : Type) [Field K] [NumberField K] where
  v : I ↪ Place K
  c : I → ℝ
  pos : ∀ i, 0 < c i

variable {I : Type}

def Places.tar (V : Places K I) (i : I) : Tariff K :=
  (V.v i).tariffAt (V.c i) (V.pos i)

def Admits (H : Price X K) (V : Places K I) (q : I → Price X K) : Prop :=
  ∀ i, Admit H (V.tar i) (q i)

variable [Fintype I]

def loss (H : Price X K) (V : Places K I) (q : I → Price X K)
    (x : Test X K) : ℝ :=
  ∑ i, (V.v i).weight * D H (V.tar i) (q i) x

theorem height_criterion (hh : H.HeightBound) (hu : u ≠ 0) (V : Places K I) (d : I → ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (k : ∀ i, ∀ᶠ n in atTop, ∃ y,
      H.eval (B.pow n) y ≤ ↑(n * ((H.eval B u).unbotD 0 - δ)) ∧
      (V.tar i).vec (tpow u n - y) ≤
        (V.tar i).vec (tpow u n) + ↑(n * (2*δ - (V.tar i).scale * d i))) :
    ∑ i, (V.v i).weight * (d i - 2*δ / V.c i) ≤ height u := by
  let a (i : I) := (V.v i).logF u - (d i - 2*δ / V.c i)
  let z := Function.extend V.v a (fun _ => 0)
  have e (i : I) : z (V.v i) = a i := V.v.injective.extend_apply ..
  have le := hh B u hu (Finset.univ.map V.v) z δ hδ
  rw [Finset.sum_map] at le
  simp only [e, a, sub_sub_cancel] at le
  apply le
  apply Eventually.frequently

  filter_upwards [eventually_all.mpr k] with n hn
  intro v hv
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
  obtain ⟨y,hy,h⟩ := hn i
  refine ⟨y,hy,?_⟩
  rw [e, ← mul_le_mul_iff_right₀ (WithBot.coe_lt_coe.mpr (V.pos i))]
  unfold Places.tar at h
  rw [Tariff.vec_pow, Place.tariffAt_vec _ hu, Place.tariffAt_scale,
    Place.tariffAt_eq, Tariff.times_vec, ← WithBot.coe_natCast,
    ← WithBot.coe_mul (n : ℝ), ← WithBot.coe_add] at h
  refine h.trans_eq ?_
  rw [← WithBot.coe_mul]
  congr 1
  have := (V.pos i).ne'
  unfold a
  field_simp
  ring

/-- Deficit budget with savings. -/
theorem Packs.budget [EnvelopeAPI] [Nonempty X] (h : H.Law .trivial)
    (hh : H.HeightBound) (V : Places K I) {x r} (p : Packs H x r) (hx : x ≠ 0) :
    ∃ q, Admits H V q ∧ loss H V q x ≤ ht x - r := by
  obtain ⟨α,β,J,_,_,_,_,A,t,B,u,P,hf,rfl,he,rfl⟩ := p
  have nt := Test.mk_eq_zero.not.mp hx
  choose q qa k using fun i => part_local h P hf he nt (V.tar i)
  refine ⟨q,qa,?_⟩
  rw [ht_mk, P.height_eq nt, add_sub_cancel_left]
  let d i := D H (V.tar i) (q i) (Test.mk A t)
  have lim : Tendsto (fun δ => ∑ i, (V.v i).weight * (d i - 2*δ / V.c i)) (𝓝[>] 0)
      (𝓝 (loss H V q (Test.mk A t))) := by
    have : Continuous (fun δ => ∑ i, (V.v i).weight * (d i - 2*δ / V.c i)) := by fun_prop
    simpa [loss, d] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact height_criterion hh (P.nz nt) V d hδ (fun i => k i δ hδ)

end OAI.NumberTheory.Langlands.Tensor.Calibration

/-!
## Price lower bound by decoding

A version of P7's argument for code tensors; used for the P1 parity
checks in lieu of the cited cut formula.

Suppose a sparse format admits an encoding of its indices by words of
d letters, bijectively, with the letters readable locally. Record the
sum of the d reading positions. For any finite set Y of such sums,
the tensor (all entries 1 on the sparse format) costs at least the
Gaussian mean width of Y times log alphabet size.
-/

namespace OAI.NumberTheory.Langlands.Tensor.Calibration

open scoped RealInnerProductSpace Pointwise Topology
open ProbabilityTheory MeasureTheory Filter

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X]

section Limit
variable [MeasurableSpace X] [BorelSpace X]


theorem ae_inner_ne_zero {x : X} (hx : x ≠ 0) : ∀ᵐ u ∂stdGaussian X, ⟪u,x⟫ ≠ 0 := by
  let w := ‖x‖⁻¹ • x
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, hx]
  let f : ℝ →ₗᵢ[ℝ] X :=
    { toFun := (· • w)
      map_add' := fun _ _ => add_smul ..
      map_smul' := fun _ _ => mul_smul ..
      norm_map' := fun a => by change ‖a • w‖ = _; rw [norm_smul, hw, mul_one] }
  have : ∀ᵐ u ∂stdGaussian X, f.toContinuousLinearMap.adjoint u ≠ 0 := by
    refine (ae_map_iff (f := f.toContinuousLinearMap.adjoint) (by fun_prop)
      (p := fun y => y ≠ 0) (measurableSet_singleton _).compl).mp ?_
    rw [stdGaussian_map_adjoint, stdGaussian_real]
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    simp [ae_iff]
  filter_upwards [this] with u hu
  contrapose! hu
  have e := f.toContinuousLinearMap.adjoint_inner_left 1 u
  rw [Real.inner_apply, mul_one, LinearIsometry.coe_toContinuousLinearMap,
    show f 1 = w from one_smul ..] at e
  rw [e, show w = ‖x‖⁻¹ • x from rfl, real_inner_smul_right, hu, mul_zero]

variable {Y D : Finset X}

theorem ae_unique (hY : Y.Nonempty) :
    ∀ᵐ u ∂stdGaussian X, ∃ y : Y, suppFun Y u = ⟪u,y.val⟫ ∧
      ∀ z : Y, z ≠ y → ⟪u,z.val⟫ < suppFun Y u := by
  have : ∀ᵐ u ∂stdGaussian X, ∀ y z : Y, z ≠ y → ⟪u,z.val⟫ ≠ ⟪u,y.val⟫ := by
    refine ae_all_iff.mpr fun y => ae_all_iff.mpr fun z => ae_all_iff.mpr fun h => ?_
    have ne : z.val - y.val ≠ 0 := sub_ne_zero.mpr (Subtype.coe_injective.ne h)
    simpa only [inner_sub_right, ne_eq, sub_eq_zero] using ae_inner_ne_zero ne
  filter_upwards [this] with u hu
  obtain ⟨y,hy,e⟩ := suppFun_attain hY u
  refine ⟨⟨y,hy⟩, e, fun z hz => (le_suppFun z.property u).lt_of_ne ?_⟩
  rw [e]
  exact hu ⟨y,hy⟩ z hz

end Limit

variable {Y D : Finset X} {d : ℕ}

section
variable [DecidableEq X]

def src (Y : Finset X) (n : ℕ) (x : X) :=
  Y.image ((n : ℝ) • ·) + {x}

def dst (D : Finset X) (n : ℕ) (y : X) :=
  {(n : ℝ) • y} + D

def gain (Y D : Finset X) (n : ℕ) (y x u : X) :=
  suppFun (src Y n x ∪ dst D n y) u - suppFun (src Y n x) u

omit [FiniteDimensional ℝ X] in
theorem gain_eq (hY : Y.Nonempty) (hD : D.Nonempty)
    (n : ℕ) (y x u : X) :
    gain Y D n y x u =
      max 0 ((suppFun D u - ⟪u,x⟫) - (n : ℝ) * (suppFun Y u - ⟪u,y⟫)) := by
  unfold gain src dst
  have h := hY.image ((n : ℝ) • ·)
  rw [suppFun_union (h.add (Finset.singleton_nonempty _))
      ((Finset.singleton_nonempty _).add hD),
    suppFun_add h (Finset.singleton_nonempty _),
    suppFun_add (Finset.singleton_nonempty _) hD,
    suppFun_image_smul _ (Nat.cast_nonneg _), suppFun_singleton, suppFun_singleton,
    real_inner_smul_right, ← max_sub_sub_right, sub_self]
  congr 1
  ring

variable {ι : Y → Type} [∀ y, Fintype (ι y)]

omit [FiniteDimensional ℝ X] in
theorem total_lim (hY : Y.Nonempty) (hD : D.Nonempty) (pos : ∀ y, ι y → X)
    (hc : ∀ y, Fintype.card (ι y) = d) (hm : ∀ y i, pos y i ∈ D)
    (hp : ∀ y, ∑ i, pos y i = y.val)
    (u : X) (z : Y) (hz : suppFun Y u = ⟪u,z.val⟫)
    (hs : ∀ y : Y, y ≠ z → ⟪u,y.val⟫ < suppFun Y u) :
    Tendsto (fun n => ∑ ji : Sigma ι, gain Y D n ji.1 (pos ji.1 ji.2) u) atTop
      (𝓝 (d * suppFun D u - suppFun Y u)) := by
  have : ∀ᶠ n in atTop, ∀ y, y ≠ z → ∀ i, gain Y D n y (pos y i) u = 0 := by
    refine eventually_all.mpr fun y => eventually_all.mpr fun hy => eventually_all.mpr fun i => ?_
    have lim := tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr (hs y hy))
    filter_upwards [lim.eventually (eventually_ge_atTop (suppFun D u - ⟪u,pos y i⟫))] with n hn
    rw [gain_eq hY hD, max_eq_left (sub_nonpos.mpr hn)]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [this] with n hn
  symm
  rw [Fintype.sum_sigma, Finset.sum_eq_single z _ (by simp)]

  · have (i : ι z) : gain Y D n z (pos z i) u = suppFun D u - ⟪u,pos z i⟫ := by
      rw [gain_eq hY hD, hz, sub_self, mul_zero, sub_zero,
        max_eq_right (sub_nonneg.mpr (le_suppFun (hm z i) u))]
    simp_rw [this]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hc,
      nsmul_eq_mul, ← inner_sum, hp, hz]
  · exact fun y _ hy => Finset.sum_eq_zero fun i _ => hn y hy i

/-- The charges for tapping each reading layout at its own translated sites. -/
theorem charges_lim (hY : Y.Nonempty) (hD : D.Nonempty) (pos : ∀ y, ι y → X)
    (hc : ∀ y, Fintype.card (ι y) = d) (hm : ∀ y i, pos y i ∈ D)
    (hp : ∀ y, ∑ i, pos y i = y.val) :
    Tendsto (fun n => ∑ ji : Sigma ι,
      (meanWidth (src Y n (pos ji.1 ji.2) ∪ dst D n ji.1) -
        meanWidth (src Y n (pos ji.1 ji.2)))) atTop
      (𝓝 (d * meanWidth D - meanWidth Y)) := by
  borelize X
  let F := fun n u => ∑ ji : Sigma ι, gain Y D n ji.1 (pos ji.1 ji.2) u
  have gi (n : ℕ) (x y) : Integrable (gain Y D n y x) (stdGaussian X) :=
    (integrable_suppFun _).sub (integrable_suppFun _)
  have fi (n : ℕ) : Integrable (F n) (stdGaussian X) :=
    integrable_finsetSum _ (fun _ _ => gi ..)
  have lim : Tendsto (fun n => ∫ u, F n u ∂stdGaussian X) atTop
      (𝓝 (∫ u, d * suppFun D u - suppFun Y u ∂stdGaussian X)) := by
    refine tendsto_integral_of_dominated_convergence (F 0)
      (fun n => (fi n).aestronglyMeasurable) (fi 0) ?_ ?_
    · intro n
      refine Eventually.of_forall fun u => ?_
      dsimp only [F]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ji _ => ?_)

      rw [gain_eq hY hD, gain_eq hY hD, Real.norm_of_nonneg (le_max_left _ _),
        Nat.cast_zero, zero_mul, sub_zero]
      exact max_le_max le_rfl (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _)
        (sub_nonneg.mpr (le_suppFun ji.1.property u))))
    · filter_upwards [ae_unique hY] with u hu
      obtain ⟨z,hz,hs⟩ := hu
      exact total_lim hY hD pos hc hm hp u z hz hs
  rw [integral_sub ((integrable_suppFun D).const_mul _) (integrable_suppFun Y),
    integral_const_mul] at lim
  have h := lim.const_mul (Real.sqrt (2 * Real.pi))
  rw [mul_sub, mul_left_comm _ (d : ℝ), ← meanWidth_eq, ← meanWidth_eq] at h
  refine h.congr fun n => ?_
  dsimp only [F]
  rw [integral_finsetSum _ (fun _ _ => gi ..), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ji _ => ?_
  simp only [gain, integral_sub (integrable_suppFun _) (integrable_suppFun _), mul_sub,
    ← meanWidth_eq]

end

variable {K α β : Type} [Field K] [Finite α] [Finite β]
  {H : Price X K} [WidthAPI]

/-- Copy a readable label to more sites. -/
theorem tap [DecidableEq X] (hp : H.MetricLaw .trivial) (A : Format X α) (t : α → K)
    (f : α → β) {s : Finset X} (hs : s.Nonempty) (d : Finset X)
    (read : ∀ x ∈ s, ∀ a b, A.eqAt x a b → f a = f b) :
    ∃ B : Format X α, (∀ x a b, B.eqAt x a b ↔ A.eqAt x a b ∧ (x ∈ d → f a = f b)) ∧
      H.eval B t ≤ H.eval A t + ↑((meanWidth (s ∪ d) - meanWidth s) * Real.log (Nat.card β)) := by
  classical
  let i : α ↪ β × α := ⟨fun a => (f a,a), fun _ _ h => congrArg Prod.snd h⟩
  let A' (v : Finset X) (hv : v.Nonempty) := ((Format.diag v hv).prod A).pull i
  have e : A' s hs = A := Format.ext fun x a b =>
    ⟨fun h => h.2, fun h => ⟨fun hx => read x hx a b h, h⟩⟩
  refine ⟨A' (s ∪ d) (hs.mono Finset.subset_union_left), fun x a b => ⟨fun h =>
    ⟨h.2, fun hx => h.1 (Finset.mem_union_right _ hx)⟩, ?_⟩, ?_⟩
  · rintro ⟨h,g⟩
    exact ⟨fun hx => (Finset.mem_union.mp hx).elim (fun hs => read x hs a b h) g, h⟩

  · let u : β × α → K := fun z => if f z.2 = z.1 then t z.2 else 0
    have cost (v hv) : H.eval (A' v hv) t = H.eval ((Format.diag v hv).prod A) u := by
      refine H.eval_pad i (fun _ _ _ => Iff.rfl) (fun _ => ite_eq_left rfl) ?_
      rintro ⟨b,a⟩ h
      exact ite_eq_right fun h' => h ⟨a, Prod.ext h' rfl⟩
    rw [cost, ← show H.eval (A' s hs) t = H.eval A t by rw [e], cost,
      ← hp.width_eq rfl hp.gap_eq, ← hp.width_eq rfl hp.gap_eq]
    exact hp.copy rfl hs Finset.subset_union_left A u

theorem taps [DecidableEq X] (hp : H.MetricLaw .trivial) (A : Format X α) (t : α → K)
    {I : Type} (f : I → α → β) (s d : I → Finset X) (hs : ∀ i, (s i).Nonempty)
    (read : ∀ i x, x ∈ s i → ∀ a b, A.eqAt x a b → f i a = f i b) (r : Finset I) :
    ∃ B : Format X α, (∀ x a b, B.eqAt x a b ↔ A.eqAt x a b ∧
      ∀ i ∈ r, x ∈ d i → f i a = f i b) ∧
      H.eval B t ≤ H.eval A t +
        ↑((∑ i ∈ r, (meanWidth (s i ∪ d i) - meanWidth (s i))) * Real.log (Nat.card β)) := by
  classical
  induction r using Finset.induction with
  | empty => exact ⟨A, by simp⟩

  | @insert i r hi ih =>
    obtain ⟨B,hB,cB⟩ := ih
    obtain ⟨C,hC,cC⟩ := tap hp B t (f i) (hs i) (d i)
      (fun x hx a b h => read i x hx a b ((hB ..).mp h).1)
    refine ⟨C, fun x a b => ?_, cC.trans ((add_le_add cB le_rfl).trans_eq ?_)⟩
    · rw [hC, hB, Finset.forall_mem_insert, and_assoc, and_comm (a := ∀ _ ∈ r, _)]
    · rw [add_assoc, ← WithBot.coe_add, ← add_mul, Finset.sum_insert hi, add_comm (∑ _ ∈ r, _)]

variable [PlacementAPI]

omit [FiniteDimensional ℝ X] [WidthAPI] in
theorem map_add (hp : H.MetricLaw .trivial) (hh : H.Homogeneous)
    {I : Type} (A : Format I α) (t : α → K) (x y : I → X) :
    H.eval (A.map fun i => x i + y i) t ≤ H.eval (A.map x) t + H.eval (A.map y) t := by
  let d : X → X := ((2 : ℝ) • ·)
  have e (v : I → X) :
      (↑((2 : ℝ)⁻¹) : WithBot ℝ) * H.eval (A.map (d ∘ v)) t = H.eval (A.map v) t := by
    unfold d
    rw [← Format.map_map, ← Price.along_eval, hh _ (by norm_num), Price.scale_eval,
      ← mul_assoc, ← WithBot.coe_mul, inv_mul_cancel₀ (by norm_num), WithBot.coe_one, one_mul]
  have mid (i) : x i + y i = midpoint ℝ ((d ∘ x) i) ((d ∘ y) i) := by
    simp [d, midpoint_eq_smul_add, smul_smul]
  rw [← e x, ← e y]
  refine hp.eval_convex rfl A t _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (fun i => ?_) (fun i => ?_)
  · rw [mid, hp.gap_eq, hp.gap_eq, dist_left_midpoint]
    norm_num
  · rw [mid, hp.gap_eq, hp.gap_eq, dist_midpoint_right]
    norm_num

omit [FiniteDimensional ℝ X] [WidthAPI] in
/-- Duplicate the sites over a finite set of translations all at once.
The translated copies see the same word. -/

theorem duplicate (hp : H.MetricLaw .trivial) (hh : H.Homogeneous)
    (A : Format X α) (t : α → K) {V : Finset X} (hV : V.Nonempty) :
    ∃ B : Format X α, (∀ x a b, B.eqAt x a b ↔
      ∀ v ∈ V, ∀ z, v + z = x → A.eqAt z a b) ∧
      H.eval B t ≤ H.eval (Format.diag V hV) t + H.eval A t := by
  have v : Nonempty ↥V := hV.to_subtype
  let P : Format (↥V × X) α :=
    { eqAt := fun i => A.eqAt i.2
      equiv := fun i => A.equiv i.2
      sep := fun h => A.sep fun x => h (v.some,x)
      finite := ((Set.finite_univ (α := ↥V)).prod A.finite).subset (fun _ h => ⟨trivial,h⟩) }
  let f : ↥V × X → X := fun i => i.1
  have e : P.map f = Format.diag V hV := by
    refine Format.ext fun x a b => ⟨fun h hx => A.sep fun z => h (⟨x,hx⟩,z) rfl, ?_⟩
    rintro h ⟨i,z⟩ rfl
    cases h i.property
    exact P.eqAt_refl _ _
  have s : P.map Prod.snd = A := by
    refine Format.ext fun x a b => ⟨fun h => h (v.some,x) rfl, ?_⟩
    rintro h ⟨i,z⟩ rfl
    exact h
  refine ⟨_, ?_, (map_add hp hh P t f Prod.snd).trans_eq (by rw [e,s])⟩
  exact fun x a b => ⟨fun h i hi z => h (⟨i,hi⟩,z), fun h i => h _ i.1.property _⟩

theorem bound [DecidableEq X] (hp : H.MetricLaw .trivial) (hh : H.Homogeneous)
    [Nonempty α] (A : Format X α) (hY : Y.Nonempty) (hD : D.Nonempty) (hA : A.On D)
    {ι : Y → Type} [∀ y, Fintype (ι y)] (pos : ∀ y, ι y → X)
    (e : ∀ y, α ≃ (ι y → β))
    (read : ∀ y i a b, A.eqAt (pos y i) a b → e y a i = e y b i)
    {r : ℝ} (hr : H.eval A (fun _ => 1) = ↑r) (n : ℕ) :
    meanWidth D * Real.log (Nat.card α) ≤ r +
      (∑ ji : Sigma ι, (meanWidth (src Y n (pos ji.1 ji.2) ∪ dst D n ji.1) -
        meanWidth (src Y n (pos ji.1 ji.2)))) * Real.log (Nat.card β) := by
  let t : α → K := fun _ => 1
  let V := Y.image ((n : ℝ) • ·)
  have hV : V.Nonempty := hY.image _
  obtain ⟨B,hB,cB⟩ := duplicate hp hh A t hV
  let f := fun (ji : Sigma ι) a => e ji.1 a ji.2
  let s := fun (ji : Sigma ι) => src Y n (pos ji.1 ji.2)
  let dest := fun (ji : Sigma ι) => dst D n ji.1
  have read' (ji : Sigma ι) (x : X) (hx : x ∈ s ji) (a b)
      (hb : B.eqAt x a b) : f ji a = f ji b := by

    obtain ⟨v,hv,z,hz,rfl⟩ := Finset.mem_add.mp hx
    cases Finset.mem_singleton.mp hz
    exact read _ _ _ _ ((hB ..).mp hb v hv _ rfl)
  obtain ⟨C,hC,cC⟩ := taps hp B t f s dest (fun ji => hV.add (Finset.singleton_nonempty _))
    read' Finset.univ
  have diag : C = Format.diag (V + D) (hV.add hD) := by
    refine Format.ext fun x a b => ?_
    rw [hC, hB, Format.diag_eqAt]
    constructor
    · rintro ⟨-,h⟩ hx
      obtain ⟨v,hv,z,hz,rfl⟩ := Finset.mem_add.mp hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
      exact (e ⟨y,hy⟩).injective (funext fun i =>
        h ⟨⟨y,hy⟩,i⟩ (Finset.mem_univ _) (Finset.add_mem_add (Finset.mem_singleton_self _) hz))
    · intro h
      constructor
      · rintro v hv z rfl
        by_cases hz : z ∈ D
        · cases h (Finset.add_mem_add hv hz)
          exact A.eqAt_refl _ _
        · exact hA hz a b
      · intro ji _ hx
        obtain ⟨v,hv,z,hz,rfl⟩ := Finset.mem_add.mp hx
        cases Finset.mem_singleton.mp hv
        cases h (Finset.add_mem_add (Finset.mem_image_of_mem _ ji.1.property) hz)
        rfl

  have w (v hv) : H.eval (Format.diag v hv) t = ↑(meanWidth v * Real.log (Nat.card α)) := by
    unfold t
    rw [hp.diag_one, hp.width_eq rfl hp.gap_eq, show (Tariff.trivial (K := K)).side = 0 from rfl,
      add_zero]
  have h := cC.trans (add_le_add cB le_rfl)
  rw [diag, w, w, hr, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe,
    meanWidth_add hV hD, add_mul, add_assoc, add_le_add_iff_left] at h
  exact h

/-- Lower bound by decoding. For each point in a nonempty finite set,
suppose there's an encoding whose reading positions sum to that point.
Then the Gaussian width, times log alphabet size, is a cost lower bound. -/
public theorem decode (hp : H.MetricLaw .trivial) (hh : H.Homogeneous)
    [Nonempty α] (A : Format X α) (hY : Y.Nonempty) (d : ℕ)
    (enc : ∀ y ∈ Y, ∃ (I : Type) (_ : Fintype I) (pos : I → X) (e : α ≃ (I → β)),
      Fintype.card I = d ∧ (∑ i, pos i) = y ∧
        ∀ i a b, A.eqAt (pos i) a b → e a i = e b i) :
    ↑(meanWidth Y * Real.log (Nat.card β)) ≤ H.eval A (fun _ => 1) := by
  classical
  choose ι F pos e hc hs read using fun y : Y => enc y y.property
  let D := insert (0 : X) (A.support ∪ Finset.univ.image (fun ji : Sigma ι => pos ji.1 ji.2))
  have hD : D.Nonempty := Finset.insert_nonempty ..
  have hA : A.On D := A.on_support.mono fun x hx =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  have hm (y i) : pos y i ∈ D := Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun ji : Sigma ι => pos ji.1 ji.2) (Finset.mem_univ (Sigma.mk y i))))
  cases hr : H.eval A (fun _ => 1)
  · exact (one_ne_zero (congrFun (hp.bot_iff.mp hr) (Classical.arbitrary α))).elim

  rename_i r
  rw [WithBot.coe_le_coe]
  have lim := (charges_lim hY hD pos hc hm hs).mul_const (Real.log (Nat.card β))
  have h := ge_of_tendsto' (lim.const_add r) (bound hp hh A hY hD hA pos e read hr)
  obtain ⟨y⟩ := hY.to_subtype
  rw [Nat.card_congr (e y), Nat.card_fun, Nat.cast_pow, Real.log_pow,
    Nat.card_eq_fintype_card (α := ι y), hc] at h
  linarith only [h]

end OAI.NumberTheory.Langlands.Tensor.Calibration

/-!
## The parity packing

P1 Lemma `tensor:checks`. Translate one diagonal over a lattice box;
impose parity checks in the interior only. This partitions the
coordinates into isomorphic boxes (all legs retained). As in P1
we need to show that the checked tensor still has full geometric
cost. We use the decoding inequality.
-/

namespace OAI.NumberTheory.Langlands.Tensor.Calibration

variable {X K : Type} [Field K]

/-- The binary diagonal. -/
def diag (s : Finset X) (hs : s.Nonempty) : Test X K :=
  Test.mk (.diag s hs) (fun _ : Fin 2 => 1)

structure Grid [Add X] (G J : Type) (s : Finset X) (v : G → X) where
  pos : J → X
  cell : s → J ↪ G
  match_pos : ∀ x j, v (cell x j) + x.val = pos j
  rank : s → G → ℕ
  lower : ∀ x y, y ≠ x → ∀ j, rank x (cell y j) < rank x (cell x j)

namespace Grid

abbrev F := Fin 2

variable {G J : Type} {s : Finset X} {v : G → X}

def expand (s : Finset X) (w : G → F) : G × s → F := fun i => w i.1

theorem expand_injective (hs : s.Nonempty) :
    Function.Injective (expand (G := G) s) :=
  fun _ _ h => funext fun g => congrFun h (g,hs.to_subtype.some)

open Classical in
def tensor (a : G × s → F) : K :=
  if a ∈ Set.range (expand s) then 1 else 0

theorem tensor_expand (w : G → F) : tensor (K := K) (expand s w) = 1 :=
  ite_eq_left (Set.mem_range_self _)

theorem tensor_add (a : G × s → F) (w : G → F) :
    tensor (K := K) (a + expand s w) = tensor a := by
  have : a + expand s w ∈ Set.range (expand s) ↔ a ∈ Set.range (expand s) := by
    constructor
    · rintro ⟨c,h⟩
      exact ⟨c - w, show expand s c - expand s w = a by rw [h, add_sub_cancel_right]⟩
    · rintro ⟨c,rfl⟩; exact ⟨c + w, rfl⟩
  classical
  exact if_congr this rfl rfl

section
variable [Add X] (P : Grid G J s v)

def fmt (s : Finset X) [Finite G] (v : G → X) : Format X (G × s → F) :=
  .legs (fun i => v i.1 + i.2.val)

theorem tensor_prod [Fintype G] (hs : s.Nonempty) :
    Test.mk (fmt s v) (tensor (K := K)) =
      ∏ g, Test.relabel (fun x => v g + x) (diag s hs) := by
  simp only [diag, Test.relabel_mk]
  rw [← Test.mk_pi]

  symm
  refine Test.pad (expand s) ⟨?_, ?_, fun _ hn => ite_eq_right hn⟩
  · intro x a b
    rw [fmt, Format.legs_eqAt]
    exact ⟨fun h g y e hy => h (g,⟨y,hy⟩) e, fun h i e => h i.1 _ e i.2.property⟩
  · intro a
    simp [tensor_expand, tpi]

set_option backward.isDefEq.respectTransparency.types false in
def check : (G × s → F) →+ (J → F) where
  toFun a j := ∑ x, a (P.cell x j, x)
  map_zero' := funext fun j => by simp
  map_add' a b := funext fun j => by simp [Finset.sum_add_distrib]

abbrev Free (x : s) := {g : G // g ∉ Set.range (P.cell x)}

open Classical in
def split (x : s) : J ⊕ P.Free x ≃ G :=
  ((Equiv.ofInjective _ (P.cell x).injective).sumCongr (.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (P.cell x)))

theorem injective (x : s) (a b : G → F)
    (h : P.check (expand s a) = P.check (expand s b))
    (e : ∀ g : P.Free x, a g = b g) : a = b := by
  classical
  ext1 g
  induction g using (measure (P.rank x)).wf.induction with
  | h g ih =>
    by_cases hg : g ∈ Set.range (P.cell x)
    · obtain ⟨j,rfl⟩ := hg
      have e : (∑ y, a (P.cell y j)) = ∑ y, b (P.cell y j) := congrFun h j

      have e' : (∑ y ∈ Finset.univ.erase x, a (P.cell y j)) =
          ∑ y ∈ Finset.univ.erase x, b (P.cell y j) :=
        Finset.sum_congr rfl fun y hy => ih _ (P.lower x y (Finset.mem_erase.mp hy).1 j)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
          ← Finset.add_sum_erase _ (fun y => b _) (Finset.mem_univ x),
          e', add_left_inj] at e
      exact e
    · exact e ⟨g,hg⟩

abbrev Code := {w : G → F // P.check (expand s w) = 0}

instance : Nonempty P.Code :=
  ⟨⟨0, map_zero P.check⟩⟩

variable [Finite G]

theorem solve (x : s) (h : J → F) (a : P.Free x → F) :
    ∃ w, P.check (expand s w) = h ∧ (fun g : P.Free x => w g) = a := by
  let f := fun w => (P.check (expand s w), fun g : P.Free x => w g)
  have hi : Function.Injective f := fun b c e =>
    P.injective x b c (Prod.mk.inj e).1 (congrFun (Prod.mk.inj e).2)
  have sur := (Finite.injective_iff_surjective_of_equiv
    (((P.split x).symm.arrowCongr (.refl F)).trans (Equiv.sumArrowEquivProdArrow ..))).mp hi
  obtain ⟨w,hw⟩ := sur (h,a)
  exact ⟨w,Prod.mk.inj hw⟩

def freeEquiv (x : s) : P.Code ≃ (P.Free x → F) :=
  Equiv.ofBijective (fun w g => w.val g.val) ⟨
    fun a b e => Subtype.ext (P.injective x _ _ (a.property.trans b.property.symm) (congrFun e)),
    fun a => by
      obtain ⟨w,h,e⟩ := P.solve x 0 a
      exact ⟨⟨w,h⟩,e⟩⟩

def codeFormat (hs : s.Nonempty) : Format X P.Code :=
  (fmt s v).pull ⟨_, (expand_injective hs).comp Subtype.val_injective⟩

abbrev Fiber := {a // P.check a = 0}

def fiberFormat : Format X P.Fiber :=
  (fmt s v).pull (Function.Embedding.subtype _)

theorem fiber_eq (hs : s.Nonempty) :
    Test.mk P.fiberFormat (fun a => tensor a.val) =
      Test.mk (P.codeFormat hs) (fun _ => (1 : K)) := by
  symm
  refine Test.pad (fun w => ⟨expand s w.val,w.property⟩)
    ⟨fun _ _ _ => Iff.rfl, fun _ => tensor_expand _, ?_⟩
  rintro ⟨a,ha⟩ hn
  refine ite_eq_right ?_
  rintro ⟨w,rfl⟩
  exact hn ⟨⟨w,ha⟩,rfl⟩

theorem partition (hs : s.Nonempty) :
    Nonempty (Partition (fmt s v) (tensor (K := K)) P.fiberFormat
      (fun a => tensor a.val) (J → F)) := by
  choose w hw _ using fun h => P.solve hs.to_subtype.some h 0
  let f := fun (p : (J → F) × P.Fiber) => p.2.val + expand s (w p.1)
  have hf (h b) : P.check (f (h,b)) = h := by
    simp [f, b.property, hw]
  have sur (h) (a) (ha : P.check a = h) : ∃ b, f (h,b) = a :=
    ⟨⟨a - expand s (w h), by rw [map_sub, hw, ha, sub_self]⟩, sub_add_cancel ..⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨h,a⟩ ⟨k,b⟩ e
      have := congrArg P.check e
      rw [hf,hf] at this

      subst k
      exact Prod.ext rfl (Subtype.ext (add_right_cancel e))
    · intro a
      obtain ⟨b,hb⟩ := sur _ a rfl
      exact ⟨(_,b),hb⟩
  refine ⟨⟨Equiv.ofBijective f bij, fun h a => tensor_add _ _, ?_, ?_⟩⟩
  · intro h x a b
    change (fmt s v).eqAt x (f _) (f _) ↔ (fmt s v).eqAt x a.val b.val
    simp [fmt, f]
  · intro h a ha
    refine sur h a (funext fun j => ?_)
    obtain ⟨_, ⟨b,rfl⟩, hbj⟩ := ha (P.pos j)
    change (fmt s v).eqAt (P.pos j) a (f (h,b)) at hbj
    rw [fmt, Format.legs_eqAt] at hbj
    exact Eq.trans (b := P.check (f (h,b)) j)
      (Finset.sum_congr rfl fun x _ => hbj (P.cell x j,x) (P.match_pos x j))
      (congrFun (hf _ _) _)

end

variable [Fintype G] [Fintype J]

section
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [PlacementAPI] [WidthAPI] {H : Price X K}

theorem code_bound (P : Grid G J s v) (hp : H.MetricLaw .trivial) (hh : H.Homogeneous)
    (hs : s.Nonempty) :
    ↑(Fintype.card G * meanWidth s * Real.log 2) ≤
      H.eval (P.codeFormat hs) (fun _ => 1) := by
  classical
  let n : ℝ := Fintype.card G
  let c := (∑ g, v g) - ∑ j, P.pos j
  let Y := (s.image (n • ·)).image (· + c)
  have mw : meanWidth Y = Fintype.card G * meanWidth s :=
    (meanWidth_translate _ _).trans (meanWidth_image_smul _ (Nat.cast_nonneg _))
  have two : (Nat.card F : ℝ) = 2 := by simp [F]
  rw [← mw, ← two]
  apply decode hp hh _ ((hs.image _).image _) (Fintype.card G - Fintype.card J)
  intro y hy
  obtain ⟨_,hz,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  let i : s := ⟨x,hx⟩
  refine ⟨P.Free i, inferInstance, fun g => v g.val + x, P.freeEquiv i, ?_, ?_, ?_⟩
  · rw [← Fintype.card_congr (P.split i), Fintype.card_sum, Nat.add_sub_cancel_left]

  · have h := (P.split i).sum_comp (fun g => v g + x)
    rw [Fintype.sum_sum_type] at h
    change (∑ j, (v (P.cell i j) + i.val)) +
      (∑ g : P.Free i, (v g.val + x)) = _ at h
    simp_rw [P.match_pos] at h
    have rhs : (∑ g, (v g + x)) = (∑ g, v g) + n • x := by simp [n, Nat.cast_smul_eq_nsmul, Finset.sum_add_distrib]
    rw [rhs] at h
    unfold c
    rw [← add_sub_assoc, add_comm (n • x), ← h, add_sub_cancel_left]
  · intro g a b e
    rw [codeFormat, Format.pull_eqAt, fmt, Format.legs_eqAt] at e
    exact e (g.val, i) rfl

theorem packs (P : Grid G J s v) (hp : H.MetricLaw .trivial) (hh : H.Homogeneous)
    (hs : s.Nonempty) :
    Packs H (∏ g, Test.relabel (fun x => v g + x) (diag s hs))
      (Fintype.card J * (Real.log 2 / 2)) := by
  classical
  refine ⟨G × s → F, P.Fiber, J → F, inferInstance, inferInstance, inferInstance,
    inferInstance, fmt s v, tensor, P.fiberFormat, _,
    (P.partition hs).some, Format.isFull_legs _, tensor_prod hs, ?_, ?_⟩
  · rw [Price.eval, tensor_prod hs, Price.eval, P.fiber_eq hs, hp.mul_many]
    have e (g : G) : H (Test.relabel (fun x => v g + x) (diag s hs)) =
        ↑(meanWidth s * Real.log 2) := by
      rw [show (fun x => v g + x) = (· + v g) from funext fun _ => add_comm ..,
        diag, Test.relabel_mk]
      change H.eval _ _ = _
      rw [Format.map_diag, hp.diag_one,
        hp.width_eq rfl hp.gap_eq, meanWidth_translate]
      simp
    simp_rw [e]
    rw [← WithBot.coe_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    exact P.code_bound hp hh hs
  · simp [F, Real.log_pow, mul_div_assoc]

end


def restrict [Add X] {s' : Finset X} (P : Grid G J s v) (h : s' ⊆ s) :
    Grid G J s' v where
  pos := P.pos
  cell x := P.cell ⟨_, h x.property⟩
  match_pos x := P.match_pos ⟨_, h x.property⟩
  rank x := P.rank ⟨_, h x.property⟩
  lower x y ne := P.lower ⟨_, h x.property⟩ ⟨_, h y.property⟩
    (fun e => ne (Subtype.ext (congrArg (Subtype.val : s → X) e)))

section
variable [AddCommGroup X] [DecidableEq X] {n : ℕ}

def shift (s : Finset X) (n : ℕ) (g : s → Fin n) : X :=
  -(∑ x : s, (g x).val • x.val)

def cellBox (x : s) : (s → Fin n) ↪ (s → Fin (n+1)) :=
  ⟨fun j y => if y = x then (j y).succ else (j y).castSucc, by
    intro j k h
    funext y
    have := congrFun h y
    by_cases hy : y = x <;> simpa [ite_eq_left, ite_eq_right, hy] using this⟩

set_option backward.isDefEq.respectTransparency.types false in
def box (s : Finset X) (n : ℕ) :
    Grid (s → Fin (n+1)) (s → Fin n) s (shift s (n+1)) where
  pos := shift s n
  cell := cellBox
  match_pos x j := by
    have e (y : s) : (cellBox x j y).val • y.val =
        (j y).val • y.val + if y = x then x.val else 0 := by
      by_cases h : y = x
      · simp [cellBox, h, add_smul]
      · simp [cellBox, h]
    simp [shift, e, Finset.sum_add_distrib]
  rank x g := (g x).val
  lower x y ne j := by simp [cellBox, ne.symm]

end
end Grid

open Filter Topology

set_option backward.isDefEq.respectTransparency.types false in
/-- Over common translations, each prescribed diagonal separately
packs with saving rate arbitrarily close to its height. -/
theorem parity
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [PlacementAPI] [WidthAPI] {H : Price X K}
    (hp : H.MetricLaw .trivial) (hh : H.Homogeneous) (s : Finset X)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (G : Type) (_ : Fintype G) (_ : Nonempty G) (v : G → X) (r : ℝ),
      Fintype.card G * (Real.log 2 / 2 - δ) ≤ r ∧
      ∀ (a : Finset X), a ⊆ s → ∀ ha : a.Nonempty,
        Packs H (∏ g, Test.relabel (fun x => v g + x) (diag a ha)) r := by
  classical
  let b := Real.log 2 / 2
  have lim : Tendsto (fun n => (((Fintype.card (s → Fin n) : ℝ) * b) /
      Fintype.card (s → Fin (n+1)))) atTop (𝓝 b) := by
    have h := ((tendsto_natCast_div_add_atTop (1 : ℝ)).pow s.card).mul_const b
    simpa [Fintype.card_fun, div_pow, div_mul_eq_mul_div] using h

  obtain ⟨n,hn⟩ := (lim.eventually (le_mem_nhds (sub_lt_self b hδ))).exists
  exact ⟨s → Fin (n+1), inferInstance, inferInstance, Grid.shift s _, _,
    (le_div_iff₀' (by exact_mod_cast Fintype.card_pos)).mp hn,
    fun a h ha => ((Grid.box s n).restrict h).packs hp hh ha⟩

end OAI.NumberTheory.Langlands.Tensor.Calibration

/-!
## Calibration

P1 `tensor:adelic`. Finish calibration for a single tensor by penalizing
a finite set of diagonal deficits, then using compactness. In the
penalized problem we use a translated product: diagonal savings by the
parity construction. The extracted prices needn't be invariant, but
we can take a good translate.
-/

namespace OAI.NumberTheory.Langlands.Tensor.Calibration

open Price Filter Topology

variable {X K α I : Type} [Field K] [Finite α] {H q : Price X K} {τ : Tariff K}

/-! ## Local prices -/

theorem D_eq (H q : Price X K) (τ : Tariff K) (A : Format X α) (t : α → K) :
    D H τ q (Test.mk A t) = q.deficit H (.id _) τ A t := by
  rw [D, normPrice_mk]; rfl

theorem D_nonneg (h : H.Law .trivial) (ha : Admit H τ q)
    {x} (hx : x ≠ 0) : 0 ≤ D H τ q x := by
  induction x using Test.ind with
  | _ A t =>
    have nt := Test.mk_eq_zero.not.mp hx
    rw [D, normPrice_mk]
    refine div_nonneg (sub_nonneg.mpr ?_) τ.scale_pos.le
    rw [← WithBot.coe_le_coe, WithBot.coe_add,
      coe_unbotD (ha.1.bot.not.mpr hx), coe_unbotD (h.bot.not.mpr hx),
      coe_unbotD (τ.vec_eq_bot.not.mpr nt)]
    exact ha.2.bound A t

theorem D_cont (H : Price X K) (τ : Tariff K) (x : Test X K) :
    ContinuousOn (fun q => D H τ q x) {q | Admit H τ q} := by
  induction x using Test.ind with
  | _ A t =>
    exact (continuousOn_const.sub (continuousOn_eval_real A t
      (fun _ h => h.1))).div_const _

private theorem add_unbot {x y : WithBot ℝ} (hx : x ≠ ⊥) (hy : y ≠ ⊥) :
    (x + y).unbotD 0 = x.unbotD 0 + y.unbotD 0 := by
  obtain ⟨_,rfl⟩ := WithBot.ne_bot_iff_exists.mp hx
  obtain ⟨_,rfl⟩ := WithBot.ne_bot_iff_exists.mp hy
  rw [← WithBot.coe_add]
  rfl

theorem D_mul (h : H.Law .trivial) (ha : Admit H τ q) {x y}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    D H τ q (x * y) = D H τ q x + D H τ q y := by
  unfold D
  rw [h.mul, ha.1.mul,
    add_unbot (h.bot.not.mpr hx) (h.bot.not.mpr hy),
    add_unbot (ha.1.bot.not.mpr hx) (ha.1.bot.not.mpr hy)]
  induction x using Test.ind
  induction y using Test.ind
  rw [Test.mk_mul, normPrice_mk, normPrice_mk, normPrice_mk,
    Tariff.vec_outer, add_unbot (τ.vec_eq_bot.not.mpr (Test.mk_eq_zero.not.mp hx))
      (τ.vec_eq_bot.not.mpr (Test.mk_eq_zero.not.mp hy))]
  ring

theorem diag_ne (s : Finset X) (hs : s.Nonempty) : diag (K := K) s hs ≠ 0 :=
  Test.mk_eq_zero.not.mpr fun e => one_ne_zero (congrFun e 0)

theorem calibrated [PseudoMetricSpace X] (h : H.MetricLaw .trivial)
    (ha : Admit H τ q)
    (hd : ∀ s hs, D H τ q (diag s hs) = 0) :
    q.Compares H (.id _) τ := by
  classical
  have w (s : Finset X) : q.width τ s = H.width .trivial s := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [width_empty, width_empty]
    specialize hd s hs
    rw [diag, D, normPrice_mk, vec_one,
      div_eq_zero_iff] at hd
    have eq := hd.resolve_right τ.scale_ne
    change (H.eval _ _).unbotD 0 + _ - (q.eval _ _).unbotD 0 = 0 at eq
    rw [h.diag_one, ha.1.diag_one, show (Tariff.trivial (K := K)).side = 0 from rfl] at eq
    simp only [WithBot.unbotD_coe, Nat.card_fin, Nat.cast_ofNat] at eq
    apply mul_right_cancel₀ (Real.log_pos (show (1:ℝ)<2 by norm_num)).ne'
    linarith only [eq]
  have g (x y : X) : q.gap τ x y = H.gap .trivial x y := w _
  refine ⟨⟨⟨ha.1, fun s => by rw [w]; exact h.width_nonneg s, ?_⟩,
    fun x y => (g x y).trans (h.gap_eq x y)⟩, ha.2, fun _ => w⟩
  intro α β _ _ x y B t

  have full : (Format.single (α := α) x).IsFull := by
    intro z a b
    by_cases e : z = x
    · subst z
      exact ⟨a, by simp, fun y hy => by simp [hy]⟩
    · exact ⟨b, by simp [e], fun _ _ => by simp⟩
  rw [g]
  have k := ha.2.cost h.toWeakLaw full (h.move_cost x y α) B t
  rw [show (1 : Matrix α α K).map (RingHom.id _) = 1 from rfl, act_one] at k
  exact k.trans (add_le_add le_rfl (add_le_of_nonpos_right τ.op_one))

/-! ## Aggregation -/

variable [NumberField K] [Fintype I] {V : Places K I} {p : I → Price X K}

theorem loss_cont (H : Price X K) (V : Places K I) (x : Test X K) :
    ContinuousOn (fun p => loss H V p x) {p | Admits H V p} :=
  continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
    ((D_cont H (V.tar i) x).comp (continuous_apply i).continuousOn (fun _ h => h i))

omit [Fintype I] in
theorem compact (H : Price X K) (V : Places K I) : IsCompact {p | Admits H V p} :=
  isCompact_pi_infinite (fun i => isCompact_weakLaw_dominatedBy H (.id _) (V.tar i))

theorem loss_nonneg (h : H.Law .trivial) (ha : Admits H V p) {x} (hx : x ≠ 0) :
    0 ≤ loss H V p x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (V.v i).weight_pos.le (D_nonneg h (ha i) hx)

theorem of_loss_zero (h : H.Law .trivial) (ha : Admits H V p) {x} (hx : x ≠ 0)
    (hl : loss H V p x = 0) (i : I) : D H (V.tar i) (p i) x = 0 :=
  (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (V.v i).weight_pos.le (D_nonneg h (ha i) hx))).mp hl i (Finset.mem_univ _)))
      |>.resolve_left (V.v i).weight_pos.ne'

theorem loss_mul (h : H.Law .trivial) (ha : Admits H V p) {x y}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    loss H V p (x * y) = loss H V p x + loss H V p y := by
  unfold loss
  simp_rw [fun i => D_mul h (ha i) hx hy, mul_add]
  exact Finset.sum_add_distrib

theorem ht_mul {x y : Test X K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ht (x * y) = ht x + ht y := by
  induction x using Test.ind
  induction y using Test.ind
  rw [Test.mk_mul, ht_mk, ht_mk, ht_mk]
  exact height_outer (Test.mk_eq_zero.not.mp hx) (Test.mk_eq_zero.not.mp hy)

theorem ht_diag (s : Finset X) (hs : s.Nonempty) :
    ht (diag (K := K) s hs) = Real.log 2 / 2 := by
  rw [diag, ht_mk, height_one, Nat.card_fin, Nat.cast_ofNat]

omit [NumberField K] in
private theorem on_prod (f : Test X K → ℝ)
    (h : ∀ {x y}, x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y)
    {J : Type} (s : Finset J) (x : J → Test X K) (hx : ∀ j, x j ≠ 0) :
    f (∏ j ∈ s, x j) = ∑ j ∈ s, f (x j) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (h one_ne_zero one_ne_zero).symm
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      h (hx j) (Finset.prod_ne_zero_iff.mpr (fun _ _ => hx _)), ih]

theorem ht_relabel (f : X → X) (x : Test X K) : ht (Test.relabel f x) = ht x := by
  induction x using Test.ind
  rw [Test.relabel_mk, ht_mk, ht_mk]

theorem relabel {f : X → X} (inv : H.along f = H) (ha : Admits H V p) :
    Admits H V (fun i => (p i).along f) ∧
    ∀ x, loss H V (fun i => (p i).along f) x = loss H V p (Test.relabel f x) := by
  constructor
  · intro i
    refine ⟨(ha i).1.along f, ?_⟩
    rw [← inv]
    exact (ha i).2.along f
  intro x
  induction x using Test.ind
  rw [Test.relabel_mk]
  refine Finset.sum_congr rfl (fun i _ => ?_)

  rw [D_eq, D_eq]
  unfold deficit
  rw [along_eval, ← along_eval H, inv]

theorem translated_budget [EnvelopeAPI] [Nonempty X] (h : H.Law .trivial)
    (hh : H.HeightBound) (V : Places K I)
    {G : Type} [Fintype G] [Nonempty G] (f : G → X → X)
    (inv : ∀ g, H.along (f g) = H)
    {x r} (hx : x ≠ 0) (pack : Packs H (∏ g, Test.relabel (f g) x) r)
    {a : ℝ} (hr : Fintype.card G * a ≤ r) :
    ∃ p, Admits H V p ∧ loss H V p x ≤ ht x - a := by
  have hn (g : G) : Test.relabel (f g) x ≠ 0 := by simp [hx]
  obtain ⟨p,ha,k⟩ := pack.budget h hh V
    (Finset.prod_ne_zero_iff.mpr (fun g _ => hn g))
  rw [on_prod _ (loss_mul h ha) _ _ hn, on_prod _ ht_mul _ _ hn] at k
  simp_rw [ht_relabel] at k
  have le : (∑ g, loss H V p (Test.relabel (f g) x)) ≤ ∑ _ : G, (ht x - a) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const (b := a), Finset.card_univ, nsmul_eq_mul]
    exact k.trans (sub_le_sub_left hr _)
  obtain ⟨g,_,hg⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty le
  obtain ⟨h₁,h₂⟩ := relabel (inv g) ha
  exact ⟨_, h₁, (h₂ x).trans_le hg⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Compactness with arbitrarily many test penalties (allow repeated tests). -/
private theorem penalties {P J : Type} [TopologicalSpace P] [T2Space P]
    {s : Set P} (hc : IsCompact s)
    {f : P → ℝ} {g : J → P → ℝ} (hf : ContinuousOn f s)
    (hg : ∀ j, ContinuousOn (g j) s) (hn : ∀ j, ∀ p ∈ s, 0 ≤ g j p) (b : ℝ)
    (k : ∀ (t : Finset (J × ℕ)) (ε : ℝ), 0 < ε →
      ∃ p ∈ s, f p + ∑ i ∈ t, g i.1 p ≤ b + ε) :
    ∃ p ∈ s, f p ≤ b ∧ ∀ j, g j p = 0 := by
  classical
  let F (t : Finset (J × ℕ)) (p : P) := f p + ∑ i ∈ t, g i.1 p
  have hF (t) : ContinuousOn (F t) s :=
    hf.add (continuousOn_finsetSum t (fun _ _ => hg _))
  let G t := s ∩ F t ⁻¹' Set.Iic b
  have closed (t) : IsClosed (G t) :=
    (hF t).preimage_isClosed_of_isClosed hc.isClosed isClosed_Iic
  have anti : Antitone G :=
    fun _ _ h _ hp => ⟨hp.1,
      le_trans (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg h
        (fun _ _ _ => hn _ _ hp.1))) hp.2⟩
  have ne (t) : (G t).Nonempty := by
    obtain ⟨p,hp,_⟩ := k t 1 zero_lt_one

    obtain ⟨q,hq,m⟩ := hc.exists_isMinOn ⟨p,hp⟩ (hF t)
    refine ⟨q,hq, show F t q ≤ b from le_of_forall_pos_le_add fun ε hε => ?_⟩
    obtain ⟨r,hr,e⟩ := k t ε hε
    exact (m hr).trans e
  obtain ⟨p,h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed G
    (fun t u => ⟨t ∪ u, anti Finset.subset_union_left, anti Finset.subset_union_right⟩)
    ne (fun t => hc.of_isClosed_subset (closed t) Set.inter_subset_left) closed
  rw [Set.mem_iInter] at h
  have hp := (h ∅).1
  have le (t : Finset (J × ℕ)) : f p + ∑ i ∈ t, g i.1 p ≤ b := (h t).2
  refine ⟨p,hp,by simpa using le ∅,fun j => ?_⟩
  by_contra! pos
  obtain ⟨n,hn'⟩ := exists_nat_gt ((b - f p) / g j p)
  let e : ℕ ↪ J × ℕ := ⟨fun i => (j,i), fun _ _ h => congrArg Prod.snd h⟩
  have he : f p + n * g j p ≤ b := by simpa [e] using le ((Finset.range n).map e)
  linarith only [he, (div_lt_iff₀ ((hn j p hp).lt_of_ne pos.symm)).mp hn']

/-! ## Finish with parity packing -/

variable [EnvelopeAPI] [PlacementAPI] [WidthAPI]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  (h : H.MetricLaw .trivial) (hg : H.Homogeneous) (hh : H.HeightBound)

include h hg hh in
theorem finite_penalties (V : Places K I) {x} (hx : x ≠ 0)
    {J : Type} [Fintype J] (s : J → Finset X) (hs : ∀ j, (s j).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p, Admits H V p ∧
      loss H V p x + ∑ j, loss H V p (diag (s j) (hs j)) ≤ ht x + ε := by
  classical
  let b := Real.log 2 / 2
  let n : ℝ := Fintype.card J
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let δ := ε / (n+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have le : n * δ ≤ ε :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  let y : J → Test X K := fun j => diag (s j) (hs j)
  have hy (j) : y j ≠ 0 := diag_ne _ _

  have hprod : (∏ j, y j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hy j
  obtain ⟨G,_,_,v,r,hr,pack⟩ := parity h hg (Finset.univ.biUnion s) hδ
  let f := fun g x => v g + x
  have inv (g) : H.along (f g) = H := Price.ext fun A t => by
    rw [along_eval]
    exact h.eval_shift rfl (flatGap_dist h.gap_eq) _ _ _
  have comb : Packs H (∏ g, Test.relabel (f g) (x * ∏ j, y j)) (n * r) := by
    simp_rw [map_mul, map_prod]
    rw [Finset.prod_mul_distrib, Finset.prod_comm (f := fun g j => Test.relabel (f g) (y j)),
      show n * r = 0 + ∑ _ : J, r by simp [n]]
    refine (packs_trivial H _).mul h.toWeakLaw (packs_prod h.toWeakLaw (fun j => ?_) _)
    exact pack (s j) (Finset.subset_biUnion_of_mem s (Finset.mem_univ j)) (hs j)
  have pay : (Fintype.card G : ℝ) * (n * (b - δ)) ≤ n * r :=
    (mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left hr hn)
  obtain ⟨p,ha,k⟩ := translated_budget h.toLaw hh V f inv (mul_ne_zero hx hprod) comb pay
  have he : (∑ j, ht (y j)) = n * b := by simp [y, ht_diag, n, b]

  rw [loss_mul h.toLaw ha hx hprod, ht_mul hx hprod,
    on_prod _ (loss_mul h.toLaw ha) _ _ hy, on_prod _ ht_mul _ _ hy, he] at k
  refine ⟨p,ha,k.trans ?_⟩
  linarith only [le]

include h hg hh in
theorem calibrated_budget (V : Places K I) {x} (hx : x ≠ 0) :
    ∃ p : I → Price X K, (∀ i, (p i).Compares H (.id _) (V.tar i)) ∧
      loss H V p x ≤ ht x := by
  let d (j : {s : Finset X // s.Nonempty}) : Test X K := diag j.1 j.2
  have hd (j) : d j ≠ 0 := diag_ne _ _
  have k (t : Finset ({s : Finset X // s.Nonempty} × ℕ)) (ε : ℝ) (hε : 0 < ε) :
      ∃ p, Admits H V p ∧ loss H V p x + ∑ i ∈ t, loss H V p (d i.1) ≤ ht x + ε := by
    obtain ⟨p,ha,k⟩ := finite_penalties h hg hh V hx (fun i : ↥t => i.val.1.val)
      (fun i => i.val.1.property) hε
    refine ⟨p,ha,?_⟩
    rw [← Finset.sum_attach]
    exact k
  obtain ⟨p,ha,c,z⟩ := penalties (compact H V) (loss_cont H V x)
    (fun j => loss_cont H V (d j)) (fun j _ ha => loss_nonneg h.toLaw ha (hd j)) _ k
  exact ⟨p,fun i => calibrated h (ha i) (fun s hs =>
    of_loss_zero h.toLaw ha (hd ⟨s,hs⟩) (z ⟨s,hs⟩) i), c⟩

include h hg hh in
public theorem single : H.SingleWitness .all := by
  intro I _ v hv _ c hc τ α _ A t ht'
  let V : Places K I := ⟨⟨v,hv⟩,c,hc⟩
  obtain ⟨p,comp,k⟩ := calibrated_budget h hg hh V (x := Test.mk A t)
    (Test.mk_eq_zero.not.mpr ht')
  rw [ht_mk, loss] at k
  simp_rw [D_eq] at k
  exact ⟨p,comp,k⟩

end OAI.NumberTheory.Langlands.Tensor.Calibration
