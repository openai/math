module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Segment
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Burst.Polar
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Hear
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Beam

/-!
# Segment calculus

* concatenate (many) segments;
* truncate;
* forward-trim by paying a depth coupon.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open MT NumberField

variable {W : Web} [FineWeb W] {K : GField}
  {s : Set ℕ} {a b n : ℕ} {H w c : ℝ} {g : Target W K}

namespace Burst

variable {x y : Burst W K}

lemma Hits.weaken (hx : x.Hits g) {g'} (h : g' ≤ g) : x.Hits g' :=
  fun i m hm => (hx i m hm).mono (h i)

lemma Hits.zero : Hits 0 g :=
  fun _ _ _ => Model.ear_const ..

lemma Hits.add (hx : x.Hits g) (hy : y.Hits g) : (x+y).Hits g :=
  fun i m h => ear_add (hx i m h.1) (hy i m h.2)

lemma Hits.sum {ι : Type*} {I : Finset ι} {x : ι → Burst W K}
    (h : ∀ i ∈ I, (x i).Hits g) : (∑ i ∈ I, x i).Hits g := by
  intro j m hm
  rw [deal_sum,Deal.ask_sum] at hm
  rw [out_sum]
  exact ear_sum (fun i hi => h i hi j m (hm i hi))

def shift (x : Burst W K) (j : ℕ) : Burst W K :=
  ⟨x.deal,(W.p : Ω → 𝓞 K)^j * x.out⟩

omit [FineWeb W] in
lemma Polar.shift (hx : x.Polar s H a b c) (j : ℕ) :
    (x.shift j).Polar s H (j+a) (j+b) c := by
  have read (n) (m : Model (W.B W.z)) : Warm m H ((x.shift j).dig (j+n)) ↔ Warm m H (x.dig n) :=
    Warm.shifted_iff rfl
  have req : (x.shift j).req H (j+b) = x.req H b := by
    funext m; apply propext; exact and_congr Iff.rfl (read b m)
  refine ⟨Nat.add_le_add_left hx.le j,
    ⟨hx.good.good,hx.good.uses.map (((W.p : 𝓞 K)^j) * ·)⟩,
    fun m h => (read a m).mpr (hx.clear m h),?_⟩
  rw [Burst.gain,req,bill_add,bill_add,add_sub_add_left_eq_sub]
  exact hx.bound

lemma Polar.range {S : ℕ → Set ℕ} {x : ℕ → Burst W K} {R : ℕ → ℝ} {pos : ℕ → ℕ}
    {n : ℕ}
    (h : ∀ i < n, (x i).Polar (S i) H (pos i) (pos (i+1)) (R i))
    (hd : Pairwise (fun i j => Disjoint (S i) (S j))) :
    (∑ i ∈ Finset.range n, x i).Polar (⋃ i < n, S i)
      H (pos 0) (pos n) (∑ i ∈ Finset.range n, R i) := by
  induction n with
  | zero => rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty]; exact Polar.zero
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    have ih' := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    refine (ih'.concat (h n n.lt_succ_self) ?_).mono (Set.union_subset ?_
      (Set.subset_biUnion_of_mem n.lt_succ_self))
    · simp only [Set.disjoint_iUnion_left]
      exact fun i hi => hd hi.ne
    · exact Set.biUnion_subset_biUnion_left (fun _ => Nat.lt_succ_of_lt)

lemma Polar.back (hx : x.Polar s H a b c) (hH : 0 ≤ H)
    (han : a ≤ n) (hnb : n ≤ b) :
    x.Polar s H a n c := by
  refine ⟨han,hx.good,hx.clear,?_⟩
  have hp : price W.δ (x.req H b) ≤ price W.δ (x.req H n) + (bill W K H b - bill W K H n) := by
    rw [← depth_bill (n := n) W.z hH]
    refine price_depth hH (hx.good.req ..) hx.good.uses (depth_mono hnb hH le_rfl) ?_
      (fun _ hm h => ⟨hm.1,h⟩)
    intro m hm
    exact (ear_depth (m.tap_zero hx.good.uses)).mpr hm.2
  have e := hx.bound
  unfold gain at e ⊢
  linarith only [e,hp]

end Burst

namespace Segment

lemma weaken_goal (hx : Segment g H a b w c) {g'} (h : g' ≤ g) :
    Segment g' H a b w c := by
  intro s hs
  obtain ⟨x,hx,wx,qx⟩ := hx s hs
  exact ⟨x,hx,wx,qx.weaken h⟩

lemma zero : Segment g H n n w 0 :=
  fun _ _ => ⟨0,Burst.Polar.zero,Fits.zero,Burst.Hits.zero⟩

lemma idle (h : a ≤ b) :
    Segment g H a b w (bill W K H b - bill W K H a) :=
  fun _ _ => ⟨0,Burst.Polar.idle h,Fits.zero,Burst.Hits.zero⟩

lemma concat {q} (hx : Segment g H a n w c) (hy : Segment g H n b w q) :
    Segment g H a b (w+1) (c+q) := by
  intro s hs
  obtain ⟨u,v,rfl,d,hu,hv⟩ := split_two hs
  obtain ⟨x,hx,wx,qx⟩ := hx u hu
  obtain ⟨y,hy,wy,qy⟩ := hy v hv
  exact ⟨x+y,hx.concat hy d,wx.add wy,qx.add qy⟩

lemma concat_range {R : ℕ → ℝ} {pos : ℕ → ℕ} {u : ℝ}
    (h : ∀ i < n, Segment g H (pos i) (pos (i+1)) w (R i)) (hu : n ≤ Real.exp u) :
    Segment g H (pos 0) (pos n) (w+u) (∑ i ∈ Finset.range n, R i) := by
  intro s hs
  obtain ⟨S,hs',hinf,hd⟩ := split_many hs ℕ
  choose! x hx wx qx using fun i hi => h i hi (S i) (hinf i)
  refine ⟨_,(Burst.Polar.range hx hd).mono
    (Set.iUnion_subset (fun i => Set.iUnion_subset (fun _ => hs' i))),?_,
    Burst.Hits.sum (fun i hi => qx i (Finset.mem_range.mp hi))⟩
  rw [Burst.out_sum]
  exact Fits.sum (fun i hi => wx i (Finset.mem_range.mp hi)) (by simpa)

lemma back (hx : Segment g H a b w c) (hH : 0 ≤ H) (han : a ≤ n) (hnb : n ≤ b) :
    Segment g H a n w c := by
  intro s hs
  obtain ⟨x,hx,wx,qx⟩ := hx s hs
  exact ⟨x,hx.back hH han hnb,wx,qx⟩

/-- Skip n initial digits by taking advantage of the echo
already activated. -/
lemma trim (hx : Segment g H 0 b w c) (hH : 0 ≤ H) (hnb : n ≤ b)
    (h : g W.z ≤ depth (W.B W.z) K W.p n H) :
    Segment g H n b w (c - (g W.z).fee W.δ) := by
  intro s hs
  obtain ⟨x,hx,wx,qx⟩ := hx s hs
  let fee := bill W K H n - (g W.z).fee W.δ
  let D : Ctx (W.B W.z) := fun m => Warm m H (x.dig n)
  let y : Burst W K := ⟨x.deal.upgrade D fee,x.out⟩
  have gd := hx.good.good
  have gy : y.Good s := by
    refine ⟨gd.upgrade (Warm.usesCtx (hx.good.uses_dig _)) (fun E ge he => ?_),hx.good.uses⟩
    exact sub_le_iff_le_add'.mpr (price_depth hH ge hx.good.uses h
      (fun m hm => qx _ m (gd.claim m (he m hm))) (fun _ hm hd => ⟨hm,hd⟩))
  refine ⟨y,⟨hnb,gy,fun _ hm => hm.2,?_⟩,wx,qx⟩
  have hp : price W.δ (x.req H b) ≤ price W.δ (y.req H b) :=
    PriceAPI.mono W.nonneg (gy.req ..) (fun _ hm => ⟨hm.1.1,hm.2⟩)
  have hg := hx.bound
  rw [bill_zero, Burst.gain] at hg
  rw [Burst.gain, show y.deal.budget = x.deal.budget + fee by rfl]
  unfold fee
  linarith only [hp,hg]

/-- Digit translation. -/
lemma shift (hx : Segment g H a b w c) (j : ℕ)
    (hg : ∀ i, ((g i).pull (AddMonoidHom.mulLeft ((W.p : 𝓞 K)^j))) ≤ g i) :
    Segment g H (j+a) (j+b) (j*W.L+w) c := by
  intro s hs
  obtain ⟨x,hx,wx,qx⟩ := hx s hs
  exact ⟨_,hx.shift j,wx.shift W.p j,fun i m h => (qx _ m h).map (hg i)⟩

end Segment

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

/-!
# Basis-parallel segments and scan-parallel segments

Two ways of running bursts in parallel to produce a segment.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open MT NumberField ArithmeticIntersections Real

variable {K : GField} {W : Web} [FineWeb W]

/-- A nonuniform basis loss for passing from segments over
the bottom field to those over `K`. -/
def BasisCost (K : GField) (v : ℝ) : Prop :=
  ∀ w : ℝ, ∀ x : OKMod.Index K → 𝓞 Q, (∀ i, SmallAt (x i) (exp w)) →
    SmallAt (combo K x) (exp (w+v))

lemma exists_basisCost (K : GField) : ∃ v ≥ 0, BasisCost K v :=
  basis_loss K

namespace Segment

variable {a b : ℕ} {H w c : ℝ} {g : Target W K}

lemma basis {v} {e : Target W Q} (hx : Segment e H a b w c)
    (hb : BasisCost K v) (hg : ∀ i p, (g i).pull p ≤ e i) :
    Segment g H a b (w+v) (K.d * c) := by
  intro s hs
  obtain ⟨t,ht,hi,hd⟩ := split_many hs (OKMod.Index K)
  choose x hx' fit hit using fun j => hx _ (hi j)
  let z : Burst W K :=
    ⟨∑ j, (x j).deal, fun ω => combo K (fun j => (x j).out ω)⟩
  have gx (j) := ((hx' j).good.mono (ht j))
  have gz : z.Good s := by
    refine ⟨Deal.Good.sum (fun j _ => (gx j).good), ?_⟩
    exact ((Combines.uses s).pi _ (fun j => (gx j).uses)).map (combo K)
  have hab : a ≤ b := by obtain ⟨_,h,_,_⟩ := hx s hs; exact h.le
  have pool (m) (h : z.deal.pool m) : ∀ j, (x j).deal.pool m :=
    fun j => (Deal.pool_sum _ _ _).mp h j (Finset.mem_univ j)
  have read (m : Model (W.B W.z)) (n) :
      Warm m H (z.dig n) ↔ ∀ j, Warm m H ((x j).dig n) :=
    warm_combo (fun j => (x j).out)
  refine ⟨z,⟨hab,gz,fun m h => (read m a).mpr
    (fun j => (hx' j).clear m (pool m h j)),?_⟩, fun ω => hb _ _ (fun j => fit j ω),?_⟩
  · calc
      _ = ∑ _j : OKMod.Index K, (bill W Q H b - bill W Q H a - c) := by
        have h : Nat.card (OKMod.Index K) = K.d := OKMod.card_index K
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, h]
        unfold bill
        rw [d_Q, Nat.cast_one, nsmul_eq_mul]
        ring
      _ ≤ ∑ j, (x j).gain H b := Finset.sum_le_sum (fun j _ => (hx' j).bound)
      _ ≤ z.gain H b := by
        have hz : z.deal.budget = ∑ j, (x j).deal.budget := Deal.budget_sum ..
        unfold Burst.gain
        rw [Finset.sum_sub_distrib, hz]
        refine sub_le_sub ?_ le_rfl
        refine price_ge_sum W.nonneg hd (fun j => (hx' j).good.req ..) (gz.req ..) ?_
        exact fun m h j => ⟨pool m h.1 j,(read _ _).mp h.2 j⟩
  · intro i m hm
    let f (j) := (AddMonoidHom.mulLeft (RingOfIntegers.basis K j)).comp
      (up K).toAddMonoidHom
    have hz : z.out = ∑ j, (fun ω => f j ((x j).out ω)) := by
      funext ω; rw [Finset.sum_apply]; exact combo_eq _
    rw [hz]
    exact ear_sum (fun j hj => (hit j i m ((Deal.ask_sum _ _ _ _).mp hm j hj)).map (hg _ _))

lemma parallel {ι : Type*} [Fintype ι] (mask : ι → Set ℕ)
    (gain : ι → ℝ) {u} (hab : a ≤ b)
    (rows : ∀ i s, s.Infinite → ∃ x : Burst W K,
      x.Inter s H b (mask i) a (gain i) ∧ Fits x.out w ∧ x.Hits g)
    (hd : Pairwise (fun i j => Disjoint (mask i) (mask j)))
    (hu : Nat.card ι ≤ exp u)
    (hc : bill W K H b - bill W K H a - c ≤ ∑ i, gain i) :
    Segment g H a b (w+u) c := by
  intro s hs
  obtain ⟨t,ht,hi,hdt⟩ := split_many hs ι
  choose x scan fit hit using fun i => rows i _ (hi i)
  have sum : (∑ i, x i).Inter s H b (⋃ i ∈ Finset.univ, mask i) a (∑ i, gain i) :=
    (Game.Scan.sum hab hdt hd (fun i _ => scan i)).widen
      (Set.iUnion_subset (fun i => Set.iUnion_subset (fun _ => ht i)))
  refine ⟨_,sum.polar hc,?_,Burst.Hits.sum (fun i _ => hit i)⟩
  rw [Burst.out_sum]
  exact Fits.sum (fun i _ => fit i) (by simpa [Nat.card_eq_fintype_card] using hu)

lemma bulk {stride layers : ℕ} {u}
    (eq : b = a + stride*layers) (hu : stride ≤ exp u)
    (rows : ∀ j < stride, ∀ s : Set ℕ, s.Infinite → ∃ x : Burst W K,
      x.Inter s H b {d | (d-a)%stride = j} a (bill W K H layers - c) ∧
      Fits x.out w ∧ x.Hits g) :
    Segment g H a b (w+u) (stride*c) := by
  subst b
  refine Segment.parallel (fun j : Fin stride => {d | (d-a)%stride = j})
    (fun _ => bill W K H layers - c) (by omega) (fun j => rows j j.isLt)
    ?_ (by simpa) ?_
  · intro i j hij
    exact Set.disjoint_left.mpr (fun _ hi hj => hij (Fin.ext (Eq.trans (Eq.symm hi) hj)))
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      bill_add, add_sub_cancel_left]
    unfold bill
    rw [Nat.cast_mul]
    exact le_of_eq (by ring)

end Segment
end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
