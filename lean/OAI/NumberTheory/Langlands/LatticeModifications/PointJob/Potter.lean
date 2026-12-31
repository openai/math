module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lining
public import OAI.NumberTheory.Langlands.LatticeModifications.PointJob.Silver
public import OAI.NumberTheory.Langlands.LatticeModifications.PointJob.RawLeak
import OAI.Combinatorics.Langlands.GapSup

/-!
# Descent through a passive projector

A sensor on the big word passes to the **mirrored** small word,
not just deep but also with all-depth capture estimates. Further, the
net price on the big word equals the small-word price.
Both rely on transacting lots across the projector.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PointJob

open CategoryTheory.Langlands

open Filter
open scoped Ac
open Classical

variable [GenericKit.{0}]
section
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]

/-- Abstract projection for passive deletion. Target is `A` against
a mirror. `cost` is in source units. Crucial filling property:
projected reductions stitched to a sufficiently rich passive list
approximately contain the mirrored reduction.
-/
structure Potter (A W V : FB C) where
  mirror : Mirror A V
  cast : Sb (gen C W) → Sb (gen C V)
  turn (h : ℝ) : SupBotHom (Sb (win h W)) (Sb (win h V))
  leak : Leak W

section
variable {A B W V : FB C}

structure Potter.Serves (π : Potter A W V) (m : IsoA (A ⊗ₒ B) W) (e : ℝ) : Prop where
  shines : π.mirror.Shines
  small K : e * rk (π.cast K) ≤ rk K
  red h K : π.turn h (genRed h K) ≤ genRed h (π.cast K)
  loss h X Y : e * gap (π.turn h X) (π.turn h Y) ≤ gap X Y
  cost h X : π.leak.cost h X = rk X - e * rk (π.turn h X)
  push {h : ℝ} (pos : 0 < h) (x y Z) :
    e * gap (π.turn h (genRed h (stitched m x y))) (π.mirror.see h Z) ≤
      gap (genRed h x) Z * rk y
  rich {δ : ℝ} (pos : 0 < δ) (lt : δ < 1) (x s)
    (rich : ∀ H : ℝ, 0 < H → (1-δ)*e*H ≤ rk (bid H s))
    {h : ℝ} (pos' : 0 < h) :
    gap (genRed h (π.mirror.ray x)) (π.turn h (bid h (s.image (stitched m x)))) ≤
      δ * rk x * h

end

end

variable {I : Type} {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {U : UFrame I}
  {A B W V : ∀ i, FB (C i)}
  {P : PointJob C A} {Q : PointJob C W}
  {m : ∀ i, IsoA (A i ⊗ₒ B i) (W i)} {e : I → ℝ}
  {π : ∀ i, Potter (A i) (W i) (V i)} {j η : ℝ}

structure Turn (P : PointJob C A) (Q : PointJob C W) (U : UFrame I)
    (m : ∀ i, IsoA (A i ⊗ₒ B i) (W i)) (e : I → ℝ)
    (π : ∀ i, Potter (A i) (W i) (V i)) : Prop
    extends Overcoat P Q U m e where
  serves i : (π i).Serves (m i) (e i)

omit [GenericKit] in
lemma tallyPaid {ι : Type*} (s : Finset ι) {a b K k z : ℝ}
    (c : s.card * a ≤ K * b) (hk : 0 ≤ k) (hz : 0 ≤ z)
    {f : ι → ℝ} (h : ∀ x ∈ s, f x ≤ k * a * z) :
    ∑ x ∈ s, f x ≤ k * K * b * z := by
  apply (Finset.sum_le_card_nsmul s f _ h).trans
  rw [nsmul_eq_mul, ← mul_assoc, mul_left_comm, mul_assoc k K]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c hk) hz

namespace Turn

open Combinatorics.Langlands

variable (t : Turn P Q U m e π)
include t

local notation "R" => P.reflect (fun i => Potter.mirror (π i))

lemma lot (hj : 0 < j) {ε : ℝ} (he : 0 < ε) :
    ∃ k > (0 : ℝ), ∀ᶠ i in U.f, ∀ D > 0, ∀ x ∈ (R).box i D,
      ∃ s : Finset (Sb (gen (C i) (W i))), (↑s : Set _) ⊆ Q.box i D ∧
        s.card * Q.mass i ≤ k * P.mass i * e i ∧
        gap (genRed (j*D) x) ((π i).turn _ (bid (j*D) s)) ≤ ε * P.mass i * D := by
  obtain ⟨c,hc,g⟩ := t.coat
  obtain ⟨δ,hd,hd'⟩ := exists_between (lt_min one_pos (div_pos he (mul_pos hc hj)))
  obtain ⟨lt,sml⟩ := lt_min_iff.mp hd'
  obtain ⟨k,hk,f⟩ := t.fill hd lt
  refine ⟨k,hk,?_⟩
  filter_upwards [g,f,t.positive,t.positive'] with i g f p q D hD
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨s,mem,size,rich⟩ := f D hD x hx
  refine ⟨_, ?_, ?_, ((t.serves i).rich hd lt x s rich (mul_pos hj hD)).trans ?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact mem z hz
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) q.1.le).trans size
  · calc
      _ ≤ δ * (c * P.mass i) * (j*D) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((g D hD).1 x hx) hd.le)
          (mul_pos hj hD).le
      _ = (δ * (c*j)) * P.mass i * D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((lt_div_iff₀ (mul_pos hc hj)).mp sml).le p.1.le) hD.le

lemma buy (hj : 0 < j) {K ε : ℝ} (hK : 0 < K) (he : 0 < ε) :
    ∃ k > 0, ∀ᶠ i in U.f, ∀ D > 0, ∀ s, (R).Offers i D K s →
      ∃ s', Q.Offers i D k s' ∧
        gap (bid (j*D) s) ((π i).turn _ (bid (j*D) s')) ≤ ε * P.unit i * D := by
  obtain ⟨k,hk,g⟩ := t.lot hj (div_pos he hK)
  refine ⟨_,mul_pos hk hK,?_⟩
  filter_upwards [g,t.units,t.positive'] with i g u q D hD s hs
  choose! f mem size err using g D hD
  have c : s.card * P.mass i ≤ K * P.unit i := hs.2
  refine ⟨s.biUnion f, ⟨?_,?_⟩, ?_⟩
  · intro y hy
    obtain ⟨x,hx,h⟩ := Finset.mem_biUnion.mp hy
    exact mem x (hs.1 hx) h
  · apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_biUnion_le) q.1.le).trans
    rw [Nat.cast_sum,Finset.sum_mul,u, ← mul_assoc _ _ (e i)]
    exact tallyPaid s c hk.le (t.extra i).le (fun x hx => size x (hs.1 hx))
  · apply (gap_sup_left ..).trans
    conv_rhs => rw [← div_mul_cancel₀ ε hK.ne']
    refine tallyPaid s c (div_pos he hK).le hD.le fun x hx => ?_
    apply le_trans (gap_anti_right ?_ _) (err x (hs.1 hx))
    refine OrderHomClass.monotone _ (Finset.sup_mono ?_)
    exact fun y hy => Finset.mem_biUnion.mpr ⟨x,hx,hy⟩

variable {K : ∀ i, Sb (gen (C i) (W i))}

lemma small (h : Q.Small U j K η) :
    (R).Small U j (fun i => (π i).cast (K i)) η := by
  intro ε he
  filter_upwards [t.units,h _ he] with i u k
  apply le_of_mul_le_mul_left ((t.serves i).small _ |>.trans ?_) (t.extra i)
  rw [t.forecast,u,← mul_assoc,mul_comm _ (e i)] at k
  exact k

lemma strong (hj : 0 < j) (h : Q.Strong U j K) :
    (R).Strong U j (fun i => (π i).cast (K i)) := by
  intro ε he
  obtain ⟨k,hk,b⟩ := t.lot hj (half_pos he)
  have hp := div_pos (half_pos he) hk
  filter_upwards [b,h _ hp] with i b h
  filter_upwards [h,eventually_gt_atTop 0] with D h hD x hx
  obtain ⟨s,mem,c,err⟩ := b D hD x hx
  apply (gap_triangle ..).trans
  rw [show ε * (R).mass i * D = ε/2 * P.mass i * D + ε/2 * P.mass i * D by
    unfold reflect; dsimp; ring]
  apply add_le_add err
  apply (gap_anti_right ((t.serves i).red _ _) _).trans
  apply le_of_mul_le_mul_left ((t.serves i).loss _ _ _ |>.trans ?_) (t.extra i)
  rw [mul_assoc] at c
  apply (gap_sup_left ..).trans
  exact (tallyPaid s c hp.le hD.le (fun y hy => h y (mem hy))).trans_eq (by
    rw [div_mul_cancel₀ _ hk.ne']; ring)

lemma captures (hj : 0 < j) (h : Q.Captures U j K η) :
    (R).Captures U j (fun i => (π i).cast (K i)) η := by
  intro b hb k hk ε he
  obtain ⟨k',hk',buy⟩ := t.buy hj hk (half_pos he)
  filter_upwards [buy,h b hb _ hk' _ (half_pos he),t.units] with i buy h u D hD s hs
  obtain ⟨s',hs',err⟩ := buy D (hb.trans_le hD) s hs
  apply (gap_triangle ..).trans
  rw [show η*j+ε = ε/2+(η*j+ε/2) by ring,add_mul,add_mul]
  apply add_le_add err
  apply (gap_anti_right ((t.serves i).red _ _) _).trans
  apply le_of_mul_le_mul_left ((t.serves i).loss _ _ _ |>.trans ?_) (t.extra i)
  exact (h D hD s' hs').trans_eq (by rw [u]; unfold reflect; dsimp; ring)

lemma silver (hj : 0 < j) (h : Q.Strong U j K)
    (sm : Q.Small U j K η) (c : Q.Captures U j K η) :
    P.Silver U j η :=
  ⟨_,_, .of_forall (fun i => (t.serves i).shines),
    _, t.strong hj h,t.small sm,t.captures hj c⟩

/-- The small-word price is exactly the net price on the big word. -/
lemma net (hj : 0 < j) {D : I → ℝ} {Z} (q : P.RawQuote U D j Z) :
    Q.NetQuote U (fun i => (π i).leak) D j Z where
  lower {ε} he := by
    obtain ⟨k,hk,g⟩ := q.lower (half_pos he)
    obtain ⟨k',hk',b⟩ := t.buy hj hk (half_pos he)
    refine ⟨k',hk',?_⟩
    filter_upwards [g,b,q.depth_pos,t.units,t.positive] with i g b hD u p
    obtain ⟨s,hs,price⟩ := g
    obtain ⟨s',hs',err⟩ := b _ hD _ (hs.reflect _ p.1)
    have cheap := (sub_rk_le_gap ..).trans err
    rw [(t.serves i).shines.bid_eq, RankHom.rk_apply, (t.serves i).shines.weight, one_mul] at cheap
    refine ⟨_,hs',?_⟩
    rw [Leak.keeps,(t.serves i).cost,sub_sub_cancel,u,
      show (Z-ε) * (P.unit i * e i) * D i = e i * ((Z-ε)*P.unit i*D i) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [price,cheap]) (t.extra i).le
  upper K0 ε he := by
    obtain ⟨k,hk,coat⟩ := t.coat
    let L := max 1 K0
    have hL : 0 < L := lt_max_of_lt_left one_pos
    have hr := div_pos (half_pos he) hL
    obtain ⟨M,-,buy⟩ := q.fill (div_pos hr hk)
    filter_upwards [t.units,t.positive',coat,buy,q.depth_pos,q.upper M (half_pos he)]
      with i u p coat buy hD top s hs
    obtain ⟨s',hs',fill⟩ := buy
    let Y := (π i).mirror.see _ (bid (j*D i) s')
    have lo : e i * rk Y ≤ (Z+ε/2) * Q.unit i * D i := by
      rw [u]
      unfold Y
      rw [RankHom.rk_apply, (t.serves i).shines.weight, one_mul]
      exact (mul_le_mul_of_nonneg_left (top _ hs') (t.extra i).le).trans_eq (by ring)
    rw [Leak.keeps,(t.serves i).cost,sub_sub_cancel]
    suffices e i * gap ((π i).turn _ (bid (j*D i) s)) Y ≤ ε/2 * Q.unit i * D i by
      have := (mul_le_mul_of_nonneg_left (sub_rk_le_gap ..) (t.extra i).le).trans this
      linarith only [this, lo]
    rw [bid,map_finset_sup]
    apply (mul_le_mul_of_nonneg_left (gap_sup_left ..) (t.extra i).le).trans
    rw [Finset.mul_sum, ← div_mul_cancel₀ (ε/2) hL.ne']
    refine tallyPaid s (hs.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) p.2.le))
      hr.le hD.le fun x hx => ?_
    obtain ⟨x,hx',y,rfl,cost⟩ := (coat _ hD).2 _ (hs.1 hx)
    apply ((t.serves i).push (mul_pos hj hD) _ _ _).trans
    let z := ε/2/L
    have hz := (div_pos hr hk).le
    calc
      _ ≤ z/k * P.mass i * D i * rk y :=
        mul_le_mul_of_nonneg_right (fill x hx') (rk_nonneg y)
      _ = z/k * (P.mass i * rk y) * D i := by ring
      _ ≤ z/k * (k * Q.mass i) * D i :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cost hz) hD.le
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hk.ne']

end Turn
end OAI.NumberTheory.Langlands.LatticeModifications.PointJob
