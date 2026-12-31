module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mid.Auction.Clearing
import OAI.Combinatorics.Langlands.GapSup

/-!
# Comparison arrows on auctions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mid

open CategoryTheory.Langlands

open Filter Topology
open scoped Ac

variable [GenericKit.{0}] {I : Type} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {X : I → Type}

/-- A raw index comparison. -/
structure Glass {M : Ac.{0}} [Abel M] [TauDepth M] [Measured M] [LengthComplete M]
    (X Y : FB M) where
  cut : Sb (gen M X) → Sb (gen M Y)
  red : ∀ d : ℝ, Sb (win d X) → Sb (win d Y)
  cost : ℝ
  cut_rk x : rk (cut x) = cost * rk x
  red_rk d x : rk (red d x) = cost * rk x
  bot d : red d ⊥ = ⊥
  sup d x y : red d (x ⊔ y) = red d x ⊔ red d y
  clear d x : red d (genRed d x) = genRed d (cut x)

namespace Glass

open Combinatorics.Langlands

variable {M : Ac.{0}} [Abel M] [TauDepth M] [Measured M] [LengthComplete M]
  {X Y : FB M} (g : Glass X Y)

lemma red_gap d x y :
    gap (g.red d x) (g.red d y) = g.cost * gap x y := by
  rw [gap_eq, ← g.sup, g.red_rk, g.red_rk, gap_eq, mul_sub]

private lemma gap_red {d} (hd : 0 < d) (x y : Sb (gen M Y)) :
    gap (genRed d x) (genRed d y) ≤ d * gap x y := by
  have h := rk_mono (sup_le (genRed_mono d (show x ≤ x ⊔ y from le_sup_left))
    (genRed_mono d le_sup_right))
  rw [gap_eq, gap_eq, rk_genRed, max_eq_left hd.le, mul_sub]
  rw [rk_genRed, max_eq_left hd.le] at h
  exact sub_le_sub h le_rfl

lemma through {ι : Type*} (s : Finset ι) {d} (hd : 0 < d) (x : ι → Sb (gen M X))
    (y : ι → Sb (gen M Y)) (δ : ℝ)
    (h : ∀ i ∈ s, rdist (g.cut (x i)) (y i) ≤ δ) :
    rdist (g.red d (s.sup (fun i => genRed d (x i)))) (s.sup (fun i => genRed d (y i))) ≤
      s.card * (d * δ) := by
  classical
  have e : ∀ t : Finset ι,
      g.red d (t.sup (fun i => genRed d (x i))) = t.sup (fun i => genRed d (g.cut (x i))) := by
    intro t
    induction t using Finset.induction with
    | empty => simp [g.bot]
    | insert i t _ ih => rw [Finset.sup_insert, Finset.sup_insert, g.sup, ih, g.clear]
  rw [e, rdist]
  apply (add_le_add (gap_sup ..) (gap_sup ..)).trans
  rw [← Finset.sum_add_distrib, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun i hi => (add_le_add (gap_red hd ..) (gap_red hd ..)).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h i hi) hd.le

end Glass

variable {Z : Zone X}

structure Loupe (a b : Auction C U Z) where
  g (i : I) : Glass (a.c.bundle i) (b.c.bundle i)
  ratio : Tendsto (fun i => (g i).cost * a.basis i / b.basis i) U.f (𝓝 1)
  fair x : a.c.Affordable U x ↔ b.c.Affordable U x
  near (d : Depth U) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ i in U.f, ∀ x ∈ Z.area i (d.t i),
      rdist ((g i).cut (a.c.cut i x)) (b.c.cut i x) ≤ ε * b.c.mass i

namespace Loupe

variable {a b : Auction C U Z} (g : Loupe a b)

def via (J : a.Jet) : b.Jet :=
  fun i => (g.g i).cut (J i)

lemma tendsto_bid {d} {x : LotList X} (ha : Allowed Z d x) (hx : a.c.Affordable U x)
    {j : ℝ} (hj : 0 < j) :
    Tendsto (fun i =>
      rdist ((g.g i).red _ (a.bid d x j i)) (b.bid d x j i) / b.scale d i) U.f (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun i =>
    l.trans_le (div_nonneg (rdist_nonneg ..) (b.scale_pos d i).le), ?_⟩
  intro ε he
  obtain ⟨k,hk,h⟩ := (g.fair _).mp hx
  let δ := (ε / 2) * b.s / (k * j)
  have hp : 0 < δ := div_pos (mul_pos (half_pos he) b.pos) (mul_pos hk hj)

  filter_upwards [ha,h,g.near d hp] with i ha hi hn
  refine ((div_le_iff₀ (b.scale_pos d i)).mpr ?_).trans_lt (half_lt_self he)
  apply ((g.g i).through (x i) (mul_pos hj (d.pos i)) _ _ _
    (fun p hp => hn p (ha _ hp))).trans
  calc
    _ = (x i).card * b.c.mass i * (δ * j * d.t i) := by ring
    _ ≤ k * b.c.unit i * (δ * j * d.t i) :=
      mul_le_mul_of_nonneg_right hi (mul_pos (mul_pos hp hj) (d.pos i)).le
    _ = ε/2 * b.scale d i := by
      rw [Auction.scale, Auction.basis]; dsimp [δ]; field_simp

lemma rate_lim {r : ℝ} {x : I → ℝ} :
    Tendsto (fun i => (g.g i).cost * x i / b.basis i) U.f (𝓝 r) ↔
    Tendsto (fun i => x i / a.basis i) U.f (𝓝 r) := by
  constructor
  · intro h
    have v := h.div g.ratio one_ne_zero
    rw [div_one] at v
    apply v.congr'
    filter_upwards [g.ratio.eventually (lt_mem_nhds zero_lt_one)] with i hi
    have c : (g.g i).cost ≠ 0 :=
      left_ne_zero_of_mul (div_ne_zero_iff.mp hi.ne').1
    simp only [Pi.div_apply]
    field_simp [(b.basis_pos i).ne', c]
  · intro h
    have v := g.ratio.mul h
    rw [one_mul] at v
    apply v.congr
    intro i
    field_simp [(a.basis_pos i).ne']


lemma scale_lim (d : Depth U) {r : ℝ} {x : I → ℝ} :
    Tendsto (fun i => (g.g i).cost * x i / b.scale d i) U.f (𝓝 r) ↔
    Tendsto (fun i => x i / a.scale d i) U.f (𝓝 r) := by
  simpa only [Auction.scale, div_div, ← mul_div_assoc, mul_comm (d.t _)]
    using g.rate_lim (r := r) (x := fun i => x i / d.t i)

include g in
lemma price_lim {d} {x : LotList X} (ha : Allowed Z d x) (hx : a.c.Affordable U x)
    {j : ℝ} (hj : 0 < j) (r : ℝ) :
    Tendsto (a.price d x j) U.f (𝓝 r) ↔ Tendsto (b.price d x j) U.f (𝓝 r) := by
  refine (g.scale_lim d).symm.trans (Auction.same_limit (g.tendsto_bid ha hx hj) ?_)
  refine .of_forall fun i => ?_
  rw [Auction.price, ← sub_div, abs_div, abs_of_pos (b.scale_pos d i), ← Glass.red_rk]
  exact div_le_div_of_nonneg_right (abs_rk_sub_le_rdist ..) (b.scale_pos d i).le

include g in
lemma account (d : Depth U) {j} (hj : 0 < j) : a.account d j = b.account d j := by
  ext r
  constructor
  · rintro ⟨x,ha,hx,l⟩
    exact ⟨x,ha,(g.fair _).mp hx,(g.price_lim ha hx hj r).mp l⟩
  · rintro ⟨x,ha,hx,l⟩
    have hx := (g.fair _).mpr hx
    exact ⟨x,ha,hx,(g.price_lim ha hx hj r).mpr l⟩

omit [GenericKit] in
private lemma fee {L : Type*} [Lattice L] [Ranked L] (x y z : L) :
    |gap x z - gap y z| ≤ rdist x y := by
  exact abs_sub_le_iff.mpr ⟨(sub_le_iff_le_add.mpr (gap_triangle ..)).trans
    (gap_le_rdist _ _), (sub_le_iff_le_add.mpr (gap_triangle ..)).trans
    ((gap_le_rdist _ _).trans_eq (rdist_comm _ _))⟩


lemma holds {j} (hj : 0 < j) (J : a.Jet) : a.Holds J j ↔ b.Holds (g.via J) j := by
  refine forall_congr' fun d => forall_congr' fun x => imp_congr_right fun ha => ?_
  rw [← g.fair]
  refine imp_congr_right fun hx => ?_
  refine (g.scale_lim d).symm.trans (Auction.same_limit (g.tendsto_bid ha hx hj) ?_)
  refine .of_forall fun i => ?_
  rw [← sub_div, abs_div, abs_of_pos (b.scale_pos d i), ← Glass.red_gap, Glass.clear]
  exact div_le_div_of_nonneg_right (fee _ _ _) (b.scale_pos d i).le

lemma wins {j} (hj : 0 < j) (J : a.Jet) : a.Wins J j ↔ b.Wins (g.via J) j :=
  and_congr (by simpa only [via, Glass.cut_rk] using
    (g.rate_lim (x := fun i => rk (J i)) (r := Z.ρ j)).symm) (g.holds hj J)

include g in
lemma clears {w} (h : a.Clears w) : b.Clears w where
  price hj d := g.account d hj.1 ▸ h.price hj d
  winners hj :=
    let ⟨_,k⟩ := h.winners hj
    ⟨_, (g.wins hj.1 _).mp k⟩

lemma back {w} (h : b.Clears w)
    (drop : ∀ j ∈ Set.Ioo 0 w, ∀ K, b.Wins K j → ∃ J, b.Close K (g.via J)) :
    a.Clears w where
  price hj d := (g.account d hj.1).symm ▸ h.price hj d
  winners hj :=
    let ⟨_,k⟩ := h.winners hj
    let ⟨_,e⟩ := drop _ hj _ k
    ⟨_, (g.wins hj.1 _).mpr (k.replace hj.1 e)⟩

end Loupe

end OAI.NumberTheory.Langlands.LatticeModifications.Mid
