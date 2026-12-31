module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Title

/-!
# Auctions for score comparison

The format is a common zone of pose-depth pairs and a price curve,
plus a capsule with an associated multiplier. An auction clears
on an aperture range if
* through every price the limiting length is the expected one;
* there are capturing jets.

Stable under matrix amplifications and approximate comparison of
individuals in the zone. We will use for changing scores.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mid

open Filter Topology
open scoped Ac

variable [GenericKit.{0}] {I : Type} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {X : I → Type}

structure Zone (X : I → Type) where
  area : ∀ i, ℝ → Set (X i)
  ρ : ℝ → ℝ
  cont : Continuous ρ
  mono : MonotoneOn ρ (Set.Ici 0)

structure Depth (U : UFrame I) where
  t : I → ℝ
  pos : ∀ i, 0 < t i
  macro' : ∃ b > 0, ∀ᶠ i in U.f, b ≤ t i

def Allowed (Z : Zone X) (d : Depth U) (a : LotList X) : Prop :=
  ∀ᶠ i in U.f, ∀ x ∈ a i, x ∈ Z.area i (d.t i)

structure Auction (C : I → Ac.{0})
    [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    (U : UFrame I) (Z : Zone X) where
  c : Capsule C X
  valid : c.Valid U
  s : ℝ
  pos : 0 < s

namespace Auction

open CategoryTheory.Langlands

variable {Z : Zone X} (b : Auction C U Z)

def lease : Lease b.c where
  area := Z.area
  r j := b.s * Z.ρ j

abbrev Jet := ∀ i, Sb (gen _ (b.c.bundle i))

def basis (i : I) := b.s * b.c.unit i

def scale (d : Depth U) (i : I) := b.basis i * d.t i

lemma basis_pos (i : I) : 0 < b.basis i :=
  mul_pos b.pos (b.c.unit_pos i)

lemma scale_pos (d : Depth U) (i : I) : 0 < b.scale d i :=
  mul_pos (b.basis_pos i) (d.pos i)

def bid (d : Depth U) (a : LotList X) (j : ℝ) (i : I) :=
  (a i).sup (fun x => genRed (j * d.t i) (b.c.cut i x))

def price (d : Depth U) (a : LotList X) (j : ℝ) (i : I) : ℝ :=
  rk (b.bid d a j i) / b.scale d i

def account (d : Depth U) (j : ℝ) : Set ℝ :=
  {r | ∃ a : LotList X, Allowed Z d a ∧ b.c.Affordable U a ∧ Tendsto (b.price d a j) U.f (𝓝 r)}

def Holds (J : b.Jet) (j : ℝ) : Prop :=
  ∀ d a, Allowed Z d a → b.c.Affordable U a →
    Tendsto (fun i => gap (b.bid d a j i) (genRed _ (J i)) / b.scale d i) U.f (𝓝 0)

def Wins (J : b.Jet) (j : ℝ) : Prop :=
  Tendsto (fun i => rk (J i) / b.basis i) U.f (𝓝 (Z.ρ j)) ∧ b.Holds J j

structure Clears (w : ℝ) : Prop where
  price {j : ℝ} (hj : j ∈ Set.Ioo 0 w) (d : Depth U) :
    IsLUB (b.account d j) (∫ x in (0 : ℝ)..j, Z.ρ x)
  winners {j : ℝ} (hj : j ∈ Set.Ioo 0 w) :
    ∃ J, b.Wins J j

lemma pool_bid (d : Depth U) (a : LotList X) (j : ℝ) (i : I) :
    PointJob.bid (j * d.t i) (Lease.pool b.c a i) = b.bid d a j i := by
  classical
  unfold PointJob.bid Lease.pool
  rw [Finset.sup_image]
  rfl

lemma holds (J : b.Jet) (j : ℝ) (h : b.lease.job.Captures U j J 0) : b.Holds J j := by
  classical
  rintro d a ha ⟨k,hk,hk'⟩
  refine tendsto_order.2 ⟨fun _ h => .of_forall fun i =>
    h.trans_le (div_nonneg (gap_nonneg ..) (b.scale_pos d i).le), ?_⟩
  intro ε he
  obtain ⟨m, hm, hm'⟩ := d.macro'
  filter_upwards [ha,hk',hm', h m hm k hk _ (mul_pos (half_pos he) b.pos)] with i ha hk hi h
  refine (div_le_iff₀ (b.scale_pos d i)).mpr ?_ |>.trans_lt (half_lt_self he)
  rw [← pool_bid]
  refine (h _ hi _ ⟨?_,?_⟩).trans_eq ?_
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨_,ha y hy,rfl⟩
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le)
      (b.c.mass_pos i).le).trans hk
  · dsimp [Lease.job, scale, basis]
    ring

private lemma lot (k t : ℝ) (i : I) (S : Finset _)
    (h : b.lease.job.Offers i t k S) :
    ∃ a : Finset (X i),
      (∀ x ∈ a, x ∈ Z.area i t) ∧
      a.card * b.c.mass i ≤ k * b.c.unit i ∧
      (b.c.cut i '' (a : Set _)) = ↑S := by
  classical
  choose x hx e using fun s : S => h.1 (Set.mem_ofPred.mpr s.2)
  refine ⟨Finset.univ.image x, ?_, ?_, ?_⟩
  · rintro y hy
    obtain ⟨s,-,rfl⟩ := Finset.mem_image.mp hy
    exact hx s
  · refine (mul_le_mul_of_nonneg_right ?_ (b.c.mass_pos i).le).trans h.2
    exact_mod_cast Finset.card_image_le.trans_eq (by simp)
  · ext s
    simp [e]

lemma Holds.captures {b : Auction C U Z} {J : b.Jet} {j : ℝ} (h : b.Holds J j) :
    b.lease.job.Captures U j J 0 := by
  classical
  intro m hm k hk ε he
  let T (i) := Σ d : Set.Ici m, {S // b.lease.job.Offers i (d : ℝ) k S}
  let P (i) (z : T i) :=
    gap (PointJob.bid (j * z.1) z.2.val) (genRed _ (J i)) ≤ (0*j+ε)*b.c.unit i*z.1
  have : ∀ i, Nonempty (T i) := by
    intro i
    refine ⟨⟨⟨m,le_refl m⟩,∅,by simp,?_⟩⟩
    simpa using! (mul_pos hk (b.c.unit_pos i)).le
  suffices e : ∀ᶠ i in U.f, ∀ z, P i z from
    e.mono (fun i h d hd S hS => h ⟨⟨_,hd⟩, S, hS⟩)
  apply U.eventually_forall.mpr
  intro x
  let d : Depth U :=
    ⟨fun i => (x i).1, fun i => hm.trans_le (x i).1.2, m, hm, .of_forall (fun i => (x i).1.2)⟩
  choose a ha hb e using fun i => b.lot k (d.t i) i (x i).2 (x i).2.2
  have l := h d a (.of_forall ha) ⟨k,hk,.of_forall hb⟩
  filter_upwards [l.eventually (gt_mem_nhds (div_pos he b.pos))] with i bound
  have eq : Lease.pool b.c a i = (x i).2 := by
    apply Finset.coe_injective
    simpa [Lease.pool] using e i
  have v := (div_lt_iff₀ (b.scale_pos d i)).mp bound
  rw [← b.pool_bid, eq, scale, basis, ← mul_assoc, ← mul_assoc,
      div_mul_cancel₀ ε b.pos.ne'] at v
  dsimp only [P]
  rw [zero_mul, zero_add]
  exact v.le

lemma wins_iff (J : b.Jet) (j : ℝ) :
    b.Wins J j ↔ b.lease.job.JetCert U j J := by
  constructor
  · intro h
    refine ⟨?_, h.2.captures⟩
    apply (h.1.const_mul b.s).congr
    intro i
    dsimp only [basis, Lease.job]
    rw [mul_comm b.s (b.c.unit i), ← div_div, mul_div_cancel₀ _ b.pos.ne']
  · intro h
    refine ⟨?_, b.holds _ _ h.captures⟩
    have v := h.rank.div_const b.s
    dsimp only [Lease.job, lease] at v
    rw [mul_div_cancel_left₀ _ b.pos.ne'] at v
    apply v.congr
    intro i
    rw [basis, div_div, mul_comm]

end Auction

end OAI.NumberTheory.Langlands.LatticeModifications.Mid
