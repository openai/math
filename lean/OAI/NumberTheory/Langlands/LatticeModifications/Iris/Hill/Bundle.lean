module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Hill.Nest

/-!
# Ray construction

Each sector has a key triple. The bump and bid use the *same* root key
but different caps: a bump's nonzero support is inside the region on
which that sector bids exactly the base ask. All other bids are then high.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Hill

open Wall Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {h : Hill l}

variable {n : Nest h}

structure Bundle (n : Nest h) where
  pad : Pad n.v
  Ω : Cell S
  δ : ℝ
  H : ℝ
  x : ℝ
  v : ℝ
  y : ℝ
  lower : ℝ
  u : ℝ
  s : ℝ
  f : Fee h.Site
  pitch : Pitch
  ζ : ℝ
  ε : ℝ
  T : ℝ
  k : ℝ

namespace Bundle

variable (b : Bundle n)

def ray : Country.Ray h.Site where
  I := b.pad.I
  h := b.f + b.pad.all n.g (3*b.pitch.D) b.pitch.a
  q := b.pad.all n.g (2*b.pitch.D) b.pitch.L
  bump := b.pad.changeOne n.g (3*b.pitch.D) (4*b.pitch.D) b.pitch.a
  bid i := plus (b.pad.adjust n.g (2*b.pitch.D) b.pitch.D b.pitch.L i)
    (b.pitch.L*b.pitch.D)
  inner i := n.cup (b.pad.inner i) b.pitch.t
  outer i := n.cup (b.pad.outer i) b.pitch.D
  b := b.pitch.b
  D := b.pitch.D
  L := b.pitch.L
  t := b.pitch.t

def gap (i : b.ray.I) := b.pad.changeOne n.g b.pitch.D (2*b.pitch.D) b.pitch.L i

lemma bid_eq (i : b.ray.I) (x : h.Site) :
    b.ray.bid i x = b.ray.q x - b.gap i x + b.pitch.L*b.pitch.D := by
  change b.pad.adjust n.g _ _ _ _ x + _ = _
  erw [Pad.adjust,Pad.changeOne_symm]
  rfl

structure Live : Prop where
  good : n.Good
  x : 0 < b.x
  v : 0 < b.v/2
  v_width : b.u ≤ n.κ*(b.v/2)
  y : 0 < b.y
  y_width : b.u ≤ n.κ*b.y
  lower : 0 < b.lower
  mid : b.pitch.L ∈ Set.Ioo b.lower b.u
  ζ : 0 < b.ζ
  bound : b.s +
    n.land.factor * (n.land.area b.Ω + b.ε) * b.pitch.L^n.land.dim <
    n.land.factor * (n.land.area b.Ω - b.ε) * b.ζ^n.land.dim
  pos : 0 < b.H
  fragrance : n.Fragrant b.pad b.Ω b.δ b.ε
  voucher : n.g.Voucher n.v n.r n.B (b.H/2) b.x b.f b.T b.k
  tune : b.pitch.Tuned (l.roster Unit) n.r n.r₀ b.lower b.u b.ζ b.pitch.L b.T b.k
    b.H (Fintype.card b.pad.I)

namespace Live

variable {b}
variable (hB : b.Live)
include hB

lemma D : 0 < b.pitch.D := hB.tune.D.2.1
lemma u : 0 < b.u := hB.tune.L_pos.trans hB.mid.2
lemma L : b.pitch.L ∈ Set.Icc 0 (n.κ*(b.v/2)) :=
  ⟨hB.tune.L_pos.le,hB.mid.2.le.trans hB.v_width⟩

lemma b_pos : 0 < b.pitch.b := mul_pos hB.D hB.tune.a.1

lemma h_range (x : h.Site) : b.ray.h x ∈ Set.Icc 0 b.H := by
  have f := hB.voucher.small x
  have g := hB.good.all_range b.pad hB.tune.a.1.le hB.tune.D3 x
  refine ⟨add_nonneg f.1 g.1, ?_⟩
  exact (add_le_add f.2 (g.2.trans hB.tune.small)).trans_eq (add_halves _)

lemma q_range (x : h.Site) : b.ray.q x ∈ Set.Icc 0 b.H :=
  Set.Icc_subset_Icc_right hB.tune.D_small (hB.good.all_range b.pad hB.L.1 hB.tune.D2 x)

lemma picked (i : b.ray.I) : n.land.paid b.x (b.ray.h + b.ray.bump i) :=
  Pad.voucher_offers hB.voucher hB.fragrance.valid i hB.tune.D3 hB.tune.D4
    ⟨hB.tune.a.1.le,hB.tune.a.2⟩

lemma q_paid : n.land.paid (b.v/2) b.ray.q :=
  Pad.all_offers hB.good.award hB.fragrance.valid hB.v hB.tune.D2 hB.L

lemma bid (i : b.ray.I) : n.land.Shifted (b.v/2) (b.ray.bid i) := by
  have le : b.pitch.D ≤ 2*b.pitch.D := by linarith only [hB.D]
  have range := hB.good.adjust_range b.pad hB.L.1 hB.tune.D2 hB.tune.D le i
  refine ⟨_,_, Pad.adjust_offers hB.good.award hB.fragrance.valid i hB.v hB.tune.D2 hB.tune.D
    hB.L, ⟨fun x => (range x).1, _, fun x => (range x).2⟩,
    mul_nonneg hB.L.1 hB.D.le, rfl⟩

lemma profit : ∃ c d, n.land.earns b.x b.ray.h c ∧ n.land.earns b.x b.ray.all d ∧
    b.ray.b * (1-b.δ-b.H) * n.land.gross b.x ≤ d-c := by
  obtain ⟨c,d,f,g,le⟩ := hB.voucher.profit hB.fragrance.valid hB.tune.D_profit hB.tune.a
  refine ⟨c,d,f,?_, le_trans ?_ le⟩
  · have e := b.pad.sum_changeOne n.g (3*b.pitch.D) (4*b.pitch.D) b.pitch.a
    change ∑ i, b.ray.bump i = _ at e
    rw [Country.Ray.all,e]
    change n.g.earns _ (b.f + _ + _) _
    rw [add_assoc,add_sub_cancel]
    exact g
  · refine mul_le_mul_of_nonneg_right ?_ (hB.good.gross hB.x)
    refine mul_le_mul_of_nonneg_left ?_ hB.b_pos.le
    linarith only [hB.fragrance.loss,hB.pos]

lemma gap (i : b.ray.I) (x : h.Site) :
    b.gap i x ∈ Set.Icc 0 (b.pitch.L*b.pitch.D) ∧
      (0 < b.gap i x → n.touch (b.pad.root i) b.pitch.D x) ∧
      (n.touch (b.pad.root i) (2*b.pitch.D) x → b.gap i x = b.pitch.L*b.pitch.D) := by
  rw [show b.pitch.L*b.pitch.D = (2*b.pitch.D-b.pitch.D)*b.pitch.L by ring]
  exact hB.good.change_spec b.pad hB.tune.D hB.tune.D2 (by linarith only [hB.D])
    hB.tune.L_pos i x

lemma high (i : b.ray.I) (x : h.Site) : b.ray.q x ≤ b.ray.bid i x := by
  rw [b.bid_eq]
  linarith only [(hB.gap i x).1.2]

lemma bump (i : b.ray.I) (x : h.Site) :
    b.ray.bump i x ∈ Set.Icc 0 b.ray.b ∧
      (0 < b.ray.bump i x → n.touch (b.pad.root i) (3*b.pitch.D) x) := by
  obtain ⟨r,f,_⟩ := hB.good.change_spec b.pad hB.tune.D3 hB.tune.D4
    (by linarith only [hB.D]) hB.tune.a.1 i x
  rw [show 4*b.pitch.D-3*b.pitch.D = b.pitch.D by ring] at r
  exact ⟨r,f⟩

lemma tight (i : b.ray.I) (x : h.Site) (hx : 0 < b.ray.bump i x) :
    b.ray.bid i x = b.ray.q x := by
  have h := (hB.bump i x).2 hx
  have h' : 2*b.pitch.D ≤ 3*b.pitch.D := by linarith only [hB.D]
  rw [b.bid_eq,(hB.gap i x).2.2 (hB.good.down _ h' h),sub_add_cancel]

lemma slack (i j : b.ray.I) (ne : i ≠ j) (x : h.Site)
    (hx : 0 < b.ray.bump i x) :
    b.ray.q x + b.ray.w b.u ≤ b.ray.bid j x := by
  have h := (hB.bump i x).2 hx
  have z : b.gap j x ≤ 0 := by
    by_contra! p
    exact ne (hB.fragrance.apart hB.D x i j (hB.good.down _ (by linarith only [hB.D]) h)
      ((hB.gap j x).2.1 p))
  rw [b.bid_eq]
  exact add_le_add (by linarith only [z])
    (hB.tune.w_high.trans <| mul_le_mul_of_nonneg_right (sub_le_self _ hB.lower.le) hB.D.le)

lemma inner (i : b.ray.I) : n.land.Filled (b.ray.inner i) b.y b.ray.t b.u :=
  hB.good.filled _ hB.tune.t (hB.tune.t_le.trans hB.tune.D_cap) hB.y hB.y_width

lemma outer (i : b.ray.I) : n.land.Filled (b.ray.outer i) b.y b.ray.D b.ray.L :=
  hB.good.filled _ hB.tune.D hB.tune.D_cap hB.y (hB.mid.2.le.trans hB.y_width)

lemma mass (i : b.ray.I) :
    b.s + (b.ray.outer i).ρ * b.ray.L^n.land.dim <
      (b.ray.inner i).ρ * (b.u - 2*b.ray.b / b.ray.t)^n.land.dim := by
  refine lt_of_le_of_lt (add_le_add le_rfl ?_) <| hB.bound.trans_le ?_
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hB.fragrance.far i) hB.good.factor.le)
      (pow_nonneg hB.tune.L_pos.le _)
  · exact mul_le_mul
      (mul_le_mul_of_nonneg_left (hB.fragrance.near i) hB.good.factor.le)
      (pow_le_pow_left₀ hB.ζ.le hB.tune.margin _)
      (pow_nonneg hB.ζ.le _) (hB.inner i).nonneg

lemma outward (i : b.ray.I) :
    n.land.flag b.ray.q b.Ω b.ray.L b.ray.D ≤
      Tariff.toll (b.ray.bid i) (b.ray.L • (b.ray.outer i).shape) := by
  intro ⟨x,y⟩
  change b.ray.q x + n.land.mark b.Ω b.pitch.L b.pitch.D (x,y) ≤
    b.ray.bid i x + b.pitch.L * (b.ray.outer i).shape y
  have hw := mul_nonneg hB.L.1 ((hB.outer i).range y).1
  unfold Country.mark badge
  split
  next hit =>
    rcases le_or_gt (b.gap i x) 0 with z|p
    · apply le_add_of_le_of_nonneg _ hw
      rw [b.bid_eq]
      exact add_le_add (by linarith only [z]) le_rfl
    · have g := hB.fragrance.outer i hB.D ((hB.gap i x).2.1 p) hit
      rw [(hB.outer i).peak _ g]
      exact add_le_add (hB.high i x) le_rfl
  · exact add_le_add (hB.high i x) hw

lemma inward (i : b.ray.I) (f : Fee h.Site) :
    n.land.sufficient (plus (n.land.flag f b.Ω b.u b.ray.t) (b.ray.w b.u))
      (b.ray.test f i (b.ray.w b.u)) := by
  have w : 0 ≤ b.ray.w b.u := mul_nonneg hB.u.le hB.tune.t.2.1.le
  let c := b.ray.w b.u
  let P := fun x => 0 < b.ray.bump i x
  let Q := (b.ray.inner i).region
  let T := n.land.hit b.Ω b.ray.t
  have bnd (R : h.Site → Prop) (z) : badge c R z ≤ c := by
    unfold badge
    split
    · exact le_rfl
    · exact w
  apply hB.fragrance.inner i hB.tune.t.2.1
  · intro x y bad
    change f x + badge c T (x,y) + c < f x + badge c P x + badge c Q y at bad
    have z : 0 ≤ badge c T (x,y) := by
      unfold badge
      split
      · exact w
      · exact le_rfl
    constructor
    · have pos : 0 < badge c P x := by linarith only [bad,z,bnd Q y]
      unfold badge at pos
      split at pos
      next h =>
        have e : b.pitch.t ≤ 3*b.pitch.D := hB.tune.t_le.trans (by linarith only [hB.D])
        exact hB.good.down _ e ((hB.bump i x).2 h)
      · exact (lt_irrefl _ pos).elim
    · have pos : 0 < badge c Q y := by linarith only [bad,z,bnd P x]
      unfold badge at pos
      split at pos
      next h => exact h
      · exact (lt_irrefl _ pos).elim
  · intro x y y' hit
    have top : badge c T (x,y') = c := ite_eq_left hit
    change f x + badge c P x + badge c Q y ≤ f x + badge c T (x,y') + c
    rw [top]
    exact add_le_add (add_le_add le_rfl (bnd ..)) (bnd ..)

lemma shines :
    n.land.Shines b.ray b.Ω b.δ b.x b.v b.y b.lower b.u b.s b.H where
  b_pos := hB.b_pos
  D_pos := hB.D
  L_in := hB.mid
  t_pos := hB.tune.t.2.1
  w_low := hB.tune.w_low
  w_high := hB.tune.w_high
  w_small := hB.tune.w_small
  h_paid := by
    obtain ⟨c,d,h,-⟩ := hB.profit
    exact ⟨c,h⟩
  q_paid := hB.q_paid
  h_range := hB.h_range
  q_range := hB.q_range
  bump i x := (hB.bump i x).1
  picked := hB.picked
  profit := hB.profit
  bid := hB.bid
  high := hB.high
  tight := hB.tight
  slack := hB.slack
  inner := hB.inner
  outer := hB.outer
  mass := hB.mass
  outward := hB.outward
  inward i f _ := hB.inward i f

end Live
end Bundle

namespace Nest.Good

variable (hn : n.Good)
include hn

lemma rays {Ω : Cell S} {δ x v y d u s H K : ℝ}
    (pad : ∀ ε > 0, ∃ p, n.Fragrant p Ω δ ε) (hr : 0 < n.r₀) (hK : 2 ≤ n.κ*K)
    (hl : 0 < d) (hlu : d < u) (hx : 0 < x) (hv : K*u ≤ v) (hy : K*u ≤ y)
    (hs : 0 < s) (hs' : s < n.land.mass Ω u - n.land.mass Ω d) (hH : 0 < H) :
    ∃ R, n.land.Shines R Ω δ x v y d u s H := by
  have hu := hl.trans hlu
  obtain ⟨L,hL,ζ,hz,ε,he,-,bound⟩ := openings hl hlu hn.factor hs' hs
  obtain ⟨p,hp⟩ := pad ε he
  obtain ⟨f,T,k,hf⟩ := hn.award.selector hx (half_pos hH)
  obtain ⟨c,hc⟩ := Pitch.tune (l.roster Unit) hn.award.depth hr hl hL.1 hz
    hf.cap hf.slope hH (Fintype.card p.I)
  have eq := hc.L_eq
  subst L
  let b : Bundle n := ⟨p,Ω,δ,H,x,v,y,d,u,s,f,c,ζ,ε,T,k⟩
  have width {w} (hw : K*u ≤ w) : 2*u ≤ n.κ*w := calc
    _ ≤ (n.κ*K)*u := mul_le_mul_of_nonneg_right hK hu.le
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw hn.award.slope.le
  have e : u ≤ n.κ*(v/2) := by linarith only [width hv]
  have e' : u ≤ n.κ*y := by linarith only [width hy,hu]
  have hb : b.Live :=
    ⟨hn,hx,(mul_pos_iff_of_pos_left hn.award.slope).mp (hu.trans_le e), e,
      (mul_pos_iff_of_pos_left hn.award.slope).mp (hu.trans_le e'),e',hl,hL,hz.1,
      bound,hH,hp,hf,hc⟩
  exact ⟨_, hb.shines⟩

end Nest.Good
end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Hill
