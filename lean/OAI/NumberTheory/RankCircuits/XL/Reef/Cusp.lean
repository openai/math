module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Ash

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal Matrix WeierstrassCurve

variable {p q : Nat.Primes} {E : WeierstrassCurve ℚ} {W : WeierstrassCurve ℤ_[q]} {V : GRep p}

variable {P Q : Pt (gulf W)}

/-- The coefficient bounds that allow scaling. -/
structure Heavy (E : WeierstrassCurve (QL q)) : Prop where
  a₁ : Low 1 E.a₁
  a₂ : Low 2 E.a₂
  a₃ : Low 3 E.a₃
  a₄ : Low 4 E.a₄
  a₆ : Low 6 E.a₆

lemma Heavy.slide {D : WeierstrassCurve (QL q)} (h : Heavy D) {x y : QL q}
    (hx : Low 2 x) (hy : Low 3 y) : Heavy (move D x y) where
  a₁ := by rw [move_a₁]; exact h.a₁
  a₂ := by rw [move_a₂]; exact h.a₂.add ((low_num 3).mul hx)
  a₃ := by rw [move_a₃]; exact (h.a₃.add (hx.mul h.a₁)).add ((low_num 2).mul hy)
  a₄ := by
    rw [move_a₄]
    exact ((h.a₄.add (((low_num 2).mul hx).mul h.a₂)).sub (hy.mul h.a₁)).add
      ((low_num 3).mul (hx.pow 2))
  a₆ := by
    rw [move_a₆]
    have hh := (h.a₆.add (hx.mul h.a₄)).add ((hx.pow 2).mul h.a₂)
    exact (((hh.add (hx.pow 3)).sub (hy.mul h.a₃)).sub (hy.pow 2)).sub ((hx.mul hy).mul h.a₁)

lemma Tight.not_heavy (h : Tight W) : ¬Heavy (gulf W) := by
  rw [← pond_gulf]
  intro hd
  let u := Units.mk0 (q.val : ℚ_[q]) (Nat.cast_ne_zero.mpr q.prop.ne_zero)
  have lift {x : ℚ_[q]} {n : ℕ} (hx : Low n (algebraMap _ (QL q) x)) :
      ∃ z : ℤ_[q], algebraMap ℤ_[q] ℚ_[q] z = (q.val : ℚ_[q])⁻¹ ^ n * x := by
    have he : ‖(q.val : ℚ_[q])⁻¹ ^ n * x‖ ≤ 1 := by
      rw [← norm_ratQL q,map_mul,map_pow,map_inv₀,map_natCast]
      exact low_shift.mp hx
    exact ⟨⟨_,he⟩,rfl⟩
  apply h (shrink u) rfl
  rw [shrink_eq]
  exact isIntegral_of_exists_lift _
    (by simpa only [pow_one] using! lift hd.a₁)
    (lift hd.a₂) (lift hd.a₃) (lift hd.a₄) (lift hd.a₆)

lemma Tight.no_move (h : Tight W) (x y : ℕ) : ¬Heavy (move (gulf W) x y) := by
  have h' : Tight (move W x y) := h.act _ rfl
  have hn := h'.not_heavy
  rwa [gulf,map_move,map_natCast,map_natCast] at hn

namespace Buoy

variable (b : Buoy W V) (s : Flat (shoal W)) [(gulf W).IsElliptic]
include b s

omit b [(gulf W).IsElliptic] in
private lemma low_a₁ : Low 1 (gulf W).a₁ := by
  apply Still.low (still_coord W.a₁)
  have h : Flat (isle W) := s.map _
  exact h.a₁ ▸ (sea W).a₁

private lemma ash (hp : P ∈ cove p W) (np : P ≠ 0) : Ash P := by
  rintro ⟨P',hp'⟩
  obtain ⟨k,hk⟩ := hp.1
  have h : Flat (isle W) := s.map _
  have e := h.no_torsion (b.ink k) ((sea W).spec_torsion hp' hk)
  exact np ((sea W).disk_torsion (b.ink k) hk (hp'.zero_iff.mp e))

private lemma slope_low (hp : P ∈ cove p W) (hq : Q ∈ cove p W)
    {m} (c : Pt.Chord P Q m) : Low 1 m := by
  obtain ⟨a,ha,hm⟩ := s.toHinge.ash_chord (b.ash s hp c.left) (b.ash s hq c.right)
    (b.ash s ((cove p W).add_mem hp hq) c.ne) c
  have h : Flat (isle W) := s.map _
  rw [Root,h.a₁,h.a₂] at ha
  have : a = 0 := by simpa using ha
  exact (hp.2.chord hq.2 c).low (this ▸ hm)

private lemma x_sum (hp : P ∈ cove p W) (hq : Q ∈ cove p W)
    (np : P ≠ 0) (nq : Q ≠ 0) (na : P+Q ≠ 0) :
    Low 2 (P.x + Q.x + (P+Q).x + (gulf W).a₂) := by
  obtain ⟨m,c⟩ := Pt.exists_chord np nq na
  have hm := b.slope_low s hp hq c
  convert (hm.pow 2).add ((low_a₁ s).mul hm) using 1
  rw [c.x_add]; ring

private lemma x_close (hp : P ∈ cove p W) (hq : Q ∈ cove p W)
    (np : P ≠ 0) (nq : Q ≠ 0) : Low 2 (P.x-Q.x) := by
  obtain ⟨S,hS,e⟩ := b.cove_half ((cove p W).add_mem hp hq)
  let R := P-S
  have hR := (cove p W).sub_mem hp hS
  have e₁ : S + R = P := by unfold R; abel
  have e₂ : S + -R = Q := by
    unfold R; rw [neg_sub, ← add_sub_assoc,e]; abel
  by_cases hs : S = 0
  · rw [← e₁,← e₂,hs,zero_add,zero_add,Pt.x_neg,sub_self]
    exact low_zero
  by_cases hr : R = 0
  · rw [← e₁,← e₂,hr,neg_zero,sub_self]
    exact low_zero
  have l := b.x_sum s hS (show R ∈ _ from hR) hs hr (by rwa [e₁])
  have j := b.x_sum s hS ((cove p W).neg_mem (show R ∈ _ from hR)) hs
    (neg_ne_zero.mpr hr) (by rwa [e₂])
  rw [e₁] at l
  rw [e₂,Pt.x_neg] at j
  simpa using l.sub j

private lemma y_pair (hp : P ∈ cove p W) (hq : Q ∈ cove p W)
    (np : P ≠ 0) (nq : Q ≠ 0) (na : P+Q ≠ 0) : Low 3 (P.y-Q.y) := by
  obtain ⟨m,c⟩ := Pt.exists_chord np nq na
  rw [← c.through]
  exact (b.slope_low s hp hq c).mul (b.x_close s hp hq np nq)

variable (hi : (cove p W : Set (Pt (gulf W))).Infinite)
include hi

private lemma y_close (hp : P ∈ cove p W) (hq : Q ∈ cove p W)
    (np : P ≠ 0) (nq : Q ≠ 0) : Low 3 (P.y-Q.y) := by
  obtain ⟨R,hR,hr⟩ := (hi.sdiff (((Set.finite_singleton (-Q)).insert (-P)).insert 0)).nonempty
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hr
  have rP := b.y_pair s hR hp hr.1 np (add_eq_zero_iff_eq_neg.not.mpr hr.2.1)
  have rQ := b.y_pair s hR hq hr.1 nq (add_eq_zero_iff_eq_neg.not.mpr hr.2.2)
  convert rQ.sub rP using 1; ring

private lemma heavy (hp : P ∈ cove p W) (np : P ≠ 0) :
    Heavy (move (gulf W) P.x P.y) := by
  have nt := b.twice_ne hp.1 np
  obtain ⟨m,c⟩ := Pt.exists_chord np np nt
  have hd : Low 3 P.dy := by
    rw [Pt.dy_eq_sub np]
    exact b.y_close s hi hp ((cove p W).neg_mem hp) np (neg_ne_zero.mpr np)
  constructor
  · rw [move_a₁]; exact low_a₁ s
  · rw [move_a₂]
    have e := b.x_close s hp ((cove p W).add_mem hp hp) np nt
    convert (b.x_sum s hp hp np np nt).add e using 1; ring
  · rw [move_a₃]
    convert hd using 1
    rw [Pt.dy]; ring
  · rw [move_a₄]
    convert (b.slope_low s hp hp c).mul hd using 1
    rw [c.tangent_eq,Pt.dx]; ring
  · rw [move_a₆]
    convert low_zero using 1
    linear_combination -Pt.eqn np

omit hi in
lemma additive (ht : Tight W) : ¬ V.HasInv q := by
  intro h
  have hi := b.infinite_cove h
  obtain ⟨P,hp,np⟩ := (hi.sdiff (Set.finite_singleton 0)).nonempty
  change P ≠ 0 at np
  have he := s.toHinge.ash (b.ash s hp np)
  have fh := ride_cove hp (frob q)
  have fn := (ride_zero_iff (frob q)).not.mpr np
  have hx := b.x_close s fh hp fn np
  have hy := b.y_close s hi fh hp fn np
  rw [ride_x] at hx
  rw [ride_y] at hy
  obtain ⟨x,hx⟩ := hp.2.x.approximate (low_bdd.mpr he.x.bdd) hx
  obtain ⟨y,hy⟩ := hp.2.y.approximate (low_bdd.mpr he.y.bdd) hy
  have heavy' := (b.heavy s hi hp np).slide hx.neg hy.neg
  rw [move_move,neg_sub,neg_sub,add_sub_cancel,add_sub_cancel] at heavy'
  exact ht.no_move x y heavy'

end Buoy
end OAI.NumberTheory.RankCircuits.XL.Reef
