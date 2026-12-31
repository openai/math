module

public import OAI.NumberTheory.Langlands.Panel.Session.SessionBoard
import OAI.NumberTheory.Langlands.Split.SplitLength
import OAI.NumberTheory.Langlands.RelA.Conveys

/-! Split flags fixed under gates are fixed under their independent versions. -/

namespace OAI.NumberTheory.Langlands.Panel

private theorem simultaneous {G ι : Type} [Group G] [Finite G] [Fintype ι]
    (d : ι → G → ℝ) (h : ∀ j x y, d j (x*y) ≤ d j x + d j y) (e : ι → G) :
    ∃ g, (∑ j, d j (e j)) ≤ 2 * ∑ j, d j g := by
  let := Fintype.ofFinite G
  obtain ⟨g,-,hg⟩ := Finset.exists_max_image Finset.univ (fun g => ∑ j, d j g) Finset.univ_nonempty
  refine ⟨g, ?_⟩
  have bound j : (∑ _ : G, d j (e j)) ≤ ∑ x : G, 2 * d j x := by
    let p : Equiv.Perm G := (Equiv.inv G).trans (Equiv.mulLeft (e j))
    calc
      _ ≤ ∑ x, (d j (p x) + d j x) := Finset.sum_le_sum fun x _ =>
        (show p x * x = e j from inv_mul_cancel_right ..) ▸ h j (p x) x
      _ = _ := by rw [Finset.sum_add_distrib,Equiv.sum_comp p,← Finset.mul_sum,two_mul]
  by_contra! hf
  have h₁ : (∑ _ : G, ∑ j, d j (e j)) ≤ (∑ x, ∑ j, 2 * d j x) := by
    rw [Finset.sum_comm,Finset.sum_comm (f := fun x j => 2 * d j x)]
    exact Finset.sum_le_sum fun j _ => bound j
  refine (not_lt_of_ge h₁) (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x hx => ?_)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (hg x hx) zero_le_two).trans_lt hf

section
variable {Ω ι : Type} {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D]
  (P : Panel Ω C D) {X : C} (L : Layout X ι)

private theorem twist_const_block [Finite ι] (e) (j : ι)
    {u} (hu : u ≤ (P.J.splitMap L.split).block j) :
    P.twist L e u = P.twist L (fun _ => e j) u := by
  have hx (x) (h : x ∈ u) : (P.splitGate L.split e).hom x =
      (P.splitGate L.split (fun _ => e j)).hom x :=
    (P.splitGate_apply _ e j (hu h)).trans (P.splitGate_apply _ (fun _ => e j) j (hu h)).symm
  exact le_antisymm (by rintro _ ⟨x,h,rfl⟩; exact ⟨x,h,(hx x h).symm⟩)
    (by rintro _ ⟨x,h,rfl⟩; exact ⟨x,h,hx x h⟩)

private theorem twist_simultaneous [Finite Ω] [Finite ι] {a} (ha : P.steady L a)
    (G : Subgroup (Equiv.Perm Ω)) {e : ι → Equiv.Perm Ω} (he : ∀ j, e j ∈ G) :
    ∃ g : G, dist (P.twist L e a) a ≤ 2 * dist (P.twist L (fun _ => g.val) a) a := by
  let := Fintype.ofFinite ι
  let S := P.J.splitMap L.split
  let u j := a ⊓ S.block j
  let d (j) (g : G) := dist (P.twist L (fun _ => g.val) (u j)) (u j)
  have hq (q : ι → G) : dist (P.twist L (fun j => (q j).val) a) a = ∑ j, d j (q j) := by
    let f j := (q j).val
    rw [Sb.dist_eq, (P.steady_twist L f ha).sbDist (len D) ha]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Sb.dist_eq]
    have hj : P.twist L f a ⊓ S.block j = P.twist L f (u j) :=
      (P.splitGate_blockwise L.split f).part_push ha {j}
    rw [hj,twist_const_block P L f j inf_le_right]
  have hadd (j) (x y : G) : d j (x*y) ≤ d j x + d j y := by
    let f (_ : ι) := x.val
    let g (_ : ι) := y.val
    change dist (P.twist L (f*g) (u j)) _ ≤ _
    rw [P.twist_mul]
    apply (dist_triangle _ (P.twist L g (u j)) _).trans
    exact add_le_add ((P.splitGate L.split g).hom.asRel.dist_push_right _ _) le_rfl
  let q j : G := ⟨e j, he j⟩
  obtain ⟨g,hg⟩ := simultaneous d hadd q
  exact ⟨g,(hq q).le.trans (hg.trans
    (mul_le_mul_of_nonneg_left (hq (fun _ => g)).ge zero_le_two))⟩

end

namespace Session

open Filter Topology
attribute [local instance] CutSeq.latMetric

variable {τ : Type} {U : UFrame τ} {Ω ι : τ → Type} [∀ i, Finite (Ω i)]
  [∀ i, Finite (ι i)] {S : Session U Ω}
  {L : S.Layouts ι} (hL : S.Clean L)
  (G : ∀ i, Subgroup (Equiv.Perm (Ω i))) {e : ∀ i, ι i → Equiv.Perm (Ω i)}

include hL

private theorem member_bound (he : ∀ᶠ i in U.f, ∀ j, e i j ∈ G i) {a} (ha : S.steady L a) :
    ∃ g : ∀ i, Equiv.Perm (Ω i), (∀ i, g i ∈ G i) ∧
      dist ((S.turn L e).cut (S.packed L a)) (S.packed L a) ≤
        2 * dist ((S.gate g).cut (S.packed L a)) (S.packed L a) := by
  classical
  let g (i) : G i := if h : ∀ j, e i j ∈ G i then
    ((S.P i).twist_simultaneous (L i) (ha i) (G i) h).choose else 1
  refine ⟨fun i => (g i).val,fun i => (g i).property, ?_⟩
  rw [hL.turn_packed, hL.gate_packed]
  apply le_of_tendsto_of_tendsto (hL.packed_dist ..) ((hL.packed_dist ..).const_mul 2)
  filter_upwards [he] with i hi
  dsimp only [twist,g]
  rw [dite_eq_left hi]
  exact ((S.P i).twist_simultaneous (L i) (ha i) (G i) hi).choose_spec

public theorem Clean.split_displacement (he : ∀ᶠ i in U.f, ∀ j, e i j ∈ G i)
    {x} (hx : x ∈ S.splitCuts L) {D : ℝ}
    (h : ∀ g : ∀ i, Equiv.Perm (Ω i), (∀ i, g i ∈ G i) → dist ((S.gate g).cut x) x ≤ D) :
    dist ((S.turn L e).cut x) x ≤ 2*D := by
  suffices dist ((S.turn L e).cut x) x ≤ 4 * dist x x + 2*D by simpa using this
  refine splitCuts_induction (p := fun y => dist ((S.turn L e).cut y) y ≤ 4 * dist y x + 2*D)
    (isClosed_le ((hL.rigid_turn e).continuous_cut.dist continuous_id) (by fun_prop)) ?_ hx
  intro a ha
  obtain ⟨g,hg,hh⟩ := member_bound hL G he ha
  apply hh.trans
  have hd : dist ((S.gate g).cut (S.packed L a)) ((S.gate g).cut x) = dist (S.packed L a) x :=
    (S.rigid_gate g).rdist_eq ..
  have hu := dist_triangle4 ((S.gate g).cut (S.packed L a)) ((S.gate g).cut x) x (S.packed L a)
  rw [hd,dist_comm x] at hu
  linarith [h g hg]

public theorem Clean.split_independent {z} (hz : S.SplitScore L z)
    (h : ∀ e : ∀ i, Equiv.Perm (Ω i), (∀ i, e i ∈ G i) → S.gate e z = z)
    (he : ∀ᶠ i in U.f, ∀ j, e i j ∈ G i) :
    S.turn L e z = z := by
  ext t
  rw [(hL.rigid_turn e).ge]
  apply dist_le_zero.mp
  rw [← mul_zero (2:ℝ)]
  exact hL.split_displacement G he (hz t) fun g hg => by
    rw [← (S.rigid_gate g).ge,h g hg,dist_self]

end Session
end OAI.NumberTheory.Langlands.Panel
