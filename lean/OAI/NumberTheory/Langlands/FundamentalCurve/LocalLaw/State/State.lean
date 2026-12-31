module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Algebra.Order.Group.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# States of lattice groups

For use in simultaneous measurements. On an abelian lattice group with
order unit, an extreme point among positive normalized additive
functionals also respects the lattice operations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.State

open Set

variable {G : Type*} [AddCommGroup G] [Lattice G] {e : G} {v : G → ℝ}

/-- Positive normalized additive functionals. -/
def states (e : G) : Set (G → ℝ) :=
  {v | (∀ x y, v (x+y) = v x + v y) ∧
    (∀ x, 0 ≤ x → 0 ≤ v x) ∧ v e = 1}

def hom (h : v ∈ states e) : G →+ ℝ where
  toFun := v
  map_add' := h.1
  map_zero' := by
    have z := h.1 0 0
    rw [zero_add] at z
    linarith

theorem convex (e : G) : Convex ℝ (states e) := by
  intro v hv w hw a b ha hb hab
  have he (x) : (a • v + b • w) x = a * v x + b * w x := rfl
  refine ⟨fun x y => ?_, fun x hx => ?_, ?_⟩
  · rw [he, he, he, hv.1, hw.1]
    ring
  · exact add_nonneg (mul_nonneg ha (hv.2.1 x hx)) (mul_nonneg hb (hw.2.1 x hx))
  · rw [he,hv.2.2,hw.2.2,mul_one,mul_one,hab]

theorem closed (e : G) : IsClosed (states e) := by
  simp only [states, ofPred_and, ofPred_forall]
  have c (x) : Continuous (fun v : G → ℝ => v x) := continuous_apply x
  exact (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (c _) ((c _).add (c _))).inter
    ((isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (c _)).inter
        (isClosed_eq (c _) continuous_const))

variable [AddLeftMono G]

theorem mono (h : v ∈ states e) : Monotone v := by
  intro x y hxy
  rw [← sub_nonneg]
  change 0 ≤ hom h y - hom h x
  rw [← map_sub]
  exact h.2.1 _ (sub_nonneg.mpr hxy)

def UnitBound (e : G) := ∀ x, ∃ n : ℕ, x ≤ n • e

theorem compact (he : UnitBound e) : IsCompact (states e) := by
  choose n hn using he
  refine (isCompact_univ_pi fun x => isCompact_Icc (a := -(n (-x):ℝ)) (b := n x))
    |>.of_isClosed_subset (closed e) ?_
  intro v hv x _
  have upper (y) : v y ≤ n y := by
    calc
      _ ≤ hom hv (n y • e) := mono hv (hn y)
      _ = _ := by rw [map_nsmul, show hom hv e = 1 from hv.2.2,nsmul_eq_mul,mul_one]
  refine ⟨?_, upper x⟩
  rw [neg_le]
  change -(hom hv x) ≤ _
  rw [← map_neg]
  exact upper _

private theorem inf_add_le (x y z : G) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x+y) ⊓ z ≤ (x ⊓ z) + (y ⊓ z) := by
  rw [inf_add,add_inf]
  exact le_inf (le_inf inf_le_left (inf_le_right.trans (le_add_of_nonneg_left hx)))
    (inf_le_right.trans (le_add_of_nonneg_right (le_inf hy hz)))

/-- On the positive cone, projection onto the part meeting a multiple of a fixed element. -/
private def part (v : G → ℝ) (a x : G) : ℝ :=
  ⨆ n : ℕ, v (x ⊓ (n • a))

private theorem part_lower (h : v ∈ states e) (a x) (n : ℕ) :
    v (x ⊓ (n • a)) ≤ part v a x :=
  le_ciSup (f := fun n : ℕ => v (x ⊓ (n • a)))
    ⟨v x, forall_mem_range.mpr fun _ => mono h inf_le_left⟩ n

private theorem part_upper (h : v ∈ states e) (a x) : part v a x ≤ v x :=
  ciSup_le fun _ => mono h inf_le_left

private theorem part_add (h : v ∈ states e) {a x y} (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    part v a (x+y) = part v a x + part v a y := by
  apply le_antisymm
  · refine ciSup_le fun n => ?_
    apply (mono h (inf_add_le x y _ hx hy (nsmul_nonneg ha n))).trans
    rw [h.1]
    exact add_le_add (part_lower h ..) (part_lower h ..)
  · rw [← le_sub_iff_add_le]
    refine ciSup_le fun m => ?_
    rw [le_sub_iff_add_le, add_comm _ (part v a y), ← le_sub_iff_add_le]
    refine ciSup_le fun n => ?_
    rw [le_sub_iff_add_le, add_comm, ← h.1]
    apply le_trans _ (part_lower h a (x+y) (m+n))
    apply mono h
    rw [add_smul]
    exact le_inf (add_le_add inf_le_left inf_le_left) (add_le_add inf_le_right inf_le_right)

private theorem extend_cone (p : G → ℝ)
    (hp : ∀ x y, 0 ≤ x → 0 ≤ y → p (x+y) = p x + p y) :
    ∃ f : G →+ ℝ, ∀ x, 0 ≤ x → f x = p x := by
  have split (x : G) : ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ x = a-b :=
    ⟨x ⊔ 0, (x ⊔ 0)-x, le_sup_right, sub_nonneg.mpr le_sup_left, by abel⟩
  choose a b ha hb he using split
  let f x := p (a x) - p (b x)
  have eqn {x y z} (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x = y-z) : f x = p y - p z := by
    rw [show f x = p (a x) - p (b x) from rfl, sub_eq_sub_iff_add_eq_add,
      ← hp _ _ (ha x) hz]
    have e := sub_eq_sub_iff_add_eq_add.mp ((he x).symm.trans h)
    rw [e,hp _ _ hy (hb x)]
  have add (x y) : f (x+y) = f x + f y := by
    have e : x+y = (a x+a y)-(b x+b y) := by
      nth_rw 1 [he x,he y]
      abel
    rw [eqn (add_nonneg (ha x) (ha y)) (add_nonneg (hb x) (hb y)) e,
      hp _ _ (ha x) (ha y), hp _ _ (hb x) (hb y)]
    unfold f
    abel
  have p0 := hp 0 0 le_rfl le_rfl
  rw [zero_add] at p0
  have fp (x) (hx : 0 ≤ x) : f x = p x := by
    rw [eqn hx le_rfl (sub_zero x).symm]; linarith
  have f0 : f 0 = 0 := by rw [fp 0 le_rfl]; linarith
  exact ⟨⟨⟨f,f0⟩,add⟩,fp⟩

omit [AddLeftMono G] in
private theorem substate (he : 0 ≤ e)
    (h : v ∈ (states e).extremePoints ℝ)
    (p : G →+ ℝ) (hp : ∀ x, 0 ≤ x → 0 ≤ p x ∧ p x ≤ v x) (x : G) :
    p x = p e * v x := by
  let d y := p y - p e * v y
  have de : d e = 0 := by unfold d; rw [h.1.2.2,mul_one,sub_self]
  have add (y z) : d (y+z) = d y + d z := by
    unfold d; rw [map_add,h.1.1]; ring
  have low (y) (hy : 0 ≤ y) : 0 ≤ p e * v y := mul_nonneg (hp _ he).1 (h.1.2.1 y hy)
  have high (y) (hy : 0 ≤ y) : p e * v y ≤ v y := by
    have b := (hp e he).2
    rw [h.1.2.2] at b
    exact mul_le_of_le_one_left (h.1.2.1 y hy) b
  let a y := v y + d y
  let b y := v y - d y
  have ha : a ∈ states e := by
    unfold a
    refine ⟨fun y z => ?_, fun y hy => ?_, ?_⟩
    · beta_reduce; rw [h.1.1, add]; ring
    · unfold d
      linarith [(hp y hy).1, high y hy]
    · beta_reduce; rw [de,h.1.2.2,add_zero]
  have hb : b ∈ states e := by
    unfold b
    refine ⟨fun y z => ?_, fun y hy => ?_, ?_⟩
    · beta_reduce; rw [h.1.1, add]; ring
    · unfold d
      linarith [(hp y hy).2, low y hy]
    · beta_reduce; rw [de,h.1.2.2,sub_zero]
  have seg : v ∈ openSegment ℝ a b := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    funext y
    change (1/2)*(v y + d y) + (1/2)*(v y - d y) = v y
    ring
  have e0 : v x + (p x - p e * v x) = v x := congrFun (h.2 ha hb seg) x
  linarith

private theorem extreme_disjoint (he : 0 ≤ e) (h : v ∈ (states e).extremePoints ℝ)
    {a b} (hab : b ⊓ a = 0) : v a = 0 ∨ v b = 0 := by
  have ha : 0 ≤ a := hab.symm.trans_le inf_le_right
  have hb : 0 ≤ b := hab.symm.trans_le inf_le_left
  obtain ⟨p,hp⟩ := extend_cone (part v a) (fun _ _ => part_add h.1 ha)
  have v0 : v 0 = 0 := map_zero (hom h.1)
  have bd (x) (hx : 0 ≤ x) : 0 ≤ p x ∧ p x ≤ v x := by
    rw [hp x hx]
    refine ⟨?_, part_upper h.1 a x⟩
    have h0 := part_lower h.1 a x 0
    rwa [zero_smul,inf_eq_right.mpr hx,v0] at h0
  have pa : p a = v a := by
    refine le_antisymm (bd a ha).2 ?_
    rw [hp a ha]
    simpa only [one_smul,inf_idem] using part_lower h.1 a a 1
  have pb : p b = 0 := by
    refine le_antisymm ?_ (bd b hb).1
    rw [hp b hb]
    refine ciSup_le fun n => ?_
    rw [← v0]
    apply mono h.1
    rw [inf_comm]
    induction n with
    | zero => rw [zero_smul]; exact inf_le_left
    | succ n ih =>
      rw [succ_nsmul]
      apply (inf_add_le _ _ _ (nsmul_nonneg ha _) ha hb).trans
      rwa [inf_comm a b,hab,add_zero]
  rw [substate he h p bd] at pa pb
  rcases mul_eq_zero.mp pb with pe|vb
  · left; rw [pe,zero_mul] at pa; exact pa.symm
  exact Or.inr vb

theorem extreme_inf (he : 0 ≤ e) (h : v ∈ (states e).extremePoints ℝ)
    (x y) : v (x ⊓ y) = v x ⊓ v y := by
  apply le_antisymm (le_inf (mono h.1 inf_le_left) (mono h.1 inf_le_right))
  have ha : (x-(x ⊓ y)) ⊓ (y-(x ⊓ y)) = 0 := by rw [← inf_sub,sub_self]
  have cut (z) (hz : v (z-(x ⊓ y)) = 0) : v z ≤ v (x ⊓ y) := by
    rw [← sub_nonpos]
    change hom h.1 z - hom h.1 (x ⊓ y) ≤ 0
    rw [← map_sub]
    exact hz.le
  rcases extreme_disjoint he h ha with hy|hx
  · exact inf_le_right.trans (cut y hy)
  exact inf_le_left.trans (cut x hx)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.State
