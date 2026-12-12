module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.SignedProducts
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Axis

/-!
# The mask and its upper bound

Mask tile from *Arithmetic estimates* B8; entries in {0,1}. We impose its equations
directly in adapted coordinates, using hearing and the axis
supply theorem. Gives a common source with the adapted pane tile.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation GHZ PhaseCost Tensor Tensor.Flat
open scoped Classical

variable {n : ℕ}

/-- Mask pay. -/
def rent (X : Type) [Fintype X] (R : ℝ) (p : Pos n) :=
  ∑ i, toll X (-R) R (p.1 i) (p.2 i)

lemma rent_eq (X : Type) [Fintype X] (R : ℝ) (p : Pos n) :
    rent X R p =
      -(2*R*n + ((∑ i, p.1 i) - ∑ i, p.2 i)/2) * PhaseCost.size X := by
  unfold rent toll
  rw [← Finset.sum_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.sum_sub_distrib, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

variable {X Y : Type} [Fintype X] {g : AddCommGroup X} {k : AddCommGroup Y}

lemma Plan.rent (q : Plan g k n) (R : ℝ) (p : Pos n) :
    rent X R (q.pos p) = rent X R p := by
  simp only [rent_eq, Plan.pos, Equiv.sum_comp]

namespace Mask

/-- On each side: (mask, mask + reading). -/
abbrev SidePort (X : Type) (n : ℕ) := (Fin n → X) × (Fin n → X)
abbrev Port (X : Type) (n : ℕ) := SidePort X n × SidePort X n

variable (X) in
def side {S : Type} (a : S) (b : Fin n → S) : Layout S (SidePort X n) :=
  (Layout.atom a _).prod (Layout.pi fun i => Layout.atom (b i) _)

variable (X) in
def layout {S : Type} (l r : S) (b t : Fin n → S) : Layout S (Port X n) :=
  (side X l b).prod (side X r t)

@[implicit_reducible]
def portLayout (X : Type) [Fintype X] [Nonempty X] (R : ℝ) (p : Pos n) : PortLayout where
  port := Port X n
  net := layout X (-R) R p.1 p.2

end Mask

namespace Chart

variable (c : Chart g k n)

def mat : Matrix Y (Mask.Port X n) ℂ :=
  Matrix.of fun y z => if z.1.2 = z.1.1 + c.B y ∧ z.2.2 = z.2.1 + c.T y then 1 else 0

lemma mat_surj [Fintype Y] : Surj c.mat := by
  refine Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨Matrix.of fun z y => if z = ((0,c.B y),(0,c.T y)) then 1 else 0, ?_⟩
  ext
  simp [mat, Matrix.mul_apply, Matrix.one_apply, eq_comm]

@[implicit_reducible] def mask [Fintype Y] (R : ℝ) (p : Pos n) : Tile Y where
  gen := {
    portLayout := Mask.portLayout X R p
    mat := c.mat
    surj := c.mat_surj
  }
  pay := rent X R p

omit [Fintype X] in
lemma field_mat (K : Subfield ℂ) : InMat K c.mat := by
  intro y z
  simp only [mat, Matrix.of_apply]
  split
  · exact K.one_mem
  · exact K.zero_mem

end Chart

lemma Heard.sum {T : PortLayout} {X : Type} [AddCommMonoid X] {u : Set ℝ}
    {I : Type} (s : Finset I) (f : I → T.port → X) (hf : ∀ i, Heard T u (f i)) :
    Heard T u (fun z => ∑ i ∈ s, f i z) := by
  induction s using Finset.induction_on with
  | empty => simp; exact .zero
  | insert i _ hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

section Hear

variable {T : PortLayout} {u : Set ℝ}
variable (g k)

omit [Fintype X] in
private lemma heard_lift (A E : Y ≃+ (Fin n → X)) (i : Fin n)
    (b : Fin n → ℝ) (m q : T.port → (Fin n → X))
    (l : ℝ) (hl : l ∈ u) (hm : T.net.At l m)
    (hq : ∀ j, T.net.At (b j) fun z => q z j)
    (h : ∀ y, (∀ j, b j ∈ u → A y j = 0) → E y i = 0) :
    Heard T u (fun z => E (A.symm (q z - m z)) i) := by
  have e (z) : E (A.symm (q z - m z)) i =
      (∑ j, E (A.symm (Pi.single j (q z j))) i) + E (A.symm (-m z)) i := by
    rw [sub_eq_add_neg, map_add, map_add, Pi.add_apply,
      ← Finset.sum_apply, ← map_sum, ← map_sum]
    have hz : (∑ j, Pi.single j (q z j) : Fin n → X) = q z := by
      ext; simp [Finset.sum_apply, Pi.single_apply]
    rw [hz]
  simp_rw [e]
  refine Heard.add (Heard.sum Finset.univ _ fun j => ?_)
    (.spot hl (fun x y k => by rw [hm x y k]))
  by_cases hj : b j ∈ u
  · exact .spot hj fun x y k => by rw [show q x j = _ from hq j x y k]
  · have e (z) : E (A.symm (Pi.single j (q z j))) i = 0 := h _ fun k hk => by
      rw [A.apply_symm_apply, Pi.single_eq_of_ne]
      rintro rfl; contradiction
    simp_rw [e]
    exact .zero

end Hear

namespace Eval

variable {v : Profile} (hv : v.Tight)
include hv

lemma aligned (g : AddCommGroup X) (T : PortLayout) (d : Finset ℝ) (R : ℝ)
    (hd : 0 ∈ d) (hl : -R ∈ d) (hr : R ∈ d)
    (p : Pos n) (hp : ‖p‖ ≤ R)
    (hb : ∀ i, p.1 i ∈ d) (ht : ∀ i, p.2 i ∈ d)
    (f h : T.port → (Fin n → X))
    (hf : ∀ i, Heard T (d ∩ Set.Icc (-R) (p.1 i)) (fun z => f z i))
    (hh : ∀ i, Heard T (d ∩ Set.Icc (p.2 i) R) (fun z => h z i)) :
    Eval v d (panes g p) T (fun x z => if x = f z ∧ x = h z then 1 else 0) (rent X R p) := by
  induction n with
  | zero =>
    rw [panes]
    have he (a b : Fin 0 → X) : a = b ↔ True := iff_true_intro (Subsingleton.elim ..)
    simpa [pane_of_le _ le_rfl, he, rent, toll] using
      (pane (T := T) (g := (inferInstance : AddCommGroup (Fin 0 → X))) hv hd hd hd hd
        .zero .zero le_rfl le_rfl le_rfl le_rfl)
  | succ n ih =>
    obtain ⟨b₁,b₂⟩ := abs_le.mp ((p.b_abs 0).trans hp)
    obtain ⟨t₁,t₂⟩ := abs_le.mp ((p.t_abs 0).trans hp)
    have head := pane hv hl hr (hb 0) (ht 0) (hf 0) (hh 0) b₁ t₁ b₂ t₂
    cases n with
    | zero =>
      rw [panes, rent, Fin.sum_univ_succ, Fintype.sum_empty, add_zero]
      convert head.rows hv (only_axis X) using 1
      ext x z
      change _ = if (only_axis X) x = (only_axis X) (f z) ∧
        (only_axis X) x = (only_axis X) (h z) then 1 else 0
      simp
    | succ n =>
      have tail := ih p.tail (p.norm_tail.trans hp)
        (fun i => hb i.succ) (fun i => ht i.succ)
        (fun z i => f z i.succ) (fun z i => h z i.succ)
        (fun i => hf i.succ) (fun i => hh i.succ)
      rw [panes, rent, Fin.sum_univ_succ]
      change Eval _ _ _ _ _ (toll X (-R) R (p.1 0) (p.2 0) + rent X R p.tail)
      convert (head.prod hv tail).rows hv (split_axis X) using 1
      ext x z
      let e := split_axis (n := n+1) X
      change _ =
        (if (e x).1 = (e (f z)).1 ∧ (e x).1 = (e (h z)).1 then 1 else 0) *
        (if (e x).2 = (e (f z)).2 ∧ (e x).2 = (e (h z)).2 then 1 else 0)
      rw [ite_mul, one_mul, zero_mul, ← ite_and]
      apply if_congr _ rfl rfl
      rw [and_and_and_comm, ← Prod.ext_iff,
        ← Prod.ext_iff, e.injective.eq_iff, e.injective.eq_iff]

end Eval

namespace Pos

variable (p : Pos n) (R : ℝ)

/-- Sites needed in the coupling. -/
def palette : Finset ℝ :=
  insert 0 (insert (-R) (insert R (Finset.univ.image p.1 ∪ Finset.univ.image p.2)))

@[simp] lemma b_mem (i) : p.1 i ∈ p.palette R := by
  simp only [palette, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  right; right; right; left; exact ⟨i,Finset.mem_univ _,rfl⟩

@[simp] lemma t_mem (i) : p.2 i ∈ p.palette R := by
  simp only [palette, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  right; right; right; right; exact ⟨i,Finset.mem_univ _,rfl⟩

@[simp] lemma left_mem : -R ∈ p.palette R := by simp [palette]
@[simp] lemma right_mem : R ∈ p.palette R := by simp [palette]
@[simp] lemma zero_mem : 0 ∈ p.palette R := by simp [palette]

lemma card_palette : (p.palette R).card ≤ 2*n+3 := by
  rw [palette, two_mul]
  iterate 3
    refine (Finset.card_insert_le ..).trans (Nat.add_le_add_right ?_ 1)
  exact (Finset.card_union_le ..).trans (Nat.add_le_add
    (Finset.card_image_le.trans_eq (by simp)) (Finset.card_image_le.trans_eq (by simp)))

lemma palette_abs (h : ‖p‖ ≤ R) {x : ℝ} (hx : x ∈ p.palette R) : |x| ≤ R := by
  have hR := (norm_nonneg p).trans h
  simp only [palette, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
  rcases hx with rfl|rfl|rfl|⟨i,_,rfl⟩|⟨i,_,rfl⟩
  · simpa using hR
  · exact (by rw [abs_neg, abs_of_nonneg hR])
  · exact (abs_of_nonneg hR).le
  · exact (p.b_abs i).trans h
  · exact (p.t_abs i).trans h

end Pos

namespace Chart
variable [Fintype Y]

lemma couples_mask {c : Chart g k n} {p : Pos n} {q} (h : c.Fits p q)
    {v : Profile} (hv : v.Tight) {R} (hp : ‖p‖ ≤ R) :
    Couples v (p.palette R) (q.tile p) (c.mask R p) := by
  let T := Mask.portLayout X R p
  let f : T.port → (Fin n → X) := fun z => q.E (c.B.symm (z.1.2 - z.1.1))
  let u : T.port → (Fin n → X) := fun z => q.E (c.T.symm (z.2.2 - z.2.1))
  have hg := Eval.aligned hv g T (p.palette R) R (p.zero_mem R) (p.left_mem R)
    (p.right_mem R) (q.pos p) ((q.norm_pos_le p).trans hp)
    (fun i => p.b_mem R (q.b i)) (fun i => p.t_mem R (q.t i)) f u
    (fun i => heard_lift g k (T := T)
      (u := p.palette R ∩ Set.Icc (-R) ((q.pos p).1 i))
      c.B q.E i p.1 (fun z => z.1.1) (fun z => z.1.2) (-R)
      ⟨p.left_mem R, le_rfl, (abs_le.mp ((p.b_abs (q.b i)).trans hp)).1⟩
      (fun _ _ k => k.1.1 rfl) (fun j _ _ k => k.1.2 j rfl)
      (fun y k => h.low i y (fun j hj => k j
        ⟨p.b_mem R j,(abs_le.mp ((p.b_abs j).trans hp)).1,hj⟩)))
    (fun i => heard_lift g k (T := T)
      (u := p.palette R ∩ Set.Icc ((q.pos p).2 i) R)
      c.T q.E i p.2 (fun z => z.2.1) (fun z => z.2.2) R
      ⟨p.right_mem R, (abs_le.mp ((p.t_abs (q.t i)).trans hp)).2, le_rfl⟩
      (fun _ _ k => k.2.1 rfl) (fun j _ _ k => k.2.2 j rfl)
      (fun y k => h.high i y (fun j hj => k j
        ⟨p.t_mem R j,hj,(abs_le.mp ((p.t_abs j).trans hp)).2⟩)))
  rw [Plan.rent] at hg
  apply Eval.couples
  change Eval _ _ (Tile.rows (panes g _) q.E.toEquiv) T c.mat (rent X R p)
  have hm : c.mat = (fun x z => if x = f z ∧ x = u z then (1 : ℂ) else 0) ∘ q.E := by
    ext y z
    simp [mat, f, u, -map_sub, AddEquiv.eq_symm_apply, eq_sub_iff_add_eq']
    simp [eq_comm]
  rw [hm]
  exact hg.rows hv q.E.toEquiv

end Chart
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
