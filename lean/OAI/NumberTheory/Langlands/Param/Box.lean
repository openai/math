module

public import OAI.NumberTheory.Langlands.FRep.External
public import OAI.NumberTheory.Langlands.Param.Factors
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Langlands.FRep.Continuous

/-!
# Parameters on a product
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  (P Q : Param G) (R S : Param H)

theorem rep_box : (P.box R).rep.Iso (P.rep.box R.rep) :=
  rep_iso _ (P.semisimple_rep.box R.semisimple_rep) (by funext; simp)

@[simp] theorem box_eq_zero : P.box R = 0 ↔ P = 0 ∨ R = 0 := by
  rw [← dim_eq_zero_iff, dim_box, mul_eq_zero, dim_eq_zero_iff, dim_eq_zero_iff]

variable {P Q R S}

theorem Simple.box (hp : P.Simple) (hr : R.Simple) : (P.box R).Simple :=
  (P.rep_box R).simple.mpr (FRep.Simple.box hp hr)

/-- Classification of irreducible parameters of a product. -/
theorem Simple.exists_box {Z : Param (G × H)} (hz : Z.Simple) :
    ∃ (P : Param G) (R : Param H), P.Simple ∧ R.Simple ∧ Z = P.box R := by
  obtain ⟨X, Y, hx, hy, e⟩ := FRep.Simple.exists_box hz
  have hc := Z.isContinuous_rep.of_embeds e.symm.embeds
  have cx : X.IsContinuous := (hc.comp (.inl ..) (ContinuousMonoidHom.inl G H).continuous).of_embeds
    (FRep.embeds_box_left hy.dim_pos)
  have cy : Y.IsContinuous := (hc.comp (.inr ..) (ContinuousMonoidHom.inr G H).continuous).of_embeds
    (FRep.embeds_box_right hx.dim_pos)
  refine ⟨X.toParam cx, Y.toParam cy, by simpa, by simpa, ?_⟩
  ext
  rw [← Z.char_rep, e.char, FRep.char_box]
  rfl

@[simp] theorem simple_box : (P.box R).Simple ↔ P.Simple ∧ R.Simple := by
  refine ⟨fun h => ?_, fun h => h.1.box h.2⟩
  obtain ⟨hp, hr⟩ := not_or.mp (mt (box_eq_zero ..).mpr h.ne_zero)
  obtain ⟨_, hs⟩ := simple_iff.mp h
  refine ⟨simple_iff.mpr ⟨hp, ?_⟩, simple_iff.mpr ⟨hr, ?_⟩⟩
  · rintro A B rfl
    simpa [hr] using hs _ _ (add_box A B R)
  · rintro A B rfl
    simpa [hp] using hs _ _ (box_add P A B)

variable (P Q R S)

@[simp] theorem comp_box_inl : (P.box R).comp (.inl ..) = R.dim • P := by
  ext
  simp [mul_comm]

@[simp] theorem comp_box_inr : (P.box R).comp (.inr ..) = P.dim • R := by
  ext
  simp

theorem box_mono {P Q : Param G} {R S : Param H} (h₁ : P ≤ Q) (h₂ : R ≤ S) :
    P.box R ≤ Q.box S := by
  obtain ⟨A, rfl⟩ := h₁
  obtain ⟨B, rfl⟩ := h₂
  rw [add_box, box_add]
  exact le_self_add.trans le_self_add

/-- The additive map for `box`. -/
def boxHomLeft : Param G →+ Param (G × H) where
  toFun x := x.box R
  map_zero' := zero_box ..
  map_add' _ _ := add_box ..

@[simp] theorem boxHomLeft_apply (x : Param G) : (boxHomLeft R) x = x.box R := rfl

@[simp] theorem sum_box {ι : Type*} (s : Finset ι) (p : ι → Param G) :
    (∑ i ∈ s, p i).box R = ∑ i ∈ s, (p i).box R :=
  map_sum (boxHomLeft R) p s

@[simp] theorem multiset_sum_box (s : Multiset (Param G)) :
    s.sum.box R = (s.map (·.box R)).sum :=
  map_multiset_sum (boxHomLeft R) s

@[simp] theorem nsmul_box (n : ℕ) (x : Param G) :
    (n • x).box R = n • x.box R :=
  map_nsmul (boxHomLeft R) n x

/-- The additive map for `box`. -/
def boxHomRight : Param H →+ Param (G × H) where
  toFun x := P.box x
  map_zero' := box_zero ..
  map_add' _ _ := box_add ..

@[simp] theorem boxHomRight_apply (x : Param H) : (boxHomRight P) x = P.box x := rfl

@[simp] theorem box_sum {ι : Type*} (s : Finset ι) (p : ι → Param H) :
    P.box (∑ i ∈ s, p i) = ∑ i ∈ s, P.box (p i) :=
  map_sum (boxHomRight P) p s

@[simp] theorem box_multiset_sum (s : Multiset (Param H)) :
    P.box s.sum = (s.map (P.box ·)).sum :=
  map_multiset_sum (boxHomRight P) s

@[simp] theorem box_nsmul (n : ℕ) (x : Param H) :
    P.box (n • x) = n • P.box x :=
  map_nsmul (boxHomRight P) n x

variable {P Q R S}

private theorem eq_of_smul (hp : P.Simple) (hq : Q.Simple) {n m : ℕ}
    (hn : 0 < n) (h : n • P = m • Q) : P = Q := by
  classical
  have e := congrArg P.homDim h
  by_contra hne
  rw [homDim_nsmul_right, homDim_nsmul_right] at e
  exact hn.ne' (by simpa [hp.homDim hp, hp.homDim hq, hne] using e)

/-- Both factors are unique. -/
theorem Simple.box_inj (hp : P.Simple) (hr : R.Simple) :
    P.box R = Q.box S ↔ P = Q ∧ R = S := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain ⟨hq, hs⟩ := simple_box.mp (h ▸ hp.box hr)
  exact ⟨eq_of_smul hp hq hr.dim_pos (by rw [← comp_box_inl, h, comp_box_inl]),
    eq_of_smul hr hs hp.dim_pos (by rw [← comp_box_inr, h, comp_box_inr])⟩

variable (P Q R S)

theorem homDim_box :
    (P.box R).homDim (Q.box S) = P.homDim Q * R.homDim S := by
  induction P using simple_induction with
  | zero => simp
  | add => simp [*, add_mul]
  | simple P hp =>
    induction Q using simple_induction with
    | zero => simp
    | add => simp [*, add_mul]
    | simple Q hq =>
      induction R using simple_induction with
      | zero => simp
      | add => simp [*, mul_add]
      | simple R hr =>
        induction S using simple_induction with
        | zero => simp
        | add => simp [*, mul_add]
        | simple S hs =>
          classical
          rw [(hp.box hr).homDim (hq.box hs), hp.homDim hq, hr.homDim hs]
          simp only [hp.box_inj hr]
          by_cases h : P = Q <;> simp [h]

theorem factors_box :
    (P.box R).factors = P.factors.bind (fun A => R.factors.map (A.box ·)) := by
  induction P using simple_induction with
  | zero => simp
  | add => simp [*]
  | simple P hp =>
    rw [hp.factors, Multiset.singleton_bind]
    induction R using simple_induction with
    | zero => simp
    | add => simp [*]
    | simple R hr => simp [(hp.box hr).factors, hr.factors]

theorem mult_box :
    (P.box R).mult (Q.box S) = P.mult Q * R.mult S := by
  by_cases h : (P.box R).Simple
  · obtain ⟨hp, hr⟩ := simple_box.mp h
    rw [h.mult_eq_homDim, homDim_box, hp.mult_eq_homDim, hr.mult_eq_homDim]
  · rw [mult_eq_zero_of_not_simple _ h, eq_comm, mul_eq_zero]
    exact (not_and_or.mp (mt simple_box.mpr h)).imp
      (mult_eq_zero_of_not_simple _) (mult_eq_zero_of_not_simple _)

theorem Simple.box_le_iff {P : Param G} {R : Param H} (hp : P.Simple) (hr : R.Simple) :
    P.box R ≤ Q.box S ↔ P ≤ Q ∧ R ≤ S := by
  rw [(hp.box hr).le_iff, homDim_box, CanonicallyOrderedAdd.mul_pos, hp.le_iff, hr.le_iff]

theorem box_le_left (hr : R ≠ 0) : P.box R ≤ Q.box R ↔ P ≤ Q := by
  refine ⟨fun h => ?_, fun h => box_mono h le_rfl⟩
  obtain ⟨B, hb⟩ := Multiset.exists_mem_of_ne_zero (mt factors_eq_zero.mp hr)
  rw [le_iff_mult] at h ⊢
  intro A
  specialize h (A.box B)
  rw [mult_box, mult_box] at h
  exact le_of_mul_le_mul_right h ((mult_pos _).mpr hb)

theorem box_le_right (hp : P ≠ 0) : P.box R ≤ P.box S ↔ R ≤ S := by
  refine ⟨fun h => ?_, fun h => box_mono le_rfl h⟩
  obtain ⟨A, ha⟩ := Multiset.exists_mem_of_ne_zero (mt factors_eq_zero.mp hp)
  rw [le_iff_mult] at h ⊢
  intro B
  specialize h (A.box B)
  rw [mult_box, mult_box] at h
  exact le_of_mul_le_mul_left h ((mult_pos _).mpr ha)

theorem box_inj_left (hr : R ≠ 0) : P.box R = Q.box R ↔ P = Q := by
  simp only [le_antisymm_iff, box_le_left _ _ _ hr]

theorem box_inj_right (hp : P ≠ 0) : P.box R = P.box S ↔ R = S := by
  simp only [le_antisymm_iff, box_le_right _ _ _ hp]

end OAI.NumberTheory.Langlands.Param
