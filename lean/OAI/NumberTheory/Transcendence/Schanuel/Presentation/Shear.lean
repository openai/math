module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ColumnCost

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Matrix Classical
open scoped Kronecker

variable {X Y : Type}

namespace Sail

variable (p q : PP X)

/-- Conditioning rows on the original column index. -/
abbrev condRows : Matrix p.K p.portLayout.port ℂ := p.cond.mat

/-- Output block. -/
def out : Matrix X p.portLayout.port ℂ := p.gen.mat.submatrix Sum.inr id

lemma blocks : p.gen.mat = fromRows (condRows p) (out p) := by
  ext (_|_) <;> rfl

lemma sol_iff (v : p.portLayout.port → ℂ) (x : X → ℂ) :
    p.Sol v x ↔ condRows p *ᵥ v = 0 ∧ out p *ᵥ v = x := by
  rw [PP.Sol, blocks, fromRows_mulVec]
  exact ⟨fun h => ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩,
    fun h => by rw [h.1,h.2]; rfl⟩

/-- Output signal of p embedded in rows of q. -/
def carry : Matrix (q.K ⊕ X) p.portLayout.port ℂ := fromRows 0 (out p)

/-- The correction term: the difference of the two matrices vanishes
on the kernel of the conditioning rows, so factors through them. -/
lemma correction [Fintype X] [DecidableEq X] {E} (h : p.Action q 1 E) :
    ∃ C : Matrix (q.K ⊕ X) p.K ℂ,
      q.gen.mat * E = carry p q + C * condRows p := by
  let T := q.gen.mat * E - carry p q
  have zero (v) (hv : condRows p *ᵥ v = 0) : T *ᵥ v = 0 := by
    have hs := h ((sol_iff ..).mpr ⟨hv,rfl⟩)
    rw [one_mulVec, PP.Sol] at hs
    dsimp only [T]
    rw [sub_mulVec, sub_eq_zero, ← mulVec_mulVec, hs,
      carry, fromRows_mulVec, zero_mulVec, PP.pad]
  obtain ⟨R,hR⟩ := (condRows p).mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr p.cond.surj)
  suffices T = (T * LinearMap.toMatrix' R) * condRows p from
    ⟨_,sub_eq_iff_eq_add'.mp this⟩
  apply ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← sub_eq_zero, ← mulVec_sub]
  apply zero
  rw [mulVec_sub,sub_eq_zero]
  exact (LinearMap.congr_fun hR _).symm

abbrev legs (b : Bool) : PortLayout := Bool.rec (motive := fun _ => PortLayout) p.portLayout q.portLayout b

/-- Port layout and rows for our disk family. -/
abbrev portLayout := PortLayout.sigma (legs p q)
abbrev Rows := p.K ⊕ q.K ⊕ X

lemma rad_le :
    (portLayout p q).rad ≤ p.portLayout.rad + q.portLayout.rad := by
  apply PortLayout.rad_sigma_le
  rintro (_|_)
  · exact le_add_of_nonneg_right q.portLayout.rad_nonneg
  · exact le_add_of_nonneg_left p.portLayout.rad_nonneg

abbrev L : Matrix p.portLayout.port (portLayout p q).port ℂ := PortLayout.tagOut (legs p q) false
abbrev R : Matrix q.portLayout.port (portLayout p q).port ℂ := PortLayout.tagOut (legs p q) true

/-- Our disk family. -/
def matrix (z : ℂ) : Matrix (Rows p q) (portLayout p q).port ℂ :=
  fromRows (condRows p * L p q)
    (fromRows (condRows q * R p q) (out p * L p q + z • (out q * R p q)))

lemma diff_matrix (i j) :
    Differentiable ℂ (fun z => matrix p q z i j) := by
  rcases i with i|(i|i)
  · exact differentiable_const _
  · exact differentiable_const _
  · change Differentiable ℂ (fun z : ℂ => (out p * L p q) i j + z • ((out q * R p q) i j))
    fun_prop

private lemma can_tag (vl : p.portLayout.port → ℂ) (vr : q.portLayout.port → ℂ) :
    ∃ v, L p q *ᵥ v = vl ∧ R p q *ᵥ v = vr := by
  refine ⟨PortLayout.tagIn (legs p q) false *ᵥ vl + PortLayout.tagIn (legs p q) true *ᵥ vr, ?_, ?_⟩
  · rw [L, mulVec_add, mulVec_mulVec, mulVec_mulVec, PortLayout.tagOut_tagIn,
      PortLayout.tagOut_tagIn_zero _ (by decide), one_mulVec, zero_mulVec, add_zero]
  · rw [R, mulVec_add, mulVec_mulVec, mulVec_mulVec, PortLayout.tagOut_tagIn,
      PortLayout.tagOut_tagIn_zero _ (by decide), one_mulVec, zero_mulVec, zero_add]

private lemma can_emit (a : p.K → ℂ) (x : X → ℂ) :
    ∃ v, condRows p *ᵥ v = a ∧ out p *ᵥ v = x := by
  obtain ⟨v,hv⟩ := p.gen.surj (Sum.elim a x)
  rw [blocks,fromRows_mulVec] at hv
  exact ⟨v,funext fun i => congrFun hv (.inl i),funext fun i => congrFun hv (.inr i)⟩

lemma surj_matrix (z : ℂ) : Surj (matrix p q z) := fun y => by
  obtain ⟨vl,hpl,hx⟩ := can_emit p (y ∘ Sum.inl) (y ∘ Sum.inr ∘ Sum.inr)
  obtain ⟨vr,hqr,hzero⟩ := can_emit q (y ∘ Sum.inr ∘ Sum.inl) 0
  obtain ⟨v,hl,hr⟩ := can_tag p q vl vr
  refine ⟨v,?_⟩
  simp only [matrix, fromRows_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, hl, hr,
    hpl, hqr, hx, hzero, smul_zero, add_zero]
  ext (_|(_|_)) <;> rfl

@[implicit_reducible]
def family (z : ℂ) : Gen (Rows p q) where
  portLayout := portLayout p q
  mat := matrix p q z
  surj := surj_matrix p q z

end Sail

namespace Gen

variable (g : Gen X) (h : Gen Y)

abbrev duetLegs (b : Bool) : PortLayout :=
  Bool.rec (motive := fun _ => PortLayout) g.portLayout h.portLayout b

@[implicit_reducible]
def duetPart (b : Bool) : Gen (bif b then Y else X) where
  portLayout := duetLegs g h b
  mat := Bool.rec (motive := fun b =>
    Matrix (bif b then Y else X) (duetLegs g h b).port ℂ) g.mat h.mat b
  surj := by cases b; exact g.surj; exact h.surj

/-- Tagged sum of generators, with port layout determined (definitionally)
by just the two port layouts. -/
@[implicit_reducible]
def duet : Gen (X ⊕ Y) :=
  (sigma (duetPart g h)).rows _ (Equiv.sumEquivSigmaBool X Y).injective

lemma duet_mat :
    (g.duet h).mat =
      fromRows (g.mat * PortLayout.tagOut (duetLegs g h) false)
        (h.mat * PortLayout.tagOut (duetLegs g h) true) := by
  apply ext_of_mulVec_single
  intro v
  rw [fromRows_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    PortLayout.tagOut_mulVec, PortLayout.tagOut_mulVec]
  ext (x|y)
  · exact sigmaMat_mulVec (duetPart g h) _ false x
  · exact sigmaMat_mulVec (duetPart g h) _ true y

end Gen

namespace Sail

variable (p q : PP X)

def zeroReorder : Rows p q ≃ (p.K ⊕ X) ⊕ q.K :=
  ((Equiv.refl _).sumCongr (Equiv.sumComm ..)).trans (Equiv.sumAssoc ..).symm

lemma family_zero :
    family p q 0 =
      (p.gen.duet q.cond).rows _ (zeroReorder p q).injective := by
  unfold family Gen.rows
  congr 1
  rw [Gen.duet_mat, matrix, zero_smul, add_zero]
  ext (_|(_|_)) <;> rfl

/-- The other tagged sum. -/
@[implicit_reducible]
def tip : Gen (Rows p q) :=
  p.cond.duet q.gen

abbrev tipMatrix : Matrix (Rows p q) (portLayout p q).port ℂ := (tip p q).mat

lemma tip_mat :
    tipMatrix p q = fromRows (condRows p * L p q) (q.gen.mat * R p q) :=
  Gen.duet_mat ..

/-! On the boundary, the family (up to unimodular row operations) is
also obtainable by column operations from the tip. -/

def spin (E : Matrix q.portLayout.port p.portLayout.port ℂ) (z : ℂ) :
    Matrix (portLayout p q).port (portLayout p q).port ℂ :=
  1 + z⁻¹ • (PortLayout.tagIn (legs p q) true * E * L p q)

lemma spin_left (E : Matrix q.portLayout.port p.portLayout.port ℂ) (z : ℂ) :
    L p q * spin p q E z = L p q := by
  simp [spin, Matrix.mul_add, ← Matrix.mul_assoc, L, PortLayout.tagOut_tagIn_zero]

lemma spin_right (E : Matrix q.portLayout.port p.portLayout.port ℂ) (z : ℂ) :
    R p q * spin p q E z = R p q + z⁻¹ • (E * L p q) := by
  simp [spin, Matrix.mul_add, ← Matrix.mul_assoc, R]

lemma cost_spin {E : Matrix q.portLayout.port p.portLayout.port ℂ} {t a : ℝ} (ht : 0 < t)
    (hc : Cost t p.portLayout q.portLayout E a) {z : ℂ} (hz : ‖z‖ = 1) :
    Cost t (portLayout p q) (portLayout p q) (spin p q E z)
      (a + (2 * (p.portLayout.rad + q.portLayout.rad) + t)) := by
  have h := (Cost.one t (portLayout p q)).add
    ((((Cost.tagIn t (legs p q) true).mul hc).mul (Cost.tagOut t (legs p q) false)).smul
      (show ‖z⁻¹‖ ≤ 1 by simp [hz])) ht
  rw [zero_add, add_zero, max_eq_right hc.nonneg, max_self] at h
  exact h.mono ht (by gcongr; exact rad_le p q)

variable [DecidableEq X]

def phase (z : ℂ) : Matrix (q.K ⊕ X) (q.K ⊕ X) ℂ :=
  fromBlocks 1 0 0 (z • (1 : Matrix X X ℂ))

def turn (C : Matrix (q.K ⊕ X) p.K ℂ) (z : ℂ) :
    Matrix (Rows p q) (Rows p q) ℂ :=
  fromBlocks 1 0 (z⁻¹ • C) (phase q z⁻¹)

variable [Fintype X]

lemma det_turn (C : Matrix (q.K ⊕ X) p.K ℂ) (z : ℂ) :
    (turn p q C z).det = z⁻¹ ^ Fintype.card X := by
  simp [turn, phase]

private lemma phase_mul {z : ℂ} (hz : z ≠ 0) :
    phase q z⁻¹ *
        fromRows (condRows q * R p q) (out p * L p q + z • (out q * R p q)) =
      q.gen.mat * R p q + z⁻¹ • (carry p q * L p q) := by
  rw [phase, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, Matrix.zero_mul,
    smul_mul, Matrix.one_mul, add_zero, zero_add, smul_add, inv_smul_smul₀ hz, carry,
    blocks q, fromRows_mul, fromRows_mul, Matrix.zero_mul]
  ext (_|_) <;> simp [add_comm]

lemma spin_eq {E : Matrix q.portLayout.port p.portLayout.port ℂ}
    {C : Matrix (q.K ⊕ X) p.K ℂ} (hc : q.gen.mat * E = carry p q + C * condRows p)
    {z : ℂ} (hz : z ≠ 0) :
    tipMatrix p q * spin p q E z = turn p q C z * matrix p q z := by
  rw [tip_mat, fromRows_mul, Matrix.mul_assoc, spin_left, Matrix.mul_assoc, spin_right,
    Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc _ E, hc, Matrix.add_mul, smul_add,
    turn, matrix, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero,
    phase_mul p q hz, smul_mul, Matrix.mul_assoc]
  congr 1
  abel

lemma boundary {E : Matrix q.portLayout.port p.portLayout.port ℂ} {t a : ℝ} (ht : 0 < t)
    (hc : Cost t p.portLayout q.portLayout E a) (h : p.Action q 1 E)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ turn : Matrix (Rows p q) (Rows p q) ℂ,
      Surj turn ∧ ‖turn.det‖ = 1 ∧
      ∃ spin, Cost t (portLayout p q) (portLayout p q) spin
        (a + (2 * (p.portLayout.rad + q.portLayout.rad) + t)) ∧
        tipMatrix p q * spin = turn * matrix p q z := by
  obtain ⟨C,hC⟩ := correction p q h
  have hz' : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  refine ⟨turn p q C z, ?_, by simp [det_turn,hz], spin p q E z,
    cost_spin p q ht hc hz, spin_eq p q hC hz'⟩
  rw [Surj, mulVec_surjective_iff_isUnit, isUnit_iff_isUnit_det, det_turn]
  exact (isUnit_iff_ne_zero.mpr hz').inv.pow _

end Sail

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
