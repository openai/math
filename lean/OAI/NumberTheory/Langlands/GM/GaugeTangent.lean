module

public import OAI.NumberTheory.Langlands.GM.Diff.Velocity
public import OAI.NumberTheory.Langlands.GM.AdRep
public import OAI.NumberTheory.Langlands.GM.Projector

/-!
# A derivative is tangent to the unitary orbit of the tensor projector
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

open scoped _root_.Matrix
open LAG
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [DecidableEq J]
    {G : Subgroup (Gl n ℂ)}

/-- Diagonal unit, both directions. -/
def BiDiag (g : Gl n ℂ) := g.val.IsDiag ∧ g⁻¹.val.IsDiag

theorem BiDiag.star {g : Gl n ℂ} (h : BiDiag g) : BiDiag (star g) :=
  ⟨h.1.conjTranspose, by rw [← star_inv]; exact h.2.conjTranspose⟩

private theorem diag_act (s : Shape n J) {g} (h : BiDiag g) : (s.act g).IsDiag := by
  induction s generalizing g
  case taut => exact h.1
  case trivial => exact Matrix.isDiag_one
  case dual _ i => exact (i (g := g⁻¹) ⟨h.2, by rw [inv_inv]; exact h.1⟩).transpose
  case tens _ _ i j => exact (i h).kronecker (j h)
  case plus _ _ i j => exact (i h).fromBlocks (j h)

private theorem diag_comm (d : Diff) {A P : M J ℂ} (ha : A.IsDiag) (hc : Commute A P) :
    Commute A (d.mat P) := by
  rw [← ha.diagonal_diag] at hc ⊢
  refine Matrix.ext fun i j => ?_
  have h := Matrix.ext_iff.mpr hc.eq i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal,mul_comm] at h ⊢
  by_cases e : P i j = 0
  · simp [Diff.mat_apply,e]
  · rw [mul_left_cancel₀ e h]

private theorem comm_of_ad {g : Gl n ℂ} {P} (e : adG g P = P) : Commute P g.val := by
  change P * g.val = g.val * P
  nth_rw 1 [← e]
  rw [adG_apply,mul_assoc, Units.inv_mul, mul_one]

/-- Infinitesimal action on P. -/
def swing (s : Shape n J) (P : M J ℂ) : M n ℂ →ₗ[ℂ] M J ℂ where
  toFun X := s.da X * P - P * s.da X
  map_add' _ _ := by rw [Shape.da_add,add_mul,mul_add]; abel
  map_smul' _ _ := by rw [Shape.da_smul,smul_mul_assoc,mul_smul_comm,← smul_sub]; rfl

theorem swing_apply (s : Shape n J) (P : M J ℂ) (X) :
    swing s P X = s.da X * P - P * s.da X := rfl

variable {s : Shape n J} {P : M J ℂ}

private theorem swing_map (g : Gl n ℂ) (hc : Commute (s.act g) P) (X) :
    swing s P (adG g X) = adG (s.runner g) (swing s P X) := by
  have fix : adG (s.runner g) P = P := adG_fix hc.symm
  have eq : s.da (adG g X) = adG (s.runner g) (s.da X) := s.da_conj g X
  rw [swing_apply,swing_apply,map_sub,map_mul,map_mul,fix,eq]

private theorem offdiag {Y : M J ℂ} (hp : P*P=P) (h : Y = Y*P + P*Y) (hc : Commute Y P) :
    Y = 0 := by
  rw [← hc.eq] at h
  have e : Y*P = 0 := by
    have f := congrArg (· * P) h
    rw [add_mul,mul_assoc,hp] at f
    exact (add_eq_left.mp f.symm)
  rwa [e,add_zero] at h

private theorem swing_forced (p : Placed G) (m : Projector G s P) (d : Diff) {X}
    (h : ∀ g ∈ G, swing s P X - adG (s.runner g) (swing s P X) = swing s P (d.drift g)) :
    d.mat P = swing s P X := by
  apply sub_eq_zero.mp
  apply offdiag m.idem
  · have e := congrArg d.mat m.idem
    rw [Diff.mat_mul] at e
    rw [swing_apply, sub_mul,mul_sub,sub_mul,mul_sub,
      mul_assoc (s.da X),← mul_assoc P P,m.idem,← mul_assoc P (s.da X)]
    calc
      _ = d.mat P * P + P * d.mat P - (s.da X * P - P * s.da X) := by rw [e]
      _ = _ := by abel
  · refine m.central p fun g hg => (comm_of_ad (g := s.runner g) ?_).symm
    have hd : d.mat P - adG (s.runner g) (d.mat P) = swing s P (d.drift g) :=
      d.mat_commute s g (m.comm p hg)
    rw [map_sub]
    exact (sub_eq_sub_iff_sub_eq_sub.mp (hd.trans (h g hg).symm)).symm

theorem swing_drift (p : Placed G) (m : Projector G s P) (hs : Regular ℂ s.act) (d : Diff) :
    ∃ X : M n ℂ, Xᴴ = -X ∧
      (∀ g ∈ G, BiDiag g → Commute g.val X) ∧
      d.mat P = swing s P X := by
  obtain ⟨a,ha,left⟩ := p.pseudo_ad (r := s.runner.comp G.subtype)
    ((runner_regular hs).comp regular_subtype_val) (swing s P) (fun g => swing_map _ (m.comm p g.2))
  let X := a (d.mat P)
  have hd : d.mat P = swing s P X := by
    refine swing_forced p m d (fun g hg => ?_)
    have hc := m.comm p hg
    have e : a (adG (s.runner g) (d.mat P)) = adG g X := ha ⟨g,hg⟩ _
    have f : d.mat P - adG (s.runner g) (d.mat P) = swing s P (d.drift g) := d.mat_commute s g hc
    rw [← swing_map _ hc, ← e]
    unfold X
    rw [← map_sub, ← map_sub, f, left]
  have comm (g : Gl n ℂ) (hg : g ∈ G) (diag : BiDiag g) : Commute g.val X := by
    have f : adG (s.runner g) (d.mat P) = d.mat P :=
      adG_fix (diag_comm d (diag_act s diag) (m.comm p hg)).symm
    have e : a (adG (s.runner g) (d.mat P)) = adG g X := ha ⟨g,hg⟩ _
    exact (comm_of_ad (by rw [← e, f])).symm
  have hstar : swing s P Xᴴ = -d.mat P := by
    have e := congrArg Matrix.conjTranspose hd
    rw [swing_apply, ← Diff.mat_star,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul,m.star] at e
    rw [swing_apply,s.da_star,e,neg_sub]
  refine ⟨(2:ℂ)⁻¹ • (X-Xᴴ),?_,?_,?_⟩
  · simp [← smul_neg]
  · intro g hg diag
    refine ((comm g hg diag).sub_right ?_).smul_right _
    have e := congrArg Matrix.conjTranspose (comm _ (p.star_mem hg) diag.star).eq
    change (g.valᴴ * X)ᴴ = (X * g.valᴴ)ᴴ at e
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at e
    exact e.symm
  · rw [map_smul,map_sub,hstar,← hd,sub_neg_eq_add,← two_smul ℂ, inv_smul_smul₀]
    norm_num

end OAI.NumberTheory.Langlands.GM
