module

public import OAI.NumberTheory.Langlands.GM.RoyalBasic
public import OAI.NumberTheory.Langlands.Placed
public import OAI.NumberTheory.Langlands.GM.Stable
import OAI.NumberTheory.Langlands.GM.Orth
import OAI.NumberTheory.Langlands.GM.Shape.WordMap

/-!
# Invariant tensor projector
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

open scoped _root_.Matrix
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [DecidableEq J]
    {G : Subgroup (Gl n ℂ)}

variable {s : Shape n J} {P : M J ℂ}

structure Projector (G : Subgroup (Gl n ℂ)) (s : Shape n J) (P : M J ℂ) : Prop where
  star : Pᴴ = P
  invariant (x : J → ℂ) : s.Fixed G (P *ᵥ x)
  fix {x} (h : s.Fixed G x) : P *ᵥ x = x

theorem exists_projector (G : Subgroup (Gl n ℂ)) (s : Shape n J) : ∃ P, Projector G s P := by
  let U : Submodule ℂ (J → ℂ) := {
    carrier := {x | s.Fixed G x}
    zero_mem' := fun _ _ => Matrix.mulVec_zero _
    add_mem' := fun a b g h => by rw [Matrix.mulVec_add,a g h,b g h]
    smul_mem' := fun z _ a g h => by rw [Matrix.mulVec_smul,a g h]
  }
  exact ⟨_, ortProj_adjoint U, ortProj_mem U, ortProj_fix U⟩

theorem Shape.Fixed.twirl {x} (h : s.Fixed G x) (g : Gl n ℂ) :
    s.Fixed (changeGrp G g) (s.act g *ᵥ x) := by
  intro y hy
  have hh := congrArg (fun v => s.act g *ᵥ v) (h _ (mem_changeGrp.mp hy))
  simpa only [Matrix.mulVec_mulVec, ← s.act_mul, ← mul_assoc,
    mul_inv_cancel, one_mul] using hh

theorem changeGrp_one (G : Subgroup (Gl n ℂ)) : changeGrp G 1 = G := by ext; simp

theorem CutsOut.twirl (c : CutsOut G s) (g) : CutsOut (changeGrp G g) s where
  mem h e := by
    rw [mem_changeGrp]
    refine c.mem _ fun x hx => ?_
    rw [s.act_mul,s.act_mul,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
      e _ (hx.twirl g), Matrix.mulVec_mulVec, s.act_inv_mul, Matrix.one_mulVec]

namespace Projector

theorem twirl (m : Projector G s P) {g} (hg : g ∈ unitaryGrp n) :
    Projector (changeGrp G g) s (s.act g * P * s.act g⁻¹) where
  star := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul, m.star,
      ← s.act_star, ← s.act_star, mem_unitaryGrp'.mp hg,
      mem_unitaryGrp'.mp ((unitaryGrp n).inv_mem hg), inv_inv, mul_assoc]
  invariant x := by
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    exact (m.invariant _).twirl g
  fix h := by
    have e := h.twirl g⁻¹
    rw [changeGrp_changeGrp, inv_mul_cancel, changeGrp_one] at e
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, m.fix e,
      Matrix.mulVec_mulVec,s.act_mul_inv, Matrix.one_mulVec]

theorem idem (m : Projector G s P) : P * P = P :=
  Matrix.ext_of_mulVec_single fun _ => by
    rw [← Matrix.mulVec_mulVec,m.fix (m.invariant _)]

theorem mul (m : Projector G s P) {g} (hg : g ∈ G) : s.act g * P = P :=
  Matrix.ext_of_mulVec_single fun _ => by rw [← Matrix.mulVec_mulVec,m.invariant _ _ hg]

theorem comm (m : Projector G s P) (p : Placed G) {g} (hg : g ∈ G) :
    Commute (s.act g) P := by
  have h := congrArg Matrix.conjTranspose (m.mul (p.star_mem hg))
  rw [Matrix.conjTranspose_mul,s.act_star,Matrix.conjTranspose_conjTranspose,m.star] at h
  exact (m.mul hg).trans h.symm

theorem central (m : Projector G s P) (p : Placed G) {Y}
    (h : ∀ g ∈ G, Commute (s.act g) Y) : Commute Y P := by
  have e (Z : M J ℂ) (hz : ∀ g ∈ G, Commute (s.act g) Z) :
      P * (Z * P) = Z * P := Matrix.ext_of_mulVec_single fun _ => by
    rw [← Matrix.mulVec_mulVec]
    refine m.fix fun g hg => ?_
    rw [Matrix.mulVec_mulVec,← mul_assoc,(hz _ hg).eq, mul_assoc,m.mul hg]
  have e' := congrArg Matrix.conjTranspose (e Yᴴ fun g hg => by
    have hh := congrArg Matrix.conjTranspose (h _ (p.star_mem hg)).eq.symm
    change _ * _ = _ * _
    simpa [s.act_star] using hh)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, m.star, mul_assoc,e Y h] at e'
  exact e'

theorem mem (m : Projector G s P) (c : CutsOut G s) {g} (h : s.act g * P = P) :
    g ∈ G :=
  c.mem g fun x hx => by
    rw [← m.fix hx,Matrix.mulVec_mulVec,h]

theorem tangent (m : Projector G s P) (c : CutsOut G s) {X}
    (h : s.da X * P = 0) : Tangent G X :=
  c.tangent fun x hx => by rw [← m.fix hx, Matrix.mulVec_mulVec,h,Matrix.zero_mulVec]

theorem stable (m : Projector G s P) (c : CutsOut G s) {B : Subfield ℂ}
    (hp : ∀ i j, P i j ∈ B) : Stable B G := by
  intro σ hσ g hg
  have : P.map σ = P := Matrix.ext fun i j => hσ _ (hp i j)
  refine m.mem c ?_
  rw [s.act_map, ← this, ← Matrix.map_mul,m.mul hg]

end Projector
end OAI.NumberTheory.Langlands.GM
