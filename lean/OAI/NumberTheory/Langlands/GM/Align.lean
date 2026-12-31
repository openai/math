module

public import OAI.NumberTheory.Langlands.GM.GaugeTangent
public import OAI.NumberTheory.Langlands.GM.NF
import OAI.NumberTheory.Langlands.GM.GaugeAd

/-!
# Positioning a group over a number field
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

open NormedSpace LAG
open scoped _root_.Matrix
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [DecidableEq J]
    {G : Subgroup (Gl n ℂ)}

namespace Align

/-- Solve in the orbit of unitaries centralizing the diagonal part of G. -/
structure Suitable (G : Subgroup (Gl n ℂ)) (x : Gl n ℂ) : Prop where
  unitary : x ∈ unitaryGrp n
  comm (g) : g ∈ G → BiDiag g → Commute g.val x.val

namespace Suitable

theorem one (G : Subgroup (Gl n ℂ)) : Suitable G 1 :=
  ⟨one_mem _,fun _ _ _ => Commute.one_right _⟩

variable {x y : Gl n ℂ}

theorem mul (a : Suitable G x) (b : Suitable G y) : Suitable G (x*y) :=
  ⟨mul_mem a.unitary b.unitary,fun g hg d => (a.comm g hg d).mul_right (b.comm g hg d)⟩

theorem keep (a : Suitable G x) {g} (h : g ∈ G) (d : BiDiag g) :
    g ∈ changeGrp G x := by
  refine mem_changeGrp.mpr ?_
  have : Commute g x := Units.ext (a.comm g h d)
  rwa [mul_assoc,this.eq,inv_mul_cancel_left]

theorem royal (a : Suitable G x) (r : Royal G) : Royal (changeGrp G x) := by
  refine r.after fun T h d => comm_of_exp fun t => ?_
  have e (X : M n ℂ) (hd : X.IsDiag) : (uexp X).val.IsDiag := by
    rw [← hd.diagonal_diag,val_uexp,Matrix.exp_diagonal]
    exact Matrix.isDiag_diagonal _
  rw [← algebraMap_smul ℂ t]
  exact a.comm _ (h t) ⟨e _ (d.smul _),by rw [← uexp_neg]; exact e _ (d.smul _).neg⟩

end Suitable

def param (G : Subgroup (Gl n ℂ)) : Submodule ℝ (M n ℂ) where
  carrier := {X | Xᴴ = -X ∧ ∀ g ∈ G, BiDiag g → Commute g.val X}
  add_mem' := fun h k => ⟨by rw [Matrix.conjTranspose_add,h.1,k.1,neg_add],
    fun g hg d => (h.2 g hg d).add_right (k.2 g hg d)⟩
  zero_mem' := ⟨by simp,fun _ _ _ => Commute.zero_right _⟩
  smul_mem' := fun t _ h =>
    ⟨by simp [h.1],fun g hg d => (h.2 g hg d).smul_right t⟩

theorem exp_suitable {X} (h : X ∈ param G) : Suitable G (uexp X) where
  unitary := by
    rw [mem_unitaryGrp,val_uexp,← uexp_neg,val_uexp,← Matrix.exp_conjTranspose,h.1]
  comm _ hg d := (h.2 _ hg d).exp_right

theorem align (p : Placed G) (s : Shape n J) (hs : Regular ℂ s.act) :
    ∃ x P, Suitable G x ∧ Projector (changeGrp G x) s P ∧
      ∀ i j, IsAlgebraic ℚ (P i j) := by
  let U := (param G).map (s.daLinear.restrictScalars ℝ)
  let S := {P | ∃ x, Suitable G x ∧ Projector (changeGrp G x) s P}
  have h : S.Nonempty := by
    obtain ⟨P,h⟩ := exists_projector (changeGrp G 1) s
    exact ⟨P,1,Suitable.one _,h⟩
  have stay (P) (hp : P ∈ S) (Y) (hY : Y ∈ U) :
      adG (uexp Y) P ∈ S := by
    obtain ⟨X,hX,rfl⟩ := hY
    obtain ⟨x,a,m⟩ := hp
    have b := exp_suitable hX
    refine ⟨_,b.mul a,?_⟩
    have h := m.twirl b.unitary
    rw [changeGrp_changeGrp,s.act_uexp,← uexp_neg,s.act_uexp,s.da_neg] at h
    rw [adG_apply,← uexp_neg]
    exact h
  obtain ⟨P,⟨x,a,m⟩,h⟩ := gauge_single U S h stay (by
    rintro P ⟨x,a,m⟩ d
    obtain ⟨X,sk,c,e⟩ := swing_drift (p.changeGrp a.unitary) m hs d
    have : X ∈ param G := ⟨sk,fun g hg bd => c g (a.keep hg bd) bd⟩
    exact ⟨_, Submodule.mem_map_of_mem this, e⟩)
  exact ⟨x,P,a,m,h⟩

end Align

def AlgebraicCut (G : Subgroup (Gl n ℂ)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (s : Shape n J) (P : M J ℂ),
    CutsOut G s ∧ Projector G s P ∧ ∀ i j, IsAlgebraic ℚ (P i j)

theorem AlgebraicCut.stable (c : AlgebraicCut G) :
    ∃ B, NF B ∧ Stable B G := by
  obtain ⟨J,_,_,s,P,cut,m,h⟩ := c
  obtain ⟨B,b,_,e⟩ := NF.bot.exists_field (fun i : J × J => P i.1 i.2) (fun _ => h ..)
  exact ⟨B,b,m.stable cut (fun i j => e (i,j))⟩

theorem align_royal (p : Placed G) (r : Royal G) {s : Shape n J} (hs : Regular ℂ s.act)
    (c : CutsOut G s) :
    ∃ x, Placed (changeGrp G x) ∧ Royal (changeGrp G x) ∧ AlgebraicCut (changeGrp G x) := by
  obtain ⟨x,P,a,m,h⟩ := Align.align p s hs
  exact ⟨x,p.changeGrp a.unitary,a.royal r,_,_,_,s,P,c.twirl x,m,h⟩

end OAI.NumberTheory.Langlands.GM
