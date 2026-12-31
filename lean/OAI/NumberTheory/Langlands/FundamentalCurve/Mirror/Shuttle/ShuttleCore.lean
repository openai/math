module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Shuttle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Laws
public import OAI.CategoryTheory.Langlands.BiexactTensor
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet.Mixed
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData.Chart
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Models.ModelFuel

/-!
Joining unshifted. B-sector identities and semistability extend
from integer probes. The buffer hypothesis supplies mixed compatibility
for pairing with the A stage.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Var
open scoped Ac

open Entangle AlignCal
open scoped Matrix.Norms.Elementwise
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable [Measured C] [LengthComplete C]
variable {S : Stage M N C} {w : Ctx Noise} {σ J : Type} [Fintype σ] [Fintype J]
variable {X : σ → C} {r : Roots S w X}

namespace Shuttle

variable {i : w.pos ↪ J} {H : Shuttle r J} {R : RawB r.sheet J}

section Sectors

private lemma eqB (f g : Test J →ₗ[ℝ] ℝ)
    (h : ∀ x, f (probeB x) = g (probeB x)) (x) :
    f (focus 1 (sym x)) = g (focus 1 (sym x)) := by
  have t (y) (hy : y ∈ tests J) : f (focus 1 (sym y)) = g (focus 1 (sym y)) :=
    (MirrorData.le_test _ _ (fun z => (h z).le) hy).antisymm <|
      MirrorData.le_test _ _ (fun z => (h z).ge) hy
  obtain ⟨u,hu,v,hv,rfl⟩ := (tests_cone J).exists_sub x
  rw [map_sub,map_sub,map_sub,map_sub,t _ hu,t _ hv]

variable [TensorRightExact C]
variable (hr : r.Valid) (v : R.Valid) {κ : Fin 2 → ℝ} {e : Form (Test J)}
variable (b : BlockB R.b R.D κ e)
include hr v

open Classical in
private lemma face (A : Set σ) (x) :
    R.D x (Sb.face X A) =
      ↑(∑ j ∈ A.toFinset, len C (X j) * R.slope j (probeB x)) := by
  have := v.sectors x A.toFinset
  erw [hr.sup_sector,Set.coe_toFinset] at this
  rw [this]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [hr.rk_sector]

include b

private lemma face_reg (A : Set σ) : R.b.reg (Sb.face X A) := by
  obtain ⟨_,_,h⟩ := b.deck
  apply h
  intro j
  rw [face hr v]
  exact EReal.coe_ne_bot _

set_option backward.isDefEq.respectTransparency.types false in
private lemma face_val (A : Set σ) (y) :
    R.b.deg (Sb.face X A) y =
      ∑ i, A.indicator (fun i => R.slope i y * len C (X i)) i := by
  classical
  have ha := face_reg hr v b A
  let g : Test J →ₗ[ℝ] ℝ := ∑ i ∈ A.toFinset, len C (X i) • R.slope i
  have h (x) : R.b.deg (Sb.face X A) (probeB x) = g (probeB x) := by
    have := face hr v A x
    rw [b.on _ _ ha,EReal.coe_eq_coe_iff] at this
    simpa [g] using this
  rw [← R.b.deg_sym ha, ← b.only _ ha, eqB _ _ h]
  have e : A.toFinset = Finset.univ.filter (· ∈ A) := by ext; simp
  simp [g,v.only,v.sees,mul_comm]
  rw [e,Finset.sum_filter]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
private lemma semi (j : σ) (u) (hu : u ≤ Sb.face X {j}) (hv : R.b.reg u)
    (y) (hy : y ∈ tests J) :
    R.b.deg u y ≤ R.slope j y * rk u := by
  let g : Test J →ₗ[ℝ] ℝ := rk u • R.slope j
  have h (x) : R.b.deg u (probeB x) ≤ g (probeB x) := by
    have hu' : u ≤ r.sheet.sector j := by rw [hr.sheet_sector]; exact hu
    have := v.semi x j u hu'
    rw [b.on _ _ hv,EReal.coe_le_coe_iff] at this
    simpa [g] using this
  rw [← R.b.deg_sym hv, ← b.only _ hv]
  refine (MirrorData.le_test _ _ h hy).trans_eq ?_
  simp [g,v.only,v.sees,mul_comm]

end Sectors

namespace Ready

open CategoryTheory.Langlands

variable [TensorExact C]
variable (h : H.Ready i) (hr : r.Valid) (v : R.Valid)
include h hr v

theorem regular
    (j : Joined H.a R.b R.D (coeff M) (H.e R)) :
    (H.core R).Regular (coeff M) where
  closed := j.closed
  ax := j.ax
  sectors := {
    reg := fun A => ⟨h.sectors.reg A,face_reg hr v (h.block v hr) A⟩
    value A y := by
      change H.a.deg _ y + R.b.deg _ y = _
      rw [h.sectors.value,face_val hr v (h.block v hr),← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ A <;> simp [hi,core,Lift.sign,total,add_mul]
  }
  semi := by
    intro i u hu hv y hy
    change H.a.deg _ y + R.b.deg _ y ≤ (H.slope i y + R.slope i y) * rk u
    rw [add_mul]
    exact add_le_add (h.semi i u hu hv.1 y hy)
      (Shuttle.semi hr v (h.block v hr) i u hu hv.2 y hy)
  e_eq := rfl

theorem pairing [Nonempty w.pos] [Abel N] [Measured N] (L : S.Laws) :
    Pairing H.a R.b R.D (coeff M) (H.e R) where
  toBlockB := h.block v hr
  coeff := h.ax.coeff
  sym := Lift.sees_due _ (h.total_sym v)
  onlyA := h.onlyA
  closedA := h.closed
  pureA := ⟨_,_,h.ax,rfl,fun x _ y _ => (h.pure v x y).le⟩
  mixed x hx D md y := by
    have l2 : D.hn.L2 := md.warm_iff.mp ⟨md.goodRaw,h.ax.finite _ (interior_subset hx)⟩
    have me : H.a.d x = fun u => M.eval (r.sheet.g u) (H.ξ x) := funext fun u => h.price u x
    rw [me,h.reg] at md
    rw [h.mixed v hr]
    have pd := h.pd hx
    exact Sheet.Buffered.compat L hr.sheet pd md l2 (v.buffered _ _ pd)
