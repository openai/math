module
public import OAI.NumberTheory.ShaFiniteness.Initial.Fits
public import OAI.NumberTheory.ShaFiniteness.Initial.BundleStripe
public import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Mask
public import OAI.NumberTheory.ShaFiniteness.Initial.Plans
public import OAI.NumberTheory.ShaFiniteness.Initial.Warm

/-!
# Real width pole of the row
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)

namespace Play

variable (u : Play)

private theorem proj_ok (σ : u.d.Br) :
    u.z.OkB (u.sendB (u.d.proj {σ})) :=
  u.sendB_ok (fun τ => ((u.d.good_proj _) τ).integral)

private theorem proj_ht (σ : u.d.Br) :
    u.z.htB (u.sendB (u.d.proj {σ})) ≤ 0 := by
  -- standard supremum-attainment step, as in Setup.sendB_ht
  obtain ⟨τ,e⟩ : ∃ τ, u.params.htB (u.sendB (u.d.proj {σ})) =
      u.params.ht (u.sendB (u.d.proj {σ}) τ) := by
    standardize
    exact exists_eq_ciSup_of_finite.imp fun _ r => congrArg (· / _) r.symm
  obtain ⟨τ,rfl⟩ := u.br_surj τ
  change u.params.htB _ ≤ _
  classical
  rw [e,u.sendB_apply,Script.proj_apply]
  split <;> simp

theorem stripe_pole (p : u.Paid) (s : Stamp) (h : u.z.Dyad (lip s))
    (w : ℝ) {n} (σ : Fin (n+1) → u.d.Br) :
    ((u.z.slot (lip s) (std w) .sep).rack n).pole (u.z.slot (lip s) (std w) .sep)
      (SaleRow.stripe (fun i => u.playX (lip s) (u.d.proj {σ i}))) ≤ₐ[2]
        u.z.G.ofReal (ceiling u.κ s) := by
  unfold playX
  have app : 1 ≼ₐ[u.z.G.v] (lip s).mu := by
    rw [lip_mu]
    have eq : (std s.width : ℝˢ) * std (s.width⁻¹) = 1 := by
      standardize; exact mul_inv_cancel₀ s.width_pos.ne'
    trop
  have row := u.z.slot_row (x := std w) (p n) (u.lip_mod s) h app
    u.z.worn_sep u.z.worn_sep _ (fun i => u.proj_ok (σ i)) (fun i => u.proj_ht (σ i))
    (fun i => Station.OkB.route_sep (u.proj_ok (σ i)) _)
  rtrop only [row.pole,u.tax_le s]

end Play

namespace Tile
variable {u : Port} {s : Stamp} (t : Tile u s)

theorem fee_row (p : u.Paid) (h : u.z.Dyad (lip s)) (w : ℝ) :
    (WC.Bundle.pi fun _ : u.d.Br => t.sep w).Fee (t.sep w)
      (∑ σ, (t.act (u.d.proj {σ})).comp (Stage.Obj.eval (fun _ => t.obj) σ))
      (ceiling u.κ s) := by
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := u.d.Br)).ne'
  let e := Fintype.equivFinOfCardEq he
  refine Port.fee_blocks (t.sepLink w) (t.sepLink w) _
    (u.stripe_pole p s h w e.symm) (fun σ => t.act (u.d.proj {σ})) (fun σ => ?_)
  obtain ⟨j,rfl⟩ := e.symm.surjective σ
  exact ⟨j,rfl⟩

end OAI.NumberTheory.ShaFiniteness.Init.Tile
