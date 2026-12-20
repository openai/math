/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.HX.Leak
public import OAI.NumberTheory.RankCircuits.Cash.Field

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX

open NSA Obj

set_option synthInstance.maxSize 4096
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y : C.Obj}

namespace Sizes

attribute [scoped cash_rule rhs] Sub.leak_nonneg Sub.dim_nonneg Obj.dim_nonneg
attribute [scoped cash_rule lhs] Sub.dim_le Sub.leak_le_dim
attribute [scoped trop_trigger Sub.leak] Sub.leak_nonneg Sub.leak_le_dim
attribute [scoped trop_trigger Sub.dim] Sub.dim_nonneg Sub.dim_le
attribute [scoped trop_trigger Obj.dim] Obj.dim_nonneg

end Sizes

open scoped Sizes

namespace Obj.Sub

/-- Symmetric distance. -/
def delta (U V : X.Sub) : G.R := U.leak V + V.leak U

@[legal] theorem legal_delta : Legal (@delta G _ C) := by unfold delta; legal

variable (U V W : X.Sub)

theorem delta_comm : U.delta V = V.delta U := add_comm ..

theorem delta_nonneg : 0 ≤ U.delta V := by cash unfold [delta]

@[simp] theorem delta_self : U.delta U = 0 := by simp [delta]
@[simp] theorem delta_bot : U.delta ⊥ = U.dim := by simp [delta]
@[simp] theorem bot_delta : (⊥ : X.Sub).delta U = U.dim := by simp [delta]

theorem leak_le_delta : U.leak V ≤ U.delta V := by cash unfold [delta]

theorem delta_eq : U.delta V = (U ⊔ V).dim - (U ⊓ V).dim := by
  rw [delta, leak_eq, leak, inf_comm V]
  abel

theorem delta_le_dim : U.delta V ≤ X.dim := by rw [delta_eq]; cash

theorem delta_triangle : U.delta W ≤ U.delta V + V.delta W := by
  cash [U.leak_triangle V W, W.leak_triangle V U] unfold [delta]

@[simp] theorem delta_eq_zero : U.delta V = 0 ↔ U = V := by
  rw [delta, add_eq_zero_iff_of_nonneg (leak_nonneg ..) (leak_nonneg ..),
    leak_eq_zero, leak_eq_zero]
  exact le_antisymm_iff.symm

end Obj.Sub

namespace Sizes

attribute [scoped cash_rule rhs] Sub.delta_nonneg
attribute [scoped cash_rule lhs] Sub.delta_le_dim
attribute [scoped trop_trigger Sub.delta] Sub.delta_nonneg Sub.delta_le_dim

end Sizes

namespace Hom
variable (f : X ⟶ₕ Y) (U U' : X.Sub) (V V' : Y.Sub)

/-- Kernel-side cut. -/
def stop (U : X.Sub) (V : Y.Sub) : X.Sub := U ⊓ f.preimage V
/-- Image-side cut. -/
def pass (U : X.Sub) (V : Y.Sub) : Y.Sub := f.image U ⊔ V

@[legal] theorem legal_stop : Legal (@stop G _ C) := by unfold stop; legal
@[legal] theorem legal_pass : Legal (@pass G _ C) := by unfold pass; legal

theorem dim_stop_pass : (f.stop U V).dim + (f.pass U V).dim = U.dim + V.dim := by
  have e := f.leak_image U V
  rw [Sub.leak_eq, Sub.leak] at e
  cash unfold [stop, pass]

theorem stop_mono {U U' : X.Sub} {V V' : Y.Sub} (h : U ≤ U') (k : V ≤ V') :
    f.stop U V ≤ f.stop U' V' :=
  inf_le_inf h (f.preimage_mono k)

theorem pass_mono {U U' : X.Sub} {V V' : Y.Sub} (h : U ≤ U') (k : V ≤ V') :
    f.pass U V ≤ f.pass U' V' :=
  sup_le_sup (f.image_mono h) k

theorem leak_stop_pass :
    (f.stop U V).leak (f.stop U' V') + (f.pass U V).leak (f.pass U' V') ≤
      U.leak U' + V.leak V' := by
  have h : f.stop (U ⊓ U') (V ⊓ V') ≤ f.stop U V ⊓ f.stop U' V' :=
    le_inf (f.stop_mono inf_le_left inf_le_left) (f.stop_mono inf_le_right inf_le_right)
  have k : f.pass (U ⊓ U') (V ⊓ V') ≤ f.pass U V ⊓ f.pass U' V' :=
    le_inf (f.pass_mono inf_le_left inf_le_left) (f.pass_mono inf_le_right inf_le_right)
  cash [Sub.dim_mono h, Sub.dim_mono k, f.dim_stop_pass (U ⊓ U') (V ⊓ V'),
    f.dim_stop_pass U V] unfold [Sub.leak]

theorem delta_stop_pass :
    (f.stop U V).delta (f.stop U' V') + (f.pass U V).delta (f.pass U' V') ≤
      U.delta U' + V.delta V' := by
  cash [f.leak_stop_pass U U' V V', f.leak_stop_pass U' U V' V] unfold [Sub.delta]

theorem stop_le : f.stop U V ≤ U := inf_le_left
theorem le_pass : V ≤ f.pass U V := le_sup_right
theorem image_stop : f.image (f.stop U V) ≤ V := image_le.mpr inf_le_right
theorem image_le_pass : f.image U ≤ f.pass U V := le_sup_left

@[simp] theorem mem_stop {U : X.Sub} {V : Y.Sub} {s : Obs G} {x : X.El s} :
    x ∈ₕ f.stop U V ↔ x ∈ₕ U ∧ f x ∈ₕ V := by simp [stop]

@[simp] theorem stop_bot : f.stop U ⊥ = U ⊓ f.ker := by simp [stop]
@[simp] theorem pass_bot : f.pass U ⊥ = f.image U := by simp [pass]

@[simp] theorem id_stop : (id X).stop U U' = U ⊓ U' := by ext; simp
@[simp] theorem id_pass : (id X).pass U U' = U ⊔ U' := by
  have h : (id X).image U = U := by ext; simp [hx_mem]
  rw [pass,h]

theorem delta_image_le : (f.image U).delta (f.image U') ≤ U.delta U' :=
  add_le_add (f.leak_image_le ..) (f.leak_image_le ..)

theorem Injective.delta_image {f : X ⟶ₕ Y} (h : f.Injective) :
    (f.image U).delta (f.image U') = U.delta U' := by simp [Sub.delta, h.leak_image]

end Hom
end OAI.NumberTheory.RankCircuits.HX
