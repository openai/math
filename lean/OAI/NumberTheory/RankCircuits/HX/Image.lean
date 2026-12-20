/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Hom

/-!
# Images and kernels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {X Y Z : C.Obj}

open Obj

namespace Hom

def image (f : X ⟶ₕ Y) (U : X.Sub) : Y.Sub := f.graph.relImage U
def preimage (f : X ⟶ₕ Y) (V : Y.Sub) : X.Sub := f.graph.relPreimage V
def ker (f : X ⟶ₕ Y) : X.Sub := f.preimage ⊥
def range (f : X ⟶ₕ Y) : Y.Sub := f.image ⊤
def rank (f : X ⟶ₕ Y) : G.R := f.range.dim

@[legal] theorem legal_image : Legal (@image G kx C) := by unfold image; legal
@[legal] theorem legal_preimage : Legal (@preimage G kx C) := by unfold preimage; legal
@[legal] theorem legal_ker : Legal (@ker G kx C) := by unfold ker; legal
@[legal] theorem legal_range : Legal (@range G kx C) := by unfold range; legal
@[legal] theorem legal_rank : Legal (@rank G kx C) := by unfold rank; legal

variable {f : X ⟶ₕ Y} {U U' : X.Sub} {V V' : Y.Sub} {x : X.El s} {y : Y.El s}

@[hx_mem] theorem mem_image : y ∈ₕ f.image U ↔ ∃ x ∈ₕ U, f x = y := by
  simp [image,hx_mem]

@[simp] theorem mem_preimage : x ∈ₕ f.preimage V ↔ f x ∈ₕ V := by
  simp [preimage,hx_mem]

@[simp] theorem mem_ker : x ∈ₕ f.ker ↔ f x = 0 := by simp [ker]

@[hx_mem] theorem mem_range : y ∈ₕ f.range ↔ ∃ x, f x = y := by simp [range,hx_mem]

theorem mem_image_of_mem (f : X ⟶ₕ Y) (hx : x ∈ₕ U) : f x ∈ₕ f.image U :=
  mem_image.mpr ⟨x,hx,rfl⟩

@[simp] theorem apply_mem_range (f : X ⟶ₕ Y) (x : X.El s) : f x ∈ₕ f.range :=
  mem_range.mpr ⟨x,rfl⟩

theorem image_leAt : f.image U ⊆[s] V ↔ U ⊆[s] f.preimage V := by
  simp [Sub.leAt_iff, hx_mem]

theorem image_le : f.image U ≤ V ↔ U ≤ f.preimage V := by
  rw [← leAt_top, image_leAt,leAt_top]

theorem image_le_iff :
    f.image U ≤ V ↔ ∀ ⦃x : X.El ⊤⦄, x ∈ₕ U → f x ∈ₕ V := by
  simp [hx_mem, Sub.le_iff]

theorem map_mem (h : f.image U ≤ V) (hx : x ∈ₕ U) : f x ∈ₕ V :=
  h (f.mem_image_of_mem hx)

variable (f)

theorem gc : GaloisConnection f.image f.preimage := fun _ _ => image_le

theorem image_mono (h : U ≤ U') : f.image U ≤ f.image U' := f.gc.monotone_l h
theorem preimage_mono (h : V ≤ V') : f.preimage V ≤ f.preimage V' := f.gc.monotone_u h

@[simp] theorem image_bot : f.image ⊥ = ⊥ := f.gc.l_bot
@[simp] theorem preimage_top : f.preimage ⊤ = ⊤ := f.gc.u_top
@[simp] theorem image_top : f.image ⊤ = f.range := rfl
@[simp] theorem preimage_bot : f.preimage ⊥ = f.ker := rfl

theorem image_sup (U U' : X.Sub) :
    f.image (U ⊔ U') = f.image U ⊔ f.image U' := f.gc.l_sup

theorem preimage_inf (V V' : Y.Sub) :
    f.preimage (V ⊓ V') = f.preimage V ⊓ f.preimage V' := f.gc.u_inf

theorem image_inf_preimage (U : X.Sub) (V : Y.Sub) :
    f.image (U ⊓ f.preimage V) = f.image U ⊓ V := by
  ext
  simp [hx_mem]
  constructor
  · rintro ⟨x,⟨h,k⟩,rfl⟩
    exact ⟨⟨x,h,rfl⟩,k⟩
  · rintro ⟨⟨x,h,rfl⟩,k⟩
    exact ⟨x,⟨h,k⟩,rfl⟩

theorem preimage_sup_image (V : Y.Sub) (U : X.Sub) :
    f.preimage (V ⊔ f.image U) = f.preimage V ⊔ U := by
  ext x
  simp [hx_mem]
  constructor
  · rintro ⟨y,h,z,k,e⟩
    refine ⟨x-z, ?_, z,k,sub_add_cancel ..⟩
    rwa [apply_sub, ← e, add_sub_cancel_right]
  · rintro ⟨x₁,h,x₂,k,rfl⟩
    exact ⟨_,h,x₂,k,by simp⟩

theorem image_preimage (V : Y.Sub) : f.image (f.preimage V) = f.range ⊓ V := by
  simpa using f.image_inf_preimage ⊤ V

theorem preimage_image (U : X.Sub) : f.preimage (f.image U) = f.ker ⊔ U := by
  simpa using f.preimage_sup_image ⊥ U

theorem ker_le_preimage (V : Y.Sub) : f.ker ≤ f.preimage V :=
  f.preimage_mono bot_le

theorem image_le_range (U : X.Sub) : f.image U ≤ f.range := f.image_mono le_top

theorem image_comp (g : Y ⟶ₕ Z) (f : X ⟶ₕ Y) (U : X.Sub) :
    (g.comp f).image U = g.image (f.image U) := by
  ext
  simp [hx_mem]

theorem preimage_comp (g : Y ⟶ₕ Z) (f : X ⟶ₕ Y) (W : Z.Sub) :
    (g.comp f).preimage W = f.preimage (g.preimage W) := by ext; simp

/-- Rank-nullity on every subspace. -/
theorem dim_inf_ker_add_image (U : X.Sub) :
    (U ⊓ f.ker).dim + (f.image U).dim = U.dim := by
  let R := f.graph ⊓ U.prod ⊤
  have d : R.dom = U := by ext; simp [R,hx_mem]
  have v : R.vert = ⊥ := by ext; simp [R,eq_comm]
  have k : R.ker = U ⊓ f.ker := by ext; simp [R,and_comm]
  change _ + R.range.dim = _
  rw [← k,R.dim_ker_add_range,← R.dim_vert_add_dom,d,v,Sub.dim_bot,zero_add]

theorem dim_ker_add_range :
    f.ker.dim + f.range.dim = X.dim := by
  simpa using f.dim_inf_ker_add_image ⊤

theorem dim_image_le (U : X.Sub) : (f.image U).dim ≤ U.dim :=
  (le_add_of_nonneg_left (Sub.dim_nonneg _)).trans_eq (f.dim_inf_ker_add_image U)

/-- The quantitative image/preimage adjunction. -/
theorem leak_image (U : X.Sub) (V : Y.Sub) :
    (f.image U).leak V = U.leak (f.preimage V) := by
  have h := f.dim_inf_ker_add_image (U ⊓ f.preimage V)
  rw [inf_assoc,inf_eq_right.mpr (f.ker_le_preimage V),image_inf_preimage] at h
  unfold Sub.leak
  linarith [f.dim_inf_ker_add_image U]

theorem dim_graph : f.graph.dim = X.dim := by
  have d : f.graph.dom = ⊤ := by ext; simp [hx_mem]
  have v : f.graph.vert = ⊥ := by ext; simp [eq_comm]
  rw [← Sub.dim_vert_add_dom,d,v,Sub.dim_bot,zero_add,Sub.dim_top]

theorem rank_le_left : f.rank ≤ X.dim := f.dim_image_le _
theorem rank_le_right : f.rank ≤ Y.dim := Sub.dim_le _
theorem rank_nonneg : 0 ≤ f.rank := Sub.dim_nonneg _

end Hom

namespace Descends
variable {f : kx.Arr X.wire Y.wire} (h : Descends X Y f)

theorem push_eq_image (U : X.Sub) : h.push U = h.hom.image U := by
  ext; simp [hx_mem,hom_apply]

theorem pull_eq_preimage (V : Y.Sub) : h.pull V = h.hom.preimage V := by
  ext; simp [hom_apply]

theorem zone_image (U : X.Sub) :
    (h.hom.image U).zone = U.zone.image f ⊔ Y.den := by rw [← push_eq_image]; rfl

theorem zone_preimage (V : Y.Sub) :
    (h.hom.preimage V).zone = X.num.whereIn f V.zone := by rw [← pull_eq_preimage]; rfl

end Descends

namespace Hom

variable {I : NSA.Obj} [Testable I] {X Y : I → C.Obj}

theorem lift_image (f : ∀ i, X i ⟶ₕ Y i) (U : ∀ i, (X i).Sub)
    (y : ∀ i, (Y i).El s) (h : ∀ i, y i ∈ₕ (f i).image (U i))
    (hX : Legal X := by legal) (hY : Legal Y := by legal)
    (hf : Legal f := by legal) (hU : Legal U := by legal) (hy : Legal y := by legal) :
    ∃ x : ∀ i, (X i).El s, Legal x ∧ ∀ i, x i ∈ₕ U i ∧ f i (x i) = y i := by
  have t := Sub.lift_dom (fun i => ((U i).prod ⊤ ⊓ (f i).graph).inv) y
    (by simpa [hx_mem] using h)
  simpa using t

theorem lift_range (f : ∀ i, X i ⟶ₕ Y i) (y : ∀ i, (Y i).El s)
    (h : ∀ i, y i ∈ₕ (f i).range)
    (hX : Legal X := by legal) (hY : Legal Y := by legal)
    (hf : Legal f := by legal) (hy : Legal y := by legal) :
    ∃ x : ∀ i, (X i).El s, Legal x ∧ ∀ i, f i (x i) = y i := by
  simpa using lift_image f (fun _ => ⊤) y h

end Hom
end OAI.NumberTheory.RankCircuits.HX
