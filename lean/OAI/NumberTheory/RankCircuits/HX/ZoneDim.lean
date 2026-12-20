/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Zone
import Mathlib.Tactic.Linarith
public import Mathlib.Order.ModularLattice

/-!
# Detection, dimensions and rank-nullity for zones
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {A B D : kx.Wire}

namespace Zone

variable {U V : C.Zone A}

/-- Directed leak: cost to further restrict U to be in V. -/
def leak (U V : C.Zone A) : G.R := U.dim - (U ⊓ V).dim

@[legal] theorem legal_leak : Legal (@leak G kx C) := by unfold leak; legal

theorem leAt_iff_vanish : U ⊆[s] V ↔ s.Vanish (U.leak V) := by
  have h : U ⊓ V ≤ U := inf_le_left
  refine Iff.trans ?_ (C.detect s _ _ (by intro x hx; exact h hx))
  constructor
  · intro g x hx
    exact mem_inf.mpr ⟨hx,g hx⟩
  · intro g x hx
    exact (mem_inf.mp (g hx)).2

@[simp] theorem leak_eq_zero : U.leak V = 0 ↔ U ≤ V := by
  rw [← vanish_top, ← leAt_iff_vanish, leAt_top]

theorem dim_mono (h : U ≤ V) : U.dim ≤ V.dim :=
  C.length_mono _ _ (by intro x hx; exact h hx)

theorem eq_of_le_of_dim_ge (h : U ≤ V) (d : V.dim ≤ U.dim) : U = V :=
  le_antisymm h (leak_eq_zero.mp (by
    rw [leak,inf_eq_right.mpr h, sub_eq_zero]
    exact le_antisymm d (dim_mono h)))

theorem leak_nonneg (U V : C.Zone A) : 0 ≤ U.leak V :=
  sub_nonneg.mpr (dim_mono inf_le_left)

theorem dim_ker_add_image (U : C.Zone A) (f : kx.Arr A B) :
    (U.ker f).dim + (U.image f).dim = U.dim :=
  C.rank_length ..

@[simp] theorem image_bot (f : kx.Arr A B) : (⊥ : C.Zone A).image f = ⊥ := by
  ext
  simp [hx_mem,eq_comm]

@[simp] theorem ker_bot (f : kx.Arr A B) : (⊥ : C.Zone A).ker f = ⊥ := by
  ext
  simp +contextual

@[simp] theorem dim_bot : (⊥ : C.Zone A).dim = 0 := by
  simpa using dim_ker_add_image (⊥ : C.Zone A) (Knobs.id _)

theorem dim_nonneg (U : C.Zone A) : 0 ≤ U.dim :=
  dim_bot ▸ dim_mono (bot_le (a := U))

@[simp] theorem dim_eq_zero : U.dim = 0 ↔ U = ⊥ :=
  ⟨fun h => (eq_of_le_of_dim_ge bot_le (by rw [dim_bot,h])).symm,
    by rintro rfl; exact dim_bot⟩

theorem dim_image_le (U : C.Zone A) (f : kx.Arr A B) : (U.image f).dim ≤ U.dim :=
  (le_add_of_nonneg_left (dim_nonneg _)).trans_eq (dim_ker_add_image U f)

theorem image_le_iff {f : kx.Arr A B} {V : C.Zone B} :
    U.image f ≤ V ↔ ∀ ⦃x : C.Pin ⊤ A⦄, x ∈ₕ U → C.act f x ∈ₕ V := by
  simp [le_iff,hx_mem]

theorem act_mem_image {x : C.Pin s A} (f : kx.Arr A B) (hx : x ∈ₕ U) :
    C.act f x ∈ₕ U.image f := mem_image.mpr ⟨_,hx,rfl⟩

theorem image_mono (f : kx.Arr A B) (h : U ≤ V) : U.image f ≤ V.image f :=
  image_le_iff.mpr fun _ hx => act_mem_image f (h hx)

/-- Dimension is preserved by monomorphisms on U, checked by kernel. -/
theorem dim_image_of_inj {f : kx.Arr A B}
    (h : ∀ ⦃x : C.Pin ⊤ A⦄, x ∈ₕ U → C.act f x = 0 → x = 0) :
    (U.image f).dim = U.dim := by
  have g : U.ker f = ⊥ := by
    apply le_antisymm _ bot_le
    rw [le_iff]
    simpa using h
  simpa [g] using dim_ker_add_image U f

theorem dim_eq_of_image (V : C.Zone B) (f : kx.Arr A B)
    (he : U.image f = V)
    (hinj : ∀ ⦃x : C.Pin ⊤ A⦄, x ∈ₕ U → C.act f x = 0 → x = 0) :
    U.dim = V.dim := by rw [← he, dim_image_of_inj hinj]

@[simp] theorem exists_mem (U : C.Zone A) : ∃ x : C.Pin s A, x ∈ₕ U := ⟨0,U.zero_mem⟩

@[simp] theorem prod_image_fst (U : C.Zone A) (V : C.Zone B) :
    (U.prod V).image (Knobs.fst ..) = U := by
  ext
  simp [hx_mem, Pin.exists_pair]

@[simp] theorem prod_image_snd (U : C.Zone A) (V : C.Zone B) :
    (U.prod V).image (Knobs.snd ..) = V := by
  ext
  simp [hx_mem, Pin.exists_pair]

@[simp] theorem dim_prod (U : C.Zone A) (V : C.Zone B) :
    (U.prod V).dim = U.dim + V.dim := by
  rw [← dim_ker_add_image _ (Knobs.snd ..), prod_image_snd, add_left_inj]
  apply dim_eq_of_image _ (Knobs.fst ..)
  · ext
    simp [hx_mem, Pin.exists_pair]
  · simp +contextual [Pin.forall_pair]

theorem dim_inf_add_sup (U V : C.Zone A) :
    (U ⊓ V).dim + (U ⊔ V).dim = U.dim + V.dim := by
  rw [← dim_prod U V, ← dim_ker_add_image (U.prod V) (Knobs.add _)]
  change _ = _ + (U ⊔ V).dim
  rw [add_left_inj]
  symm
  apply dim_eq_of_image _ (Knobs.fst ..)
  · ext
    simp [hx_mem, Pin.exists_pair, ← neg_eq_iff_add_eq_zero]
  · simp +contextual [Pin.forall_pair]
    rintro _ y _ _ h rfl; simpa using h

theorem leak_eq (U V : C.Zone A) : U.leak V = (U ⊔ V).dim - V.dim := by
  unfold leak
  linarith [dim_inf_add_sup U V]

instance : IsModularLattice (C.Zone A) where
  sup_inf_le_assoc_of_le := by
    intro U V W h s a ha
    obtain ⟨z,g⟩ := mem_inf.mp ha
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp z
    exact mem_sup.mpr ⟨_, hx, _, mem_inf.mpr ⟨hy, by simpa using W.sub_mem g (h hx)⟩, rfl⟩

/-- Loss when cutting down by an equation. -/
theorem dim_whereIn (U : C.Zone A) (f : kx.Arr A B) (V : C.Zone B) :
    (U.whereIn f V).dim = U.dim - (U.image f).leak V := by
  have im : (U.whereIn f V).image f = U.image f ⊓ V := by
    ext
    simp [hx_mem]
    constructor
    · rintro ⟨x,⟨h,k⟩,rfl⟩
      exact ⟨⟨x,h,rfl⟩,k⟩
    · rintro ⟨⟨x,h,rfl⟩,k⟩
      exact ⟨x,⟨h,k⟩,rfl⟩
  have ker : (U.whereIn f V).ker f = U.ker f := by
    ext
    simp +contextual
  rw [← dim_ker_add_image _ f, im, ker]
  unfold leak
  linarith [dim_ker_add_image U f]

end Zone
end OAI.NumberTheory.RankCircuits.HX
