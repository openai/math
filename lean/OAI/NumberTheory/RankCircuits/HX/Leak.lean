/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Quotient

/-!
# Leak estimates

Directed distance "leak" is the dimension cost to further restrict
to another subspace. Contraction estimates for lattice and image /
preimage. Also a flexible `leak_le` comparison lemma.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {A B D : kx.Wire}

namespace Zone

variable {U V W : C.Zone A}

@[simp] theorem bot_leak (U : C.Zone A) : (⊥ : C.Zone A).leak U = 0 := by simp
@[simp] theorem leak_bot (U : C.Zone A) : U.leak ⊥ = U.dim := by simp [leak]
@[simp] theorem leak_self (U : C.Zone A) : U.leak U = 0 := by simp

theorem leak_mono_left (h : U ≤ V) (W : C.Zone A) : U.leak W ≤ V.leak W := by
  rw [leak_eq, leak_eq]
  exact sub_le_sub (dim_mono (sup_le_sup h le_rfl)) le_rfl

theorem leak_anti_right (U : C.Zone A) (h : V ≤ W) : U.leak W ≤ U.leak V :=
  sub_le_sub le_rfl (dim_mono (inf_le_inf le_rfl h))

theorem leak_le_dim (U V : C.Zone A) : U.leak V ≤ U.dim := by
  simpa using leak_anti_right U (bot_le (a := V))

theorem dim_le_add_leak (U V : C.Zone A) : U.dim ≤ V.dim + U.leak V := by
  rw [leak_eq, add_sub_cancel]
  exact dim_mono le_sup_left

theorem leak_inf (U V W : C.Zone A) :
    U.leak (V ⊓ W) = U.leak V + (U ⊓ V).leak W := by
  simp [leak, ← inf_assoc]

theorem sup_leak (U V W : C.Zone A) :
    (U ⊔ V).leak W = U.leak (V ⊔ W) + V.leak W := by
  rw [leak_eq, leak_eq, leak_eq, sup_assoc]
  abel

theorem leak_triangle (U V W : C.Zone A) :
    U.leak W ≤ U.leak V + V.leak W := by
  calc
    _ ≤ U.leak (V ⊓ W) := leak_anti_right U inf_le_right
    _ ≤ _ := by rw [leak_inf]; exact add_le_add le_rfl (leak_mono_left inf_le_right _)

theorem leak_inf_le (U V W Z : C.Zone A) :
    (U ⊓ V).leak (W ⊓ Z) ≤ U.leak W + V.leak Z := by
  rw [leak_inf]
  exact add_le_add (leak_mono_left inf_le_left _)
    (leak_mono_left (inf_le_left.trans inf_le_right) _)

theorem leak_sup_le (U V W Z : C.Zone A) :
    (U ⊔ V).leak (W ⊔ Z) ≤ U.leak W + V.leak Z := by
  rw [sup_leak]
  exact add_le_add (leak_anti_right _ (le_sup_left.trans le_sup_right))
    (leak_anti_right _ le_sup_right)

theorem leak_prod (U : C.Zone A) (V : C.Zone B) (W : C.Zone A) (Z : C.Zone B) :
    (U.prod V).leak (W.prod Z) = U.leak W + V.leak Z := by
  unfold leak
  have e : U.prod V ⊓ W.prod Z = (U ⊓ W).prod (V ⊓ Z) := by
    ext
    simp [and_assoc,and_left_comm]
  rw [e,dim_prod,dim_prod]
  abel

/-- To bound an output leak (from U to V) by a budget leak (from
P to Q), give a test space `R` and maps to each side. The output-side
map needs to cover U. The budget-side map should land in P. Finally,
on R, success on the budget side implies success on the output side. -/
theorem leak_le {P Q : C.Zone B}
    (R : C.Zone D) (f : kx.Arr D A) (g : kx.Arr D B)
    (cover : U ≤ R.image f) (maps : R.image g ≤ P)
    (wins : ∀ x : C.Pin ⊤ D, x ∈ₕ R → C.act g x ∈ₕ Q → C.act f x ∈ₕ V) :
    U.leak V ≤ P.leak Q := by
  refine (leak_mono_left cover V).trans (le_trans ?_ (leak_mono_left maps Q))
  have h : R.whereIn g Q ≤ R.whereIn f V := by
    rw [le_iff]
    simp only [mem_whereIn]
    exact fun x hx => ⟨hx.1,wins x hx.1 hx.2⟩
  have := dim_mono h
  rw [dim_whereIn,dim_whereIn] at this
  linarith

theorem leak_image_le (U V : C.Zone A) (f : kx.Arr A B) :
    (U.image f).leak (V.image f) ≤ U.leak V := by
  apply leak_le U f (Knobs.id _) le_rfl
  · simp [image_le_iff]
  · intro x _
    rw [act_id]
    exact act_mem_image f

end Zone

namespace Obj.Sub
variable {X Y Z : C.Obj} {U V W : X.Sub}

@[simp] theorem leak_top (U : X.Sub) : U.leak ⊤ = 0 := by simp
@[simp] theorem top_leak (U : X.Sub) :
    (⊤ : X.Sub).leak U = X.dim - U.dim := by simp [leak]

@[simp] theorem bot_leak (U : X.Sub) : (⊥ : X.Sub).leak U = 0 := by simp
@[simp] theorem leak_bot (U : X.Sub) : U.leak ⊥ = U.dim := by simp [leak]
@[simp] theorem leak_self (U : X.Sub) : U.leak U = 0 := by simp

theorem leak_mono_left (h : U ≤ V) (W : X.Sub) : U.leak W ≤ V.leak W := by
  simpa only [leak_zone] using
    Zone.leak_mono_left (zone_le.mpr h) W.zone

theorem leak_anti_right (U : X.Sub) (h : V ≤ W) : U.leak W ≤ U.leak V := by
  simpa only [leak_zone] using
    Zone.leak_anti_right U.zone (zone_le.mpr h)

theorem leak_le_dim (U V : X.Sub) : U.leak V ≤ U.dim := by
  simpa using leak_anti_right U (bot_le (a := V))

theorem dim_le_add_leak (U V : X.Sub) : U.dim ≤ V.dim + U.leak V := by
  rw [leak_eq, add_sub_cancel]
  exact dim_mono le_sup_left

theorem leak_inf (U V W : X.Sub) :
    U.leak (V ⊓ W) = U.leak V + (U ⊓ V).leak W := by
  simpa only [← zone_inf, leak_zone] using
    Zone.leak_inf U.zone V.zone W.zone

theorem sup_leak (U V W : X.Sub) :
    (U ⊔ V).leak W = U.leak (V ⊔ W) + V.leak W := by
  simpa only [← zone_sup, leak_zone] using
    Zone.sup_leak U.zone V.zone W.zone

theorem leak_triangle (U V W : X.Sub) :
    U.leak W ≤ U.leak V + V.leak W := by
  simpa only [leak_zone] using
    Zone.leak_triangle U.zone V.zone W.zone

theorem leak_inf_le (U V W Z : X.Sub) :
    (U ⊓ V).leak (W ⊓ Z) ≤ U.leak W + V.leak Z := by
  simpa only [← zone_inf, leak_zone] using
    Zone.leak_inf_le U.zone V.zone W.zone Z.zone

theorem leak_sup_le (U V W Z : X.Sub) :
    (U ⊔ V).leak (W ⊔ Z) ≤ U.leak W + V.leak Z := by
  simpa only [← zone_sup, leak_zone] using
    Zone.leak_sup_le U.zone V.zone W.zone Z.zone

theorem leak_prod (U : X.Sub) (V : Y.Sub) (W : X.Sub) (Z : Y.Sub) :
    (U.prod V).leak (W.prod Z) = U.leak W + V.leak Z := by
  rw [← leak_zone, ← leak_zone U, ← leak_zone V]
  exact Zone.leak_prod U.zone V.zone W.zone Z.zone

/-- Output leak is bounded by budget leak. See also `Zone.leak_le`. -/
theorem leak_le {P Q : Y.Sub} (R : Z.Sub) (f : Z ⟶ₕ X) (g : Z ⟶ₕ Y)
    (cover : U ≤ f.image R) (maps : g.image R ≤ P)
    (wins : ∀ x : Z.El ⊤, x ∈ₕ R → g x ∈ₕ Q → f x ∈ₕ V) :
    U.leak V ≤ P.leak Q := by
  refine (leak_mono_left cover V).trans (le_trans ?_ (leak_mono_left maps Q))
  rw [Hom.leak_image,Hom.leak_image]
  exact sub_le_sub le_rfl (dim_mono (le_iff.mpr (by
    simp only [mem_inf,Hom.mem_preimage]
    exact fun x hx => ⟨hx.1,wins x hx.1 hx.2⟩)))

/-- Contraction through any fixed relation. -/
theorem leak_relImage_le (R : (X ×ₕ Y).Sub) (U V : X.Sub) :
    (R.relImage U).leak (R.relImage V) ≤ U.leak V := by
  apply leak_le (R ⊓ U.prod ⊤) (Hom.snd ..) (Hom.fst ..)
  · rw [le_iff]
    intro y hy
    obtain ⟨x,hx,g⟩ := mem_relImage.mp hy
    exact Hom.mem_image.mpr ⟨x.pair y, by simp [hx,g], by simp⟩
  · simp [Hom.image_le_iff]
  · simp
    exact fun z hz _ g => mem_relImage.mpr ⟨_,g,by simpa⟩

end Obj.Sub

namespace Hom
open Obj
variable {X Y : C.Obj} (f : X ⟶ₕ Y)

theorem leak_image_le (U V : X.Sub) :
    (f.image U).leak (f.image V) ≤ U.leak V :=
  Sub.leak_relImage_le ..

theorem leak_preimage_le (U V : Y.Sub) :
    (f.preimage U).leak (f.preimage V) ≤ U.leak V := by
  rw [← leak_image,image_preimage]
  exact Sub.leak_mono_left inf_le_right _

theorem Injective.leak_image {f : X ⟶ₕ Y} (h : f.Injective) (U V : X.Sub) :
    (f.image U).leak (f.image V) = U.leak V := by rw [Hom.leak_image,h.preimage_image]

theorem Surjective.leak_preimage {f : X ⟶ₕ Y} (h : f.Surjective) (U V : Y.Sub) :
    (f.preimage U).leak (f.preimage V) = U.leak V := by
  rw [← Hom.leak_image,h.image_preimage]

end Hom
end OAI.NumberTheory.RankCircuits.HX
