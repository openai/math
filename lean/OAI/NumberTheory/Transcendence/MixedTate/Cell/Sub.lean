module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Free
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Ops

/-! # Objectwise subcells

Monomorphisms in the original category stay monic in the linearized one,
so if each term of a cell has a given subobject, we can make these terms
into a cell provided they are stable under the differentials.
-/

@[expose] public section
noncomputable section

open CategoryTheory FreeAbelianGroup

namespace OAI.NumberTheory.Transcendence

universe v u
variable {C : Type u} [Category.{v} C]

namespace ZArrow
variable {X Y X' Y' Z : C}

lemma cancel_of_mono {f g : (X ⟶ℤ Y)} (i : Y ⟶ Z) [Mono i] :
    comp f (of i) = comp g (of i) ↔ f = g := by
  have he : compAdd.flip (of i) = map (fun f : X ⟶ Y => f ≫ i) := by
    ext f
    rw [map_of_apply]
    exact of_comp_of _ _
  change compAdd.flip (of i) f = compAdd.flip (of i) g ↔ _
  rw [he]
  exact (FreeAbelianGroup.map_injective (fun _ _ => (cancel_mono _).mp)).eq_iff

lemma factors_of_support (i : X' ⟶ X) (j : Y' ⟶ Y) (d : X ⟶ℤ Y)
    (h : ∀ f ∈ d.support, ∃ g, g ≫ j = i ≫ f) :
    ∃ g, comp g (of j) = comp (of i) d := by
  suffices comp (of i) d ∈ (compAdd.flip (of j)).range from this
  rw [← d.sum_support, comp_sum]
  refine sum_mem (fun f hf => ?_)
  obtain ⟨g, hg⟩ := h f hf
  exact ⟨coeff f d • of g, show comp _ _ = _ by simp [hg]⟩

end ZArrow

open ZArrow

namespace Cell

structure Subcell (A : Cell C) where
  X : A.ι → C
  f : ∀ i, X i ⟶ A.X i
  mono : ∀ i, Mono (f i)
  stable : ∀ i j, ∃ g, comp g (of (f j)) = comp (of (f i)) (A.d i j)

attribute [instance] Subcell.mono

variable {A : Cell C}

namespace Subcell
variable (B : Subcell A)

def d (i j : A.ι) : B.X i ⟶ℤ B.X j := (B.stable i j).choose

lemma d_f (i j : A.ι) :
    comp (B.d i j) (of (B.f j)) = comp (of (B.f i)) (A.d i j) :=
  (B.stable i j).choose_spec

abbrev cell : Cell C where
  ι := A.ι
  deg := A.deg
  X := B.X
  d := B.d
  d_deg i j h := by
    rw [← cancel_of_mono (B.f j), d_f, A.d_deg _ _ h, comp_zero, zero_comp]
  dd i k := by
    rw [← cancel_of_mono (B.f k), sum_comp, zero_comp]
    simp_rw [ZArrow.assoc, d_f]
    simp_rw [← ZArrow.assoc, d_f, ZArrow.assoc]
    rw [← comp_sum, A.dd, comp_zero]

def incl : B.cell ⟶ A where
  f i j := comp (of (B.f i)) (delta A.X i j)
  f_deg i j h := by
    rw [delta_of_ne _ (ne_of_apply_ne _ h), comp_zero]
  comm i k := by
    change ∑ j, comp (comp (of (B.f i)) (delta A.X i j)) (A.d j k) =
      ∑ j, comp (B.d i j) (comp (of (B.f j)) (delta A.X j k))
    simp_rw [ZArrow.assoc, ← comp_sum, delta_comp, ← ZArrow.assoc, comp_delta, d_f]

@[simp]
lemma incl_f_self (i : A.ι) : B.incl.f i i = of (B.f i) := by simp [incl]

@[simp]
lemma incl_f_ne {i j : A.ι} (h : i ≠ j) : B.incl.f i j = 0 := by simp [incl, h]

@[simp]
lemma comp_incl_f {D : Cell C} (g : D ⟶ B.cell) (i j) :
    (g ≫ B.incl).f i j = comp (g.f i j) (of (B.f j)) := by
  rw [comp_f, Fintype.sum_eq_single j (fun k h => by simp [h])]
  rw [incl_f_self]

instance : Mono B.incl where
  right_cancellation g g' h := Hom.ext fun i j => by
    rw [← cancel_of_mono (B.f j), ← comp_incl_f, ← comp_incl_f, h]

lemma val_pull_incl {P : Cᵒᵖ ⥤ Cx} {n} (x : (A.coh P).E n) (i q) :
    ((pull P B.incl).f n x).val i q = (P.map (B.f i).op).f q (x.val i q) := by
  rw [val_pull, Fintype.sum_eq_single i (fun k h => by simp [Ne.symm h])]
  rw [incl_f_self, act_of]

variable {P : Cᵒᵖ ⥤ Cx}

lemma surjective_pull
    (hs : ∀ i q, Function.Surjective ((P.map (B.f i).op).f q)) (n : ℤ) :
    Function.Surjective ((pull P B.incl).f n) := by
  intro y
  let v (i : A.ι) (q : ℤ) := if A.deg i + q = n then (hs i q (y.val i q)).choose else 0
  refine ⟨⟨v, fun i q h => ite_eq_right h⟩, ?_⟩
  apply coh_ext
  intro i q
  rw [val_pull_incl]
  change (P.map (B.f i).op).f q (v i q) = _
  dsimp [v]
  split
  · exact (hs i q (y.val i q)).choose_spec
  · rename_i h
    rw [map_zero, y.supp _ _ h]

/-- To test injectivity it suffices to consider cocycles restricting to zero on the nose. -/
lemma injective_pull_H (n : ℤ)
    (hs : ∀ i q, Function.Surjective ((P.map (B.f i).op).f q))
    (h : ∀ x, (A.coh P).Cycle x → (pull P B.incl).f n x = 0 → (A.coh P).Bdry x) :
    Function.Injective ((pull P B.incl).H n) := by
  rw [Cx.Hom.H_inj_iff]
  rintro x hx ⟨y, hy⟩
  obtain ⟨z, rfl⟩ := B.surjective_pull hs _ y
  have ht := Cx.bdry_d (sub_add_cancel n 1) z
  simpa using (h _ (hx.sub ht.cycle) (by rw [map_sub, ← Cx.Hom.comm, hy, sub_self])).add ht

end Subcell

namespace Subcell

/-! ## Relative subcell splitting

If the differential of a cell lands entirely in a subcell, the relative
cell (mapping cone of inclusion) splits into shifted pairs on individual
indices, by a shear using the lifted differential.
-/


/-- The subcell contains the differential. -/
def Catches (B : Subcell A) : Prop :=
  ∀ i j, ∃ g, comp g (of (B.f j)) = A.d i j

namespace Catches
variable {B : Subcell A} (h : B.Catches)

def g (i j : A.ι) : A.X i ⟶ℤ B.X j :=
  (h i j).choose

@[simp] lemma g_f (i j : A.ι) :
    comp (h.g i j) (of (B.f j)) = A.d i j :=
  (h i j).choose_spec

lemma g_deg (i j : A.ι) (hne : A.deg i ≠ A.deg j + 1) : h.g i j = 0 := by
  rw [← cancel_of_mono (B.f j), g_f, zero_comp, A.d_deg _ _ hne]

@[simp] lemma f_g (i j : A.ι) :
    comp (of (B.f i)) (h.g i j) = B.d i j := by
  rw [← cancel_of_mono (B.f j), ZArrow.assoc, g_f, d_f]

@[simp] lemma d_g (i j : A.ι) :
    ∑ k, comp (A.d i k) (h.g k j) = 0 := by
  rw [← cancel_of_mono (B.f j)]
  simp [sum_comp, ZArrow.assoc]

@[simp] lemma g_d (i j : A.ι) :
    ∑ k, comp (h.g i k) (B.d k j) = 0 := by
  simp_rw [← h.f_g, ← ZArrow.assoc, h.g_f]
  exact h.d_g i j

def proj (j : A.ι) : cone B.incl ⟶ (pair (B.f j)).shift (A.deg j) where
  f := Sum.rec
    (fun i => Sum.rec (fun _ => Cx.sign (A.deg j) • delta B.X i j) (fun _ => 0))
    (fun i => Sum.rec (fun _ => Cx.sign (A.deg j) • h.g i j) (fun _ => delta A.X i j))
  f_deg := by
    rintro (i|i) (_|_) <;> simp [pair, cell]
    · exact fun hh => delta_of_ne _ (by rintro rfl; omega)
    · exact fun hh => h.g_deg _ _ (by omega)
    · exact fun hh => delta_of_ne _ (ne_of_apply_ne _ hh)
  comm := by
    rintro (i|i) (_|_) <;>
      simp [pair, cell, Fintype.sum_sum_type, ← Finset.smul_sum]
    · rw [Fintype.sum_eq_single i (fun k hk => by simp [Ne.symm hk])]
      simp
    · obtain rfl | hh := eq_or_ne i j <;> simp [*]

def inj (i : A.ι) : (pair (B.f i)).shift (A.deg i) ⟶ cone B.incl where
  f := Sum.rec
    (fun _ => Sum.rec (fun j => Cx.sign (A.deg i) • delta B.X i j) (fun _ => 0))
    (fun _ => Sum.rec (fun j => -h.g i j) (fun j => delta A.X i j))
  f_deg := by
    rintro (_|_) (j|j) <;> simp [pair, cell]
    · exact fun hh => delta_of_ne _ (by rintro rfl; omega)
    · exact h.g_deg _ _
    · exact fun hh => delta_of_ne _ (ne_of_apply_ne _ hh)
  comm := by
    rintro (_|_) (j|j) <;>
      simp [pair, cell, Fintype.sum_sum_type, ← Finset.smul_sum]
    · rfl
    · rw [Fintype.sum_eq_single j (fun k hk => by simp [hk])]
      simp

lemma sum_id : ∑ j, h.proj j ≫ h.inj j = 𝟙 _ := by
  apply Hom.ext
  rintro (i|i) (j|j) <;>
    simp [comp_f, proj, inj, pair, Fintype.sum_sum_type, Finset.sum_add_distrib]

end Catches

end Subcell

end Cell

end OAI.NumberTheory.Transcendence
