module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Tactic.Abel

/-!
# Opposition transported through zig-zag comparisons

Auxiliary lemma for mixed Hodge complexes. Suppose F→L←T→C and
G→L←T→C give complementary subgroups of C.  Assuming T→L invertible,
this amounts to invertibility of a single matrix in any additive category.
Applying this on cohomology groups in two situations—notably before/after
décalage—allows us to utterly avoid categories of fractions while
transporting opposedness.
-/

@[expose] public section

open CategoryTheory Limits Function
namespace OAI.NumberTheory.Transcendence.Deligne

universe u v w

section
variable {F G L T C : Type*}
  [AddCommGroup F] [AddCommGroup G] [AddCommGroup L] [AddCommGroup T] [AddCommGroup C]
  (f : F →+ L) (g : G →+ L) (t : T →+ L) (c c' : T →+ C)

/-- F → L ← T → C and G → L ← T → C jointly give a decomposition C = F ⊕ G. -/
def Joint : Prop :=
  ∃ e : L ≃+ T, (∀ x, t (e x) = x) ∧
    Bijective (fun z : F × G => c (e (f z.1)) + c' (e (g z.2)))

namespace Joint

variable {f g t c c'}

lemma bijective_t (h : Joint f g t c c') : Bijective t := by
  obtain ⟨e, he, -⟩ := h
  convert e.symm.bijective using 1
  funext x
  obtain ⟨x,rfl⟩ := e.surjective x
  simp [he]

lemma bijective_pair (h : Joint f g t c c') (r : L → T) (hr : ∀ x, t (r x) = x) :
    Bijective (fun z : F × G => c (r (f z.1)) + c' (r (g z.2))) := by
  have H := h.bijective_t.1
  obtain ⟨e, he, b⟩ := h
  rwa [show r = e from funext fun x => H ((hr x).trans (he x).symm)]

variable (f g t c c')

private def matFn (z : (F × G) × (T × T)) :=
  ((f z.1.1 - t z.2.1, g z.1.2 - t z.2.2), c z.2.1 + c' z.2.2)

private lemma prodMap_iff {A B D : Type*} [Nonempty D] (h : A → B) :
    Bijective h ↔ Bijective (Prod.map (id (α := D)) h) := by
  inhabit D
  refine ⟨fun b => bijective_id.prodMap b, fun b => ⟨fun x y e => ?_, fun y => ?_⟩⟩
  · exact congrArg Prod.snd (b.1 (a₁ := (default,x)) (a₂ := (default,y)) (Prod.ext rfl e))
  obtain ⟨p,hp⟩ := b.2 (default,y)
  exact ⟨_,congrArg Prod.snd hp⟩

private lemma iff_matFn (ht : Bijective t) :
    Joint f g t c c' ↔ Bijective (matFn f g t c c') := by
  let e := (AddEquiv.ofBijective t ht).symm
  have he x : t (e x) = x := (AddEquiv.ofBijective t ht).apply_symm_apply _
  let h (z : F × G) := c (e (f z.1)) + c' (e (g z.2))
  have j : Joint f g t c c' ↔ Bijective h := ⟨(·.bijective_pair _ he), fun b => ⟨_,he,b⟩⟩
  let dom : (L × L) × (F × G) ≃ (F × G) × (T × T) :=
    (Equiv.prodComm ..).trans ((Equiv.refl _).prodShear fun z =>
      (Equiv.subLeft (f z.1, g z.2)).trans (e.toEquiv.prodCongr e.toEquiv))
  let cod := (Equiv.refl _).prodShear fun z : L × L => Equiv.addRight (c (e z.1) + c' (e z.2))
  have eqn : cod ∘ (matFn f g t c c' ∘ dom) = Prod.map id h := by
    funext ⟨⟨x,y⟩,a,b⟩
    change cod ((f a - t (e (f a - x)), g b - t (e (g b - y))),
      c (e (f a - x)) + c' (e (g b - y))) = ((x,y), h (a,b))
    rw [he, he, sub_sub_cancel, sub_sub_cancel]
    refine Prod.ext rfl ?_
    change c (e (f a - x)) + c' (e (g b - y)) + (c (e x) + c' (e y)) = h (a,b)
    simp only [map_sub, h]
    abel
  rw [j, ← dom.bijective_comp (matFn f g t c c'), ← cod.comp_bijective (_ ∘ _), eqn,
    ← prodMap_iff]

end Joint
end

namespace Joint

variable {D : Type*} [Category* D] [Preadditive D] [HasBinaryBiproducts D]
  {F G L T C : D}
  (f : F ⟶ L) (g : G ⟶ L) (t : T ⟶ L) (c c' : T ⟶ C)

noncomputable def matrix : (F ⊞ G) ⊞ (T ⊞ T) ⟶ (L ⊞ L) ⊞ C :=
  biprod.lift
    (biprod.lift
      ((biprod.fst ≫ biprod.fst ≫ f) - (biprod.snd ≫ biprod.fst ≫ t))
      ((biprod.fst ≫ biprod.snd ≫ g) - (biprod.snd ≫ biprod.snd ≫ t)))
    ((biprod.snd ≫ biprod.fst ≫ c) + (biprod.snd ≫ biprod.snd ≫ c'))

variable (H : D ⥤ AddCommGrpCat.{u}) [H.Additive]

private noncomputable def split (X Y : D) : H.obj (X ⊞ Y) ≃ H.obj X × H.obj Y where
  toFun z := (H.map biprod.fst z, H.map biprod.snd z)
  invFun z := H.map biprod.inl z.1 + H.map biprod.inr z.2
  left_inv z := by
    have h := congrArg (H.map) (biprod.total (X := X) (Y := Y))
    rw [H.map_add, H.map_comp, H.map_comp, H.map_id] at h
    exact ConcreteCategory.congr_hom h z
  right_inv z := by
    simp only [map_add, ← ConcreteCategory.comp_apply, ← H.map_comp,
      biprod.inl_fst, biprod.inr_fst, biprod.inl_snd, biprod.inr_snd,
      H.map_id, H.map_zero, ConcreteCategory.id_apply, AddCommGrpCat.zero_apply,
      add_zero, zero_add, Prod.mk.eta]

lemma iff_matrix (ht : Bijective (H.map t)) :
    Joint (H.map f).hom (H.map g).hom (H.map t).hom (H.map c).hom (H.map c').hom ↔
      Bijective (H.map (matrix f g t c c')) := by
  let dom := (split H (F ⊞ G) (T ⊞ T)).trans ((split H F G).prodCongr (split H T T))
  let cod := (split H (L ⊞ L) C).trans ((split H L L).prodCongr (Equiv.refl _))
  rw [iff_matFn _ _ _ _ _ ht, ← dom.bijective_comp, ← cod.comp_bijective (H.map (matrix ..))]
  apply iff_of_eq
  congr 1
  funext z
  simp only [dom, cod, split, Equiv.trans_apply, Equiv.coe_fn_mk, comp_apply, Equiv.prodCongr_apply,
    Prod.map_apply, ← ConcreteCategory.comp_apply, ← H.map_comp, matrix,
    biprod.lift_fst, biprod.lift_snd]
  simp only [H.map_sub, H.map_add, H.map_comp]
  rfl

end Joint

end OAI.NumberTheory.Transcendence.Deligne
