module

public import OAI.NumberTheory.Langlands.LAG.Linear

/-!
# Fundamental group constructions: products, subgroups, units and closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LAG


open Function Set

variable {k : Type} [Field k]
variable {X Y : Type*} [Coord k X] [Coord k Y]

private def eqAlgebra (f g : coord k X →ₐ[k] k) : Subalgebra k (X → k) :=
  (f.equalizer g).map (coord k X).val

private lemma eq_of_le_eqAlgebra {f g : coord k X →ₐ[k] k}
    (h : coord k X ≤ eqAlgebra f g) : f = g := by
  apply DFunLike.ext
  rintro ⟨p, hp⟩
  obtain ⟨⟨q, hq⟩, heq, rfl⟩ := h hp
  exact heq

private lemma map_le_eqAlgebra {f g : coord k X →ₐ[k] k} {i : X → Y} (hi : Regular k i)
    (h : f.comp hi.pull = g.comp hi.pull) :
    (coord k Y).map (precomp k i) ≤ eqAlgebra f g := by
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨hi.pull ⟨p, hp⟩, ?_, rfl⟩
  have h' := DFunLike.congr_fun h ⟨p, hp⟩
  exact h'

instance [Affine k X] [Affine k Y] : Affine k (X × Y) where
  fg := (Affine.fg.map _).sup (Affine.fg.map _)
  point_surjective f := by
    obtain ⟨x, hx⟩ := Affine.point_surjective (f.comp regular_fst.pull)
    obtain ⟨y, hy⟩ := Affine.point_surjective (f.comp regular_snd.pull)
    exact ⟨(x, y), eq_of_le_eqAlgebra <| sup_le
      (map_le_eqAlgebra regular_fst hx) (map_le_eqAlgebra regular_snd hy)⟩

private lemma fg_iSup {A : Type*} [CommRing A] [Algebra k A] {ι : Type*} [Finite ι]
    (B : ι → Subalgebra k A) (h : ∀ i, (B i).FG) : (⨆ i, B i).FG := by
  suffices ∀ s : Set ι, s.Finite → (⨆ i ∈ s, B i).FG by simpa using this univ finite_univ
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using (Subalgebra.fg_bot (R := k) (A := A))
  | @insert i s _ _ ih =>
    rw [iSup_insert]
    exact (h i).sup ih

instance {ι : Type*} [Finite ι] {X' : ι → Type*}
    [∀ i, Coord k (X' i)] [∀ i, Affine k (X' i)] : Affine k (∀ i, X' i) where
  fg := fg_iSup _ (fun _ => Affine.fg.map _)
  point_surjective f := by
    choose x hx using fun i => Affine.point_surjective (f.comp (regular_apply i).pull)
    exact ⟨x, eq_of_le_eqAlgebra <| iSup_le fun i =>
      map_le_eqAlgebra (regular_apply i) (hx i)⟩

instance {m n : Type*} [Finite m] [Finite n] [Affine k X] :
    Affine k (Matrix m n X) :=
  inferInstanceAs (Affine k (m → n → X))

/-- Closed embedding criterion for affineness. -/
lemma affine_of_induced [Affine k Y] (i : X → Y)
    (he : coord k X = (coord k Y).map (precomp k i)) (hc : ZClosed k (range i)) :
    Affine k X where
  fg := he.symm ▸ Affine.fg.map _
  point_surjective f := by
    have hi := regular_of_induced he
    obtain ⟨y, hy⟩ := Affine.point_surjective (f.comp hi.pull)
    have hyi : y ∈ range i := by
      apply hc
      intro p hp hz
      change point k y ⟨p, hp⟩ = 0
      have : hi.pull ⟨p, hp⟩ = 0 := Subtype.ext (funext fun _ => hz _ (mem_range_self _))
      rw [hy, AlgHom.comp_apply, this, map_zero]
    obtain ⟨x, rfl⟩ := hyi
    exact ⟨x, eq_of_le_eqAlgebra (he.le.trans (map_le_eqAlgebra hi hy))⟩

section Mul

instance [Mul X] [Mul Y] [RegularMul k X] [RegularMul k Y] :
    RegularMul k (X × Y) :=
  ⟨(regular_fst.fst.mul regular_snd.fst).prodMk (regular_fst.snd.mul regular_snd.snd)⟩

instance [Group X] [Group Y] [RegularGroup k X] [RegularGroup k Y] :
    RegularGroup k (X × Y) where
  inv := regular_fst.inv.prodMk regular_snd.inv

instance {ι : Type*} {X' : ι → Type*} [∀ i, Coord k (X' i)]
    [∀ i, Mul (X' i)] [∀ i, RegularMul k (X' i)] :
    RegularMul k (∀ i, X' i) :=
  ⟨regular_pi_iff.mpr fun i => (regular_fst.apply i).mul (regular_snd.apply i)⟩

instance {ι : Type*} {X' : ι → Type*} [∀ i, Coord k (X' i)]
    [∀ i, Group (X' i)] [∀ i, RegularGroup k (X' i)] :
    RegularGroup k (∀ i, X' i) where
  inv := regular_pi_iff.mpr fun i => (regular_apply i).inv

instance [Group X] [RegularGroup k X] (S : Subgroup X) : RegularGroup k S where
  mul := regular_subtype_iff.mpr
    ((regular_subtype_val.comp regular_fst).mul (regular_subtype_val.comp regular_snd))
  inv := regular_subtype_iff.mpr regular_subtype_val.inv

@[fun_prop]
lemma regular_subgroup_subtype [Group X] (S : Subgroup X) : Regular k S.subtype :=
  regular_subtype_val

instance {n : Type*} [Fintype n] : RegularMul k (Matrix n n k) where
  mul := by
    refine regular_matrix_iff.mpr fun i j => ?_
    simp only [Matrix.mul_apply]
    exact regular_finset_sum fun _ _ =>
      (regular_fst.matrix_elem _ _).mul (regular_snd.matrix_elem _ _)

instance {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] :
    RegularMul k (Module.End k V) :=
  ⟨regular_mul_end k V⟩

end Mul

section Units

variable [Monoid X] [RegularMul k X]

instance : RegularGroup k Xˣ where
  inv := by
    refine regular_units_iff.mpr ⟨(regular_units_iff.mp regular_id).2, ?_⟩
    simp only [inv_inv]; exact regular_id.units_val
  mul := by
    refine regular_units_iff.mpr ⟨regular_fst.units_val.mul regular_snd.units_val, ?_⟩
    simp only [mul_inv_rev]
    exact (regular_units_iff.mp regular_snd).2.mul (regular_units_iff.mp regular_fst).2

instance [Affine k X] : Affine k Xˣ := by
  let i := fun x : Xˣ => (x.val, x⁻¹.val)
  apply affine_of_induced i rfl
  have eq : range i = {x | x.1 * x.2 = 1} ∩ {x | x.2 * x.1 = 1} := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.val_inv, a.inv_val⟩
    · rintro ⟨h, h'⟩
      exact ⟨⟨x.1, x.2, h, h'⟩, rfl⟩
  rw [eq]
  exact (zClosed_eq (regular_fst.mul regular_snd) regular_const).inter
    (zClosed_eq (regular_snd.mul regular_fst) regular_const)

omit [RegularMul k X] in
lemma regular_units_hom_iff [Group Y] [RegularGroup k Y] (f : Y →* Xˣ) :
    Regular k f ↔ Regular k (fun y => (f y).val) := by
  refine ⟨Regular.units_val, fun h => regular_units_iff.mpr ⟨h, ?_⟩⟩
  exact (h.comp regular_id.inv).congr fun y => congrArg Units.val (map_inv f y)

end Units

section Closure

variable [Group X] [RegularGroup k X]

variable (k) in
/-- Zariski closure of a subgroup. -/
def zClosureGroup (S : Subgroup X) : Subgroup X where
  carrier := zClosure k (S : Set X)
  one_mem' := subset_zClosure S.one_mem
  mul_mem' := by
    have h : MapsTo (fun x => x.1 * x.2)
        (zClosure k (S : Set X) ×ˢ zClosure k (S : Set X)) (zClosure k (S : Set X)) := by
      rw [← zClosure_prod]
      exact RegularMul.mul.mapsTo_zClosure fun _ h => S.mul_mem h.1 h.2
    exact fun {x y} hx hy => @h (x, y) ⟨hx, hy⟩
  inv_mem' := fun h => RegularGroup.inv.mapsTo_zClosure (s := (S : Set X))
    (fun _ h => S.inv_mem h) h

variable {S : Subgroup X}

@[simp]
lemma coe_zClosureGroup :
    (zClosureGroup k S : Set X) = zClosure k (S : Set X) :=
  rfl

lemma zClosed_zClosureGroup : ZClosed k (zClosureGroup k S : Set X) :=
  zClosed_zClosure

lemma le_zClosureGroup : S ≤ zClosureGroup k S :=
  subset_zClosure

instance [Affine k X] : Affine k (zClosureGroup k S) :=
  zClosed_zClosureGroup.affine

variable (k) in
/-- Restriction of the target to the Zariski closure of the image. -/
def zClosureRestrict {G : Type*} [Group G] (f : G →* X) : G →* zClosureGroup k f.range :=
  f.codRestrict _ (fun g => le_zClosureGroup (S := f.range) ⟨g, rfl⟩)

lemma zDense_range_zClosureRestrict {G : Type*} [Group G] (f : G →* X) :
    ZDense k (range (zClosureRestrict k f)) := by
  refine zDense_subtype_iff.mpr ?_
  rw [← range_comp]
  exact Subset.rfl

end Closure

end OAI.NumberTheory.Langlands.LAG
