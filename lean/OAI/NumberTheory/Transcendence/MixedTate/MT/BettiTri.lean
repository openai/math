module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Triangulated
public import OAI.NumberTheory.Transcendence.MixedTate.MT.BettiPoint

/-!
# Betti cohomology and triangulation
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits Pretriangulated AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.DAgm

open Cell

variable {k : Type} [Field k] (s : k →+* ℂ) {M N P : DAgm k}
  {A B : Cell (SmFT k)}

variable (R : Type) [Field R]

section

variable [CharZero R] [BettiDescent] (i : ℤ)

private lemma addRight : (hbFunctor s R i).rightOp.Additive := by
  apply (additive_iff _).mpr
  constructor
  intro A B f g
  apply Quiver.Hom.unop_inj
  apply ModuleCat.hom_ext
  change pullB s R i ((Q k).map (f+g)) = pullB s R i ((Q k).map f) + pullB s R i ((Q k).map g)
  rw [pullB_Q, pullB_Q, pullB_Q, Cell.mapMap_add]
  exact Cell.pullS_add ..

lemma pullB_add (f g : M ⟶ N) : pullB s R i (f+g) = pullB s R i f + pullB s R i g := by
  have := addRight s R i
  exact congrArg ModuleCat.Hom.hom (congrArg Quiver.Hom.unop ((hbFunctor s R i).rightOp.map_add (f := f) (g := g)))

instance : (hbFunctor s R i).Additive where
  map_add := by
    intro M N f g
    exact ModuleCat.hom_ext (pullB_add s R i f.unop g.unop)

@[simp] lemma pullB_zero : pullB s R i (0 : M ⟶ N) = 0 :=
  congrArg ModuleCat.Hom.hom ((hbFunctor s R i).map_zero (.op N) (.op M))

lemma pullB_neg (f : M ⟶ N) : pullB s R i (-f) = -pullB s R i f :=
  congrArg ModuleCat.Hom.hom ((hbFunctor s R i).map_neg (f := f.op))

lemma subsingleton_HB_of_isZero (h : IsZero M) : Subsingleton (M.HB s R i) := by
  constructor
  intro x y
  have t (z : M.HB s R i) : z = 0 := by
    simpa using congrArg (fun f => pullB s R i f z) (h.eq_of_src (𝟙 M) 0)
  rw [t x, t y]

lemma pureB_of_isZero (h : IsZero M) : M.PureB s R i :=
  fun _ _ => subsingleton_HB_of_isZero s R _ h

end

/-! ## Shifts -/

variable {d i j : ℤ}

abbrev stripShiftB (M : DAgm k) (s : k →+* ℂ) (R : Type) [Field R] (d i : ℤ) :=
  (M⟦d⟧).stripB s R i (M.cell.mapShiftIso (SmFT.forget k) d)

def shiftB (M : DAgm k) (s : k →+* ℂ) (R : Type) [Field R] (h : d+j=i) :
    (M⟦d⟧).HB s R i ≃ₗ[R] M.HB s R j :=
  M.stripShiftB s R d i ≪≫ₗ M.stripped.shiftB (Sp.pt s) R h

lemma shiftB_apply (h : d+j=i) (x) :
    M.shiftB s R h x = M.stripped.shiftB (Sp.pt s) R h (M.stripShiftB s R d i x) := rfl

lemma PureB.shift {s R} [Field R] (p : M.PureB s R j) (h : d+j=i) :
    (M⟦d⟧).PureB s R i := by
  intro l hl
  have := p (l-d) (by omega)
  exact (M.shiftB s R (show d+(l-d)=l by omega)).injective.subsingleton

lemma shiftB_castB (S : Type) [Field S] [Algebra R S] (h : d+j=i) (x) :
    M.shiftB s S h ((M⟦d⟧).castB s i R S x) = M.castB s j R S (M.shiftB s R h x) := by
  rw [shiftB_apply, shiftB_apply, stripShiftB, stripB_castB]
  exact Cell.shiftS_postS _ _ R h (algebraMap R S).toAddMonoidHom _

lemma shiftB_actB [HBFinite] {s} (g : BaseGauge s) (h : d+j=i) (x) :
    M.shiftB s ℂ h (actB g (M⟦d⟧) i x) = actB g M j (M.shiftB s ℂ h x) := by
  rw [shiftB_apply, shiftB_apply, stripShiftB, stripB_actB]
  exact (g.actB_shift h _).symm

section
variable [CharZero R] [BettiDescent]

lemma shiftB_pullB (h : d+j=i) (f : M ⟶ N) (x) :
    M.shiftB s R h (pullB s R i (f⟦d⟧') x) = pullB s R j f (N.shiftB s R h x) := by
  refine pullB_naturality (shiftFunctor _ d) (𝟭 _) s R i s R j (fun M => M.shiftB s R h) ?_ f x
  intro A B f y
  dsimp only [Functor.id_obj, Functor.id_map]
  rw [shiftB_apply, shiftB_apply, shift_Q_map, pullB_Q _ _ _ f, stripShiftB]
  erw [stripB_pullB s R i _ _ _ _ (mapShiftIso_naturality (SmFT.forget k) d f)]
  exact Cell.shiftS_pullS _ R h _ _

end

/-! ## Exact sequences -/

variable {t u : Triangle (DAgm k)}

def δB (t : Triangle (DAgm k)) (h : i+1=j) :
    t.obj₁.HB s R i →ₗ[R] t.obj₃.HB s R j :=
  pullB s R j t.mor₃ ∘ₗ (t.obj₁.shiftB s R ((add_comm _ _).trans h)).symm.toLinearMap

lemma δB_apply (h : i+1=j) (x) :
    δB s R t h x = pullB s R j t.mor₃ ((t.obj₁.shiftB s R ((add_comm _ _).trans h)).symm x) := rfl

abbrev stripConeB (i : ℤ) (f : A ⟶ B) :=
  ((Q k).obj (cone f)).stripB s R i (mapConeIso (SmFT.forget k) f)

variable [CharZero R] [BettiDescent]

lemma pullB_inCone (i) (f : A ⟶ B) (x) :
    pullB s R i ((Q k).map (inCone f)) x =
      Cell.pullB (Sp.pt s) R i (inCone (mapMap (SmFT.forget k) f)) (stripConeB s R i f x) := by
  rw [pullB_Q, stripConeB, stripB_apply]
  unfold Cell.pullB
  rw [← pullS_comp_apply, ← map_inCone, Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma stripConeB_δB (f : A ⟶ B) (h : i+1=j) (x) :
    stripConeB s R j f (δB s R (triangle f) h x) =
      Cell.δB (Sp.pt s) R (mapMap (SmFT.forget k) f) h x := by
  erw [δB_apply, triangle_mor₃, pullB_neg, LinearMap.neg_apply, map_neg, Cell.δB, δS_eq, stripConeB]
  erw [stripB_pullB s R j _ _ _ _ (map_πCone (SmFT.forget k) f)]
  rw [shiftB, LinearEquiv.trans_symm, LinearEquiv.trans_apply, stripShiftB]
  erw [LinearEquiv.apply_symm_apply]
  rfl

lemma δB_pullB (e : t ⟶ u) (h : i+1=j) (x) :
    δB s R t h (pullB s R i e.hom₁ x) =
      pullB s R j e.hom₃ (δB s R u h x) := by
  rw [δB_apply, δB_apply, ← pullB_comp_apply, ← e.comm₃, pullB_comp_apply]
  congr 1
  rw [LinearEquiv.symm_apply_eq, shiftB_pullB, LinearEquiv.apply_symm_apply]

lemma δB_castB (S : Type) [Field S] [CharZero S] [Algebra R S] (h : i+1=j) (x) :
    δB s S t h (t.obj₁.castB s i R S x) = t.obj₃.castB s j R S (δB s R t h x) := by
  rw [δB_apply, δB_apply, castB_pullB]; congr 1
  rw [LinearEquiv.symm_apply_eq, shiftB_castB, LinearEquiv.apply_symm_apply]

lemma δB_actB [HBFinite] {s} (g : BaseGauge s) (h : i+1=j) (x) :
    δB s ℂ t h (actB g t.obj₁ i x) = actB g t.obj₃ j (δB s ℂ t h x) := by
  rw [δB_apply, δB_apply, actB_pullB]; congr 1
  rw [LinearEquiv.symm_apply_eq, shiftB_actB, LinearEquiv.apply_symm_apply]

lemma exact_pullB_pullB (i) (ht : t ∈ distTriang (DAgm k)) :
    Function.Exact (pullB s R i t.mor₂) (pullB s R i t.mor₁) := by
  obtain ⟨A, B, f, ⟨e⟩⟩ := (triangle_iff t).mp ht
  have h : Function.Exact (pullB s R i (triangle f).mor₂) (pullB s R i (triangle f).mor₁) := by
    change Function.Exact (pullB s R i ((Q k).map (inCone f))) (pullB s R i ((Q k).map f))
    rw [pullB_Q _ _ _ f]
    have H : pullB s R i ((Q k).map (inCone f)) =
        Cell.pullB (Sp.pt s) R i (inCone _) ∘ₗ (stripConeB s R i f).toLinearMap :=
      LinearMap.ext (pullB_inCone s R i f)
    rw [H]
    exact LinearEquiv.precomp_exact_iff_exact.mpr (exact_pullS_pullS _ R _ i)
  refine Function.Exact.of_ladder_linearEquiv_of_exact
    (e₁ := pullBIso s R i (Triangle.π₃.mapIso e))
    (e₂ := pullBIso s R i (Triangle.π₂.mapIso e))
    (e₃ := pullBIso s R i (Triangle.π₁.mapIso e)) ?_ ?_ h
  · simpa only [pullB_comp] using! congrArg (pullB s R i) e.hom.comm₂
  · simpa only [pullB_comp] using! congrArg (pullB s R i) e.hom.comm₁

lemma exact_δB_pullB (ht : t ∈ distTriang (DAgm k)) (h : i+1=j) :
    Function.Exact (δB s R t h) (pullB s R j t.mor₂) := by
  rw [δB, LinearEquiv.precomp_exact_iff_exact]
  exact exact_pullB_pullB s R j ((rotate_distinguished_triangle t).mp ht)

lemma exact_pullB_δB (ht : t ∈ distTriang (DAgm k)) (h : i+1=j) :
    Function.Exact (pullB s R i t.mor₁) (δB s R t h) := by
  have hp := exact_δB_pullB s R ((rotate_distinguished_triangle t).mp ht) h
  refine Function.Exact.of_ladder_linearEquiv_of_exact
    (e₁ := LinearEquiv.neg R)
    (e₂ := t.obj₁.shiftB s R ((add_comm _ _).trans h))
    (e₃ := .refl _ _) ?_ ?_ hp
  · ext x
    change pullB s R i t.mor₁ (-x) = t.obj₁.shiftB s R ((add_comm _ _).trans h) (δB s R t.rotate h x)
    erw [map_neg, δB_apply, Triangle.rotate_mor₃, pullB_neg, LinearMap.neg_apply, map_neg, shiftB_pullB, LinearEquiv.apply_symm_apply]
  · ext x
    change δB s R t h (t.obj₁.shiftB s R ((add_comm _ _).trans h) x) = _
    rw [δB_apply, LinearEquiv.symm_apply_apply]; rfl

lemma injective_pullB₂ (ht : t ∈ distTriang (DAgm k)) (p : t.obj₁.PureB s R i) :
    Function.Injective (pullB s R i t.mor₂) := by
  have := p (i-1) (by omega)
  rw [LinearMap.injective_iff_eq_zero_of_exact (exact_δB_pullB s R ht (sub_add_cancel i 1))]
  exact Subsingleton.elim _ _

lemma surjective_pullB₁ (ht : t ∈ distTriang (DAgm k)) (p : t.obj₃.PureB s R i) :
    Function.Surjective (pullB s R i t.mor₁) := by
  have := p (i+1) (by omega)
  rw [LinearMap.surjective_iff_eq_zero_of_exact (exact_pullB_δB s R ht (Eq.refl (i+1)))]
  exact Subsingleton.elim _ _

lemma pureB_extension (ht : t ∈ distTriang (DAgm k)) (p : t.obj₁.PureB s R i)
    (q : t.obj₃.PureB s R i) : t.obj₂.PureB s R i := by
  intro j h
  have := p j h
  have := q j h
  exact ((LinearMap.injective_iff_eq_zero_of_exact (exact_pullB_pullB s R j ht)).mpr
    (Subsingleton.elim _ _)).subsingleton

lemma stripPairB_δB {X Y : SmFT k} (f : X ⟶ Y) (h : i+1=j) (x) :
    stripPairB s R j f (δB s R (triangle (singleMap f)) h x) =
      Cell.δB (Sp.pt s) R (singleMap f.base) h (stripSingleB s R i X x) := by
  unfold stripPairB stripSingleB
  rw [stripB_apply, stripB_apply, Cell.mapPairIso, Iso.trans_inv]
  unfold Cell.pullB
  rw [pullS_comp_apply]
  change pullS _ _ _ _ (stripConeB s R j (singleMap f) (δB s R _ h x)) = _
  rw [stripConeB_δB]
  refine (δS_pullS _ _ _ _ _ _ ?_ _ _).symm
  rw [Iso.inv_comp_eq, ← Category.assoc, ← mapSingleIso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end OAI.NumberTheory.Transcendence.DAgm
