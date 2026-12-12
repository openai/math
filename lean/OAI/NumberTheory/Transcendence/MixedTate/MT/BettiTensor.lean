module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.BettiTri
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Cartesian
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Monoidal
public import OAI.NumberTheory.Transcendence.Geo.Betti.KunB
import OAI.NumberTheory.Transcendence.Geo.Betti.CrossSymm

/-!
# Betti Künneth on motives
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory AlgebraicGeometry
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.DAgm

open Cell

variable {k : Type} [Field k] (s : k →+* ℂ) {M N P : DAgm k}
  {A B : Cell (SmFT k)} (R : Type) [Field R] {i j n : ℤ}

/-! ## Unit -/

open CategoryTheory.Functor.OplaxMonoidal

abbrev stripUnitB (i : ℤ) :
    (𝟙_ (DAgm k)).HB s R i ≃ₗ[R] (𝟙_ (Cell _)).HB (Sp.pt s) R i :=
  stripB _ s R i (mapSingleIso (SmFT.forget k) (𝟙_ _))

def unitB : R ≃ₗ[R] (𝟙_ (DAgm k)).HB s R 0 :=
  Cell.unitB (Sp.pt s) R ≪≫ₗ (stripUnitB s R 0).symm

lemma pureB_unit : (𝟙_ (DAgm k)).PureB s R 0 := by
  intro j hj
  have : Subsingleton ((𝟙_ (Cell _)).HB (Sp.pt s) R j) := hb_base_subsingleton _ _ hj
  exact (stripUnitB s R j).injective.subsingleton

lemma stripUnitB_unitB (r) :
    stripUnitB s R 0 (unitB s R r) = Cell.unitB (Sp.pt s) R r :=
  LinearEquiv.apply_symm_apply ..

lemma castB_unitB (S : Type) [Field S] [Algebra R S] (r) :
    (𝟙_ (DAgm k)).castB s 0 R S (unitB s R r) = unitB s S (algebraMap R S r) := by
  apply (stripUnitB s S 0).injective
  erw [stripUnitB_unitB, stripUnitB, stripB_castB, stripUnitB_unitB]
  -- cf. MumfordTate.Realization.Unit
  apply (singleB (Sp.pt s) S 0 (SFT.base _)).injective
  erw [singleB_unitB, castB_apply, singleS_postS, singleB_unitB, Betti.post_constClass]
  rfl

lemma actB_unit [HBFinite] {s} (g : BaseGauge s) (x) :
    actB g (𝟙_ (DAgm k)) 0 x = x := by
  apply (stripUnitB s ℂ 0).injective
  erw [stripUnitB, stripB_actB, g.actB_unit]; rfl

lemma unitB_apply (r) :
    unitB s R r = Cell.pullB (Sp.pt s) R 0 (η (Cell.mapFunctor (SmFT.forget k))) (Cell.unitB (Sp.pt s) R r) := by
  rw [mapFunctor_η, mapUnit, Iso.trans_inv]
  change _ = Cell.pullB _ _ _ (_ ≫ singleMap (𝟙 _)) _
  erw [singleMap_id, Category.comp_id]; rfl

/-! ## Künneth pairings -/

abbrev stripTensorB (M N : DAgm k) (s : k →+* ℂ) (R : Type) [Field R] (i : ℤ) :
    (M ⊗ N).HB s R i ≃ₗ[R] (M.stripped ⊗ N.stripped).HB (Sp.pt s) R i :=
  stripB _ s R i (mapMu (SmFT.forget k) M.cell N.cell).symm

def crossB (h : i+j=n) : M.HB s R i →ₗ[R] N.HB s R j →ₗ[R] (M ⊗ N).HB s R n :=
  LinearMap.llcomp R _ _ _ (M.stripTensorB N s R n).symm.toLinearMap ∘ₗ Cell.crossB (Sp.pt s) R h

lemma stripTensorB_crossB (h : i+j=n) (x y) :
    M.stripTensorB N s R n (crossB s R h x y) = Cell.crossB (Sp.pt s) R h x y :=
  LinearEquiv.apply_symm_apply ..

lemma crossB_apply (h : i+j=n) (x : M.HB s R i) (y : N.HB s R j) :
    crossB s R h x y =
      pullS (SFT.anFunctor (Sp.pt s)) R n (δ (Cell.mapFunctor (SmFT.forget k)) M.cell N.cell)
        (crossS _ R h x y) := rfl

lemma castB_crossB (S : Type) [Field S] [Algebra R S] (h : i+j=n) (x y) :
    (M ⊗ N).castB s n R S (crossB s R h x y) = crossB s S h (M.castB s i R S x) (N.castB s j R S y) := by
  apply (M.stripTensorB N s S n).injective
  erw [stripTensorB_crossB, stripTensorB, stripB_castB, stripTensorB_crossB]
  exact Cell.castB_crossB ..

lemma actB_crossB [HBFinite] {s} (g : BaseGauge s) (h : i+j=n) (x y) :
    actB g (M ⊗ N) n (crossB s ℂ h x y) = crossB s ℂ h (actB g M i x) (actB g N j y) := by
  apply (M.stripTensorB N s ℂ n).injective
  erw [stripTensorB_crossB, stripTensorB, stripB_actB, stripTensorB_crossB]
  exact g.actB_cross ..

section Aux

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C] (F : C ⥤ TopCat.{0})
  {X X' Y Y' : Cell C}

private lemma whiskerRight_cross (f : X ⟶ X') (h : i+j=n) (x) (y : Y.HS F R j) :
    pullS F R n (f ▷ Y) (crossS F R h x y) = crossS F R h (pullS F R i f x) y := by
  rw [← tensorHom_id, pullS_crossS, pullS_id]; rfl

private lemma whiskerLeft_cross (g : Y ⟶ Y') (h : i+j=n) (x : X.HS F R i) (y) :
    pullS F R n (X ◁ g) (crossS F R h x y) = crossS F R h x (pullS F R j g y) := by
  rw [← id_tensorHom, pullS_crossS, pullS_id]; rfl

variable {D : Type*} [Category* D] [MonoidalCategory D] (G : D ⥤ Cell C) {a b c : D}

section
variable [G.Monoidal]

private def wCross (h : i+j=n) (x : (G.obj a).HS F R i) (y : (G.obj b).HS F R j) :=
  pullS F R n (δ G a b) (crossS F R h x y)

private lemma wAssoc {p q r} (ha : i+j=p) (hb : j+n=q) (hc : p+n=r)
    (x : (G.obj a).HS F R i) (y : (G.obj b).HS F R j) (z : (G.obj c).HS F R n) :
    wCross R F G hc (wCross R F G ha x y) z =
      pullS F R r (G.map (α_ a b c).hom) (wCross R F G (by omega) x (wCross R F G hb y z)) := by
  unfold wCross
  rw [← whiskerRight_cross, ← whiskerLeft_cross, crossS_assoc _ _ ha hb hc]
  simp only [← pullS_comp_apply, associativity G]

private lemma wLeft (x : (G.obj a).HS F R i) :
    wCross R F G (zero_add i) (pullS F R 0 (η G) (oneS F R)) x = pullS F R i (G.map (λ_ a).hom) x := by
  rw [wCross, ← whiskerRight_cross, crossS_one_left]
  simp only [← pullS_comp_apply, left_unitality_hom]

private lemma wRight (x : (G.obj a).HS F R i) :
    wCross R F G (add_zero i) x (pullS F R 0 (η G) (oneS F R)) = pullS F R i (G.map (ρ_ a).hom) x := by
  rw [wCross, ← whiskerLeft_cross, crossS_one_right]
  simp only [← pullS_comp_apply, right_unitality_hom]

private lemma wNatL (f : a ⟶ b) (h : i+j=n) (x) (y : (G.obj c).HS F R j) :
    wCross R F G h (pullS F R i (G.map f) x) y =
      pullS F R n (G.map (f ▷ c)) (wCross R F G h x y) := by
  rw [wCross, wCross, ← whiskerRight_cross, ← pullS_comp_apply, δ_natural_left, pullS_comp_apply]

private lemma wNatR (g : b ⟶ c) (h : i+j=n) (x : (G.obj a).HS F R i) (y) :
    wCross R F G h x (pullS F R j (G.map g) y) =
      pullS F R n (G.map (a ◁ g)) (wCross R F G h x y) := by
  rw [wCross, wCross, ← whiskerLeft_cross, ← pullS_comp_apply, δ_natural_right, pullS_comp_apply]

end

private lemma wComm [BraidedCategory C] [BraidedCategory D] [G.Braided]
    (h : i+j=n) (x : (G.obj a).HS F R i) (y : (G.obj b).HS F R j) :
    wCross R F G h x y =
      Cx.sign (i*j) • pullS F R n (G.map (β_ a b).hom) (wCross R F G (by omega) y x) := by
  rw [wCross, wCross, crossS_comm, map_zsmul, ← pullS_comp_apply, ← pullS_comp_apply,
    Functor.map_braiding, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]

end Aux

section

variable [CharZero R] [BettiDescent]

private lemma pullB_cells (i) (f : A ⟶ B) :
    pullB s R i ((Q k).map f) =
      pullS (SFT.anFunctor (Sp.pt s)) R i ((mapFunctor (SmFT.forget k)).map f) :=
  pullB_Q ..

lemma crossB_assoc {a b c} (ha : i+j=a) (hb : j+n=b) (hc : a+n=c)
    (x : M.HB s R i) (y : N.HB s R j) (z : P.HB s R n) :
    crossB s R hc (crossB s R ha x y) z =
      pullB s R c (α_ M N P).hom (crossB s R (by omega) x (crossB s R hb y z)) := by
  erw [associator_hom, pullB_cells]
  exact wAssoc R (SFT.anFunctor (Sp.pt s)) (mapFunctor (SmFT.forget k))
    (a := M.cell) (b := N.cell) (c := P.cell) ha hb hc x y z

lemma crossB_unit_left (x : M.HB s R i) :
    crossB s R (zero_add i) (unitB s R 1) x = pullB s R i (λ_ M).hom x := by
  erw [unitB_apply, leftUnitor_hom, pullB_cells]
  exact wLeft R (SFT.anFunctor (Sp.pt s)) (mapFunctor (SmFT.forget k))
    (a := M.cell) x

lemma crossB_unit_right (x : M.HB s R i) :
    crossB s R (add_zero i) x (unitB s R 1) = pullB s R i (ρ_ M).hom x := by
  erw [unitB_apply, rightUnitor_hom, pullB_cells]
  exact wRight R (SFT.anFunctor (Sp.pt s)) (mapFunctor (SmFT.forget k))
    (a := M.cell) x

lemma crossB_comm (h : i+j=n) (x : M.HB s R i) (y : N.HB s R j) :
    crossB s R h x y =
      Cx.sign (i*j) • pullB s R n (β_ M N).hom (crossB s R (by omega) y x) := by
  erw [braiding_hom, pullB_cells]
  exact wComm R (SFT.anFunctor (Sp.pt s)) (mapFunctor (SmFT.forget k))
    (a := M.cell) (b := N.cell) h x y

lemma crossB_pullB_left (h : i+j=n) (f : M ⟶ N) (x) (y : P.HB s R j) :
    crossB s R h (pullB s R i f x) y = pullB s R n (f ▷ P) (crossB s R h x y) := by
  refine pullB_naturality (𝟭 _) (tensorRight P) s R i s R n (fun _ x => crossB s R h x y) ?_ f x
  intro A B f x
  erw [tensorRight_map, Functor.id_map, whiskerRight_Q_map, pullB_cells, pullB_cells]
  exact wNatL R (SFT.anFunctor (Sp.pt s)) (mapFunctor (SmFT.forget k))
    (c := P.cell) f h x y

lemma crossB_pullB_right (h : i+j=n) (g : N ⟶ P) (x : M.HB s R i) (y) :
    crossB s R h x (pullB s R j g y) = pullB s R n (M ◁ g) (crossB s R h x y) := by
  refine pullB_naturality (𝟭 _) (tensorLeft M) s R j s R n (fun _ y => crossB s R h x y) ?_ g y
  intro A B g y
  erw [tensorLeft_map, Functor.id_map, whiskerLeft_Q_map, pullB_cells, pullB_cells]
  exact wNatR R (SFT.anFunctor (Sp.pt s)) (mapFunctor (SmFT.forget k))
    (a := M.cell) g h x y

lemma pullB_crossB {M' N' : DAgm k} (f : M' ⟶ M) (g : N' ⟶ N) (h : i+j=n) (x y) :
    pullB s R n (f ⊗ₘ g) (crossB s R h x y) =
      crossB s R h (pullB s R i f x) (pullB s R j g y) := by
  rw [crossB_pullB_left, crossB_pullB_right, tensorHom_def, pullB_comp_apply]

end

/-! ## Künneth isomorphism -/

section

variable [KunB]

lemma crossB_eq_zero (h : i+j=n) (x : M.HB s R i) (y : N.HB s R j) :
    crossB s R h x y = 0 ↔ x = 0 ∨ y = 0 := by
  rw [← (M.stripTensorB N s R n).injective.eq_iff, map_zero, stripTensorB_crossB]
  exact Cell.crossB_eq_zero ..

def kunB (M N : DAgm k) (s : k →+* ℂ) (R : Type) [Field R] (n : ℤ) :
    Cx.GrTensor R (M.HB s R) (N.HB s R) n ≃ₗ[R] (M ⊗ N).HB s R n :=
  Cell.kunB (Sp.pt s) R M.stripped N.stripped n ≪≫ₗ (M.stripTensorB N s R n).symm

lemma kunB_mk (h : i+j=n) (x : M.HB s R i) (y : N.HB s R j) :
    M.kunB N s R n (Cx.GrTensor.mk R h x y) = crossB s R h x y := by
  erw [kunB, LinearEquiv.trans_apply, Cell.kunB_mk]
  rfl

lemma PureB.tensor {s R} [Field R] (p : M.PureB s R i) (q : N.PureB s R j) (h : i+j=n) :
    (M ⊗ N).PureB s R n := by
  intro l hl
  have : Subsingleton ((M.stripped ⊗ N.stripped).HB (Sp.pt s) R l) := by
    refine kunB_subsingleton _ _ _ _ fun a b e => ?_
    change Subsingleton (M.HB s R a ⊗[R] N.HB s R b)
    by_cases hai : a = i
    · have := q b (by omega); infer_instance
    · have := p a hai; infer_instance
  exact (M.stripTensorB N s R l).injective.subsingleton

def crossIso (h : i+j=n) (p : M.PureB s R i ∨ N.PureB s R j) :
    M.HB s R i ⊗[R] N.HB s R j ≃ₗ[R] (M ⊗ N).HB s R n :=
  LinearEquiv.ofBijective _ (kunιB_bijective (Sp.pt s) R M.stripped N.stripped h (by
    intro a b e _
    change Subsingleton (M.HB s R a ⊗[R] N.HB s R b)
    rcases p with p|p
    · have := p a (by omega); infer_instance
    · have := p b (by omega); infer_instance)) ≪≫ₗ
    (M.stripTensorB N s R n).symm

lemma crossIso_tmul (h : i+j=n) (p : M.PureB s R i ∨ N.PureB s R j) (x y) :
    crossIso s R h p (x ⊗ₜ[R] y) = crossB s R h x y := by
  exact congrArg (M.stripTensorB N s R n).symm (Cell.kunιB_tmul _ _ _ _ h x y)

end

/-! ## Tate generators -/

/-- A generator in the only nontrivial cohomology group, with prescribed character. -/
structure BasedB (M : DAgm k) (s : k →+* ℂ) (i : ℤ) (w : ℕ) where
  pure (R : Type) [Field R] : M.PureB s R i
  gen (R : Type) [Field R] : R ≃ₗ[R] M.HB s R i
  cast (R S : Type) [Field R] [Field S] [Algebra R S] (r) :
    M.castB s i R S (gen R r) = gen S (algebraMap R S r)
  act [HBFinite] (g : BaseGauge s) (x) : actB g M i x = (g.chi ^ w) • x

def basedBUnit : BasedB (𝟙_ (DAgm k)) s 0 0 where
  pure R _ := pureB_unit s R
  gen R _ := unitB s R
  cast R S _ _ _ := castB_unitB s R S
  act g x := by rw [actB_unit, pow_zero, one_smul]

def basedBL : BasedB ((Q k).obj (L k)) s 1 1 where
  pure R _ := pureB_L s R
  gen R _ := unitBL s R
  cast R S _ _ _ := castB_unitBL s R S
  act g x := by rw [actB_L, pow_one]

namespace BasedB

variable {s} {w v u : ℕ} {d : ℤ} (p : M.BasedB s i w) (q : N.BasedB s j v)

def shift (h : d+i=n) : (M⟦d⟧).BasedB s n w where
  pure R _ := (p.pure R).shift h
  gen R _ := p.gen R ≪≫ₗ (M.shiftB s R h).symm
  cast R S _ _ _ r := by
    apply (M.shiftB s S h).injective
    rw [shiftB_castB]
    simp [p.cast]
  act g x := by
    apply (M.shiftB s ℂ h).injective
    rw [shiftB_actB, map_smul, p.act]

lemma shift_gen (h : d+i=n) (r) :
    (p.shift h).gen R r = (M.shiftB s R h).symm (p.gen R r) := rfl

variable [KunB]

def tensor_gen_aux (h : i+j=n) : R ≃ₗ[R] (M ⊗ N).HB s R n :=
  (TensorProduct.lid R R).symm ≪≫ₗ
    TensorProduct.congr (p.gen R) (q.gen R) ≪≫ₗ
    crossIso s R h (.inl (p.pure R))

lemma tensor_gen_aux_apply (h : i+j=n) (r) :
    tensor_gen_aux R p q h r = crossB s R h (p.gen R 1) (q.gen R r) := by
  simp [tensor_gen_aux, crossIso_tmul]

def tensor (h : i+j=n) (h' : w+v=u) : (M ⊗ N).BasedB s n u where
  pure R _ := (p.pure R).tensor (q.pure R) h
  gen R _ := tensor_gen_aux R p q h
  cast R S _ _ _ r := by
    rw [tensor_gen_aux_apply, tensor_gen_aux_apply, castB_crossB, p.cast, q.cast, map_one]
  act g x := by
    obtain ⟨r, rfl⟩ := (tensor_gen_aux ℂ p q h).surjective x
    rw [tensor_gen_aux_apply, actB_crossB, p.act, q.act, map_smul, map_smul,
      LinearMap.smul_apply, smul_smul, ← h', pow_add, mul_comm]

lemma tensor_gen (h : i+j=n) (h' : w+v=u) (r) :
    (p.tensor q h h').gen R r = crossB s R h (p.gen R 1) (q.gen R r) :=
  tensor_gen_aux_apply ..

/-- Tensoring with an oriented object. -/
def twist (N : DAgm k) (h : i+j=n) : N.HB s R j ≃ₗ[R] (M ⊗ N).HB s R n :=
  (TensorProduct.lid R _).symm ≪≫ₗ TensorProduct.congr (p.gen R) (.refl _ _) ≪≫ₗ
    crossIso s R h (.inl (p.pure R))

lemma twist_apply (h : i+j=n) (x) :
    p.twist R N h x = crossB s R h (p.gen R 1) x := by
  simp [twist, crossIso_tmul]

end BasedB

def basedBT : BasedB ((Q k).obj (T k)) s 2 1 :=
  (basedBL s).shift (d:=1) rfl

def basedBTateOne : BasedB ((Q k).obj (tateOne k)) s 0 1 :=
  (basedBL s).shift (d:= -1) rfl

variable [KunB]

def basedBTpow : ∀ a, BasedB ((Q k).obj (Tpow k a)) s (2*a) a
  | 0 => basedBUnit s
  | a+1 => (basedBT s).tensor (basedBTpow a) (by omega) (Nat.add_comm _ _)

def basedBTate : ∀ a, BasedB ((Q k).obj (tate k a)) s 0 a
  | 0 => basedBUnit s
  | a+1 => (basedBTateOne s).tensor (basedBTate a) rfl (Nat.add_comm _ _)

lemma basedBTpow_zero : basedBTpow s 0 = basedBUnit s := rfl
lemma basedBTpow_succ (a) :
    basedBTpow s (a+1) = (basedBT s).tensor (basedBTpow s a) (by omega) (Nat.add_comm _ _) := rfl
lemma basedBTate_zero : basedBTate s 0 = basedBUnit s := rfl
lemma basedBTate_succ (a) :
    basedBTate s (a+1) = (basedBTateOne s).tensor (basedBTate s a) rfl (Nat.add_comm _ _) := rfl

end OAI.NumberTheory.Transcendence.DAgm
