module

public import OAI.NumberTheory.Transcendence.Geo.PD.Tensor
import OAI.NumberTheory.Transcendence.Geo.Point.Limits

/-! # Pull the diagonal back to two relative pairs -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory

namespace OAI.NumberTheory.Transcendence.Cell
open FreeAbelianGroup (of)
open Sum

section PairExt
variable {C : Type*} [Category* C] {A B D E : C}

open ZArrow

lemma _root_.OAI.NumberTheory.Transcendence.ZArrow.post_mono_injective (p : E ⟶ D) [Mono p] :
    Function.Injective (fun f : A ⟶ℤ E => comp f (of p)) := by
  let post := fun f : A ⟶ E => f ≫ p
  have inj : Function.Injective post := fun _ _ h => (cancel_mono p).mp h
  let w := FreeAbelianGroup.lift (Function.extend post of (fun _ => 0))
  suffices Function.LeftInverse w (fun f => comp f (of p)) from this.injective
  intro f
  change w (comp f (of p)) = _
  induction f using FreeAbelianGroup.induction_on with
  | zero => simp
  | of f =>
    rw [of_comp_of]
    change w (of (post f)) = _
    simp only [w, FreeAbelianGroup.lift_apply_of, inj.extend_apply]
  | neg _ ih => rw [neg_comp, map_neg, ih]
  | add _ _ ih il => simp [ih, il]

variable {X : Cell C} {p : E ⟶ D}

lemma Hom.toPair_comm (f : X ⟶ pair p) (i : X.ι) :
    comp (f.f i (inl ())) (of p) = ∑ j, comp (X.d i j) (f.f j (inr ())) := by
  simpa [pair, Fintype.sum_sum_type] using f.comm i (inr ())

lemma Hom.toPair_ext [Mono p] {f g : X ⟶ pair p}
    (h : ∀ i, X.deg i = 0 → f.f i (inr ()) = g.f i (inr ())) : f = g := by
  have e (i) : f.f i (inr ()) = g.f i (inr ()) := by
    by_cases hi : X.deg i = 0
    · exact h i hi
    rw [f.f_deg i (inr ()) hi, g.f_deg i (inr ()) hi]
  ext i (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
  · apply ZArrow.post_mono_injective p
    refine (toPair_comm f i).trans (Eq.trans ?_ (toPair_comm g i).symm)
    simp only [e]
  · exact e i

lemma Hom.toPair_ext_row [Mono p] {f g : X ⟶ pair p} {i : X.ι} {a b : X.X i ⟶ D}
    (hf : f.Row i (inr ()) (of a)) (hg : g.Row i (inr ()) (of b))
    (h : a = b) (hi : ∀ j, X.deg j = 0 → j = i) : f = g :=
  toPair_ext (fun j e => by obtain rfl := hi j e; subst b; exact hf.unique hg _)

lemma Hom.Row.bend {Y : Cell C} {f : X ⟶ Y} {i j} {a b}
    (h : f.Row i j a) (e : a = b) : f.Row i j b := e ▸ h

lemma Hom.Row.arrComp {Y Z : Cell C} {f : X ⟶ Y} {g : Y ⟶ Z} {i j k a b}
    (h : f.Row i j (of a)) (h' : g.Row j k (of b)) :
    (f ≫ g).Row i k (of (a ≫ b)) :=
  (h.comp h').bend (of_comp_of a b)

lemma pairMap_row_right {i : A ⟶ B} {a : A ⟶ E} {b : B ⟶ D} (w : a ≫ p = i ≫ b) :
    (pairMap _ _ _ _ w).Row (inr ()) (inr ()) (of b) :=
  ⟨rfl, by rintro (_ | _) h; rfl; exact (h rfl).elim⟩

lemma pairIn_row_right (i : A ⟶ B) :
    (inCone (singleMap i)).Row () (inr ()) (of (𝟙 B)) :=
  ⟨delta_self .., by rintro (_ | _) h; rfl; exact (h rfl).elim⟩

lemma singleMap_zero_row (a : A ⟶ B) :
    (singleMap a).Row () () (of a) :=
  ⟨rfl, fun _ h => (h rfl).elim⟩

variable [MonoidalCategory C]

lemma Hom.Row.arrTensor {X' Y Y' : Cell C} {f : X ⟶ X'} {g : Y ⟶ Y'} {i j k l a b}
    (h : f.Row i j (of a)) (h' : g.Row k l (of b)) :
    (f ⊗ₘ g).Row (i,k) (j,l) (of (a ⊗ₘ b)) :=
  (h.tensorMap (MonoidalCategory.tensor _) h').bend (tensorZ_of_of _ a b)

lemma braid_zero_row [BraidedCategory C] {Y : Cell C}
    (i : X.ι) (j : Y.ι) (hi : X.deg i = 0) :
    (β_ X Y).hom.Row (i,j) (j,i) (of (β_ (X.X i) (Y.X j)).hom) :=
  (braiding_hom_spot X Y i j).toRow.bend (by rw [hi, zero_mul, Cx.sign_zero, one_smul])

open Limits

lemma exists_tensor_pair_map [HasPullbacks C] [Mono p] {A' B' : C}
    {f : A' ⟶ A} {g : B' ⟶ B} {u : A ⊗ B ⟶ D}
    {l : A' ⊗ B ⟶ E} {r : A ⊗ B' ⟶ E}
    (wl : l ≫ p = (f ⊗ₘ 𝟙 B) ≫ u)
    (wr : r ≫ p = (𝟙 A ⊗ₘ g) ≫ u) :
    ∃ z : pair f ⊗ pair g ⟶ pair p, z.Row (inr (), inr ()) (inr ()) (of u) := by
  let b : PairBoundary (MonoidalCategory.tensor C) f g := {
    U := pullback p u
    toI := pullback.snd p u
    left := pullback.lift _ _ wl
    right := pullback.lift _ _ wr
    left_fac := pullback.lift_snd ..
    right_fac := pullback.lift_snd ..
    sq := by
      rw [← cancel_mono (pullback.snd p u), Category.assoc, Category.assoc,
        pullback.lift_snd, pullback.lift_snd]
      exact PairBoundary.sq_comm _ _ _ }
  refine ⟨_, (b.tensorToPair_row_rr.arrComp
    (pairMap_row_right (pullback.condition (f := p) (g := u)))).bend ?_⟩
  exact congrArg of (Category.id_comp u)

end PairExt

open AlgebraicGeometry SFT

section Maps
variable {S : Scheme.{0}} [IsLocallyNoetherian S]
  {X U V D E : SFT S}

lemma diagSwap_row (X : SFT S) :
    (diagSwap X).Row (inr ()) (inr ()) (of (β_ X X).hom) :=
  pairMap_row_right X.diagOffSwap_diagOff

lemma diagAbs_row (X : SFT S) :
    (diagAbs X).Row ((), ()) (inr ()) (of (𝟙 (X ⊗ X))) :=
  ((tensorSingleIso_hom_spot (MonoidalCategory.tensor _) X X _ _).toRow.arrComp
    (pairIn_row_right _)).bend (congrArg of (Category.id_comp _))

lemma diagRel_row {i : D ⟶ X} {j : U ⟶ X} (p : TruePair i j) :
    (diagRel p).Row ((), inr ()) (inr ()) (of (j ⊗ₘ 𝟙 X)) :=
  ((tensorSinglePairIso_hom_spot_inr (MonoidalCategory.tensor _) U i).toRow.arrComp
    (pairMap_row_right _)).bend (congrArg of (Category.id_comp _))

lemma diagRel_abs {i : D ⟶ X} {j : U ⟶ X} (p : TruePair i j) :
    (𝟙 _ ⊗ₘ inCone (singleMap i)) ≫ diagRel p =
      (singleMap j ⊗ₘ 𝟙 _) ≫ diagAbs X :=
  Hom.toPair_ext_row
    (((Hom.Row.id _).arrTensor (pairIn_row_right _)).arrComp (diagRel_row _))
    (((singleMap_zero_row _).arrTensor (Hom.Row.id _)).arrComp (diagAbs_row _))
    (by
      change (𝟙 U ⊗ₘ 𝟙 X) ≫ (j ⊗ₘ 𝟙 X) = (j ⊗ₘ 𝟙 X) ≫ 𝟙 _
      rw [tensorHom_comp_tensorHom, Category.id_comp, Category.id_comp, Category.comp_id])
    (fun _ _ => rfl)

variable {j : U ⟶ X} {k : V ⟶ X} {f : D ⟶ U} {g : E ⟶ V}

lemma exists_diagMix (p : TruePair (g ≫ k) j) (q : TruePair (f ≫ j) k) :
    ∃ z : pair f ⊗ pair g ⟶ pair X.diagOff,
      z.Row (inr (), inr ()) (inr ()) (of (j ⊗ₘ k)) := by
  apply exists_tensor_pair_map
    (l := diagCross _ _ q.disjoint_range.symm)
    (r := diagCross _ _ p.disjoint_range)
  · rw [diagCross_diagOff, tensorHom_comp_tensorHom, Category.id_comp]
  · rw [diagCross_diagOff, tensorHom_comp_tensorHom, Category.id_comp]

def diagMix (p : TruePair (g ≫ k) j) (q : TruePair (f ≫ j) k) :
    pair f ⊗ pair g ⟶ pair X.diagOff :=
  (exists_diagMix p q).choose

lemma diagMix_row (p : TruePair (g ≫ k) j) (q : TruePair (f ≫ j) k) :
    (diagMix p q).Row (inr (), inr ()) (inr ()) (of (j ⊗ₘ k)) :=
  (exists_diagMix p q).choose_spec

def pairPush (g : E ⟶ V) (k : V ⟶ X) :
    pair g ⟶ pair (g ≫ k) :=
  pairMap _ _ (𝟙 E) k (Category.id_comp _)

omit [IsLocallyNoetherian S] in
lemma pairPush_row (g : E ⟶ V) (k : V ⟶ X) :
    (pairPush g k).Row (inr ()) (inr ()) (of k) :=
  pairMap_row_right (Category.id_comp _)

lemma diagMix_rel (p : TruePair (g ≫ k) j) (q : TruePair (f ≫ j) k) :
    (inCone (singleMap f) ⊗ₘ 𝟙 _) ≫ diagMix p q =
      (𝟙 _ ⊗ₘ pairPush g k) ≫ diagRel p := by
  refine Hom.toPair_ext_row
    (((pairIn_row_right _).arrTensor (Hom.Row.id _)).arrComp (diagMix_row _ _))
    (((Hom.Row.id _).arrTensor (pairPush_row _ _)).arrComp (diagRel_row _)) ?_ ?_
  · change (𝟙 U ⊗ₘ 𝟙 V) ≫ (j ⊗ₘ k) = (𝟙 U ⊗ₘ k) ≫ (j ⊗ₘ 𝟙 X)
    simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  · rintro ⟨_,(_ | _)⟩ h
    · exact (one_ne_zero (α := ℤ) h).elim
    · rfl

lemma diagMix_swap (p : TruePair (g ≫ k) j) (q : TruePair (f ≫ j) k) :
    diagMix p q ≫ diagSwap X =
      (β_ _ _).hom ≫ diagMix q p := by
  refine Hom.toPair_ext_row ((diagMix_row _ _).arrComp (diagSwap_row _))
    ((braid_zero_row _ _ rfl).arrComp (diagMix_row _ _))
    (BraidedCategory.braiding_naturality j k) ?_
  rintro ⟨(_ | _),(_ | _)⟩ h
  · exact ((by decide : (2:ℤ) ≠ 0) h).elim
  · exact (one_ne_zero (α := ℤ) h).elim
  · exact (one_ne_zero (α := ℤ) h).elim
  · rfl

end Maps

section Tensors
open scoped TensorProduct
variable [KunB] {K : Type} [Field K] {s : K →+* ℂ}
  {X U V D E : SchFT K} {n a b : ℤ} {j : U ⟶ X} {k : V ⟶ X}

local notation "pb" => pullB (Sp.pt s) ℚ

lemma kun_diagRel_abs {i : D ⟶ X} (p : TruePair i j)
    (θ : (pair X.diagOff).HB (Sp.pt s) ℚ n) (h : a+b=n) :
    TensorProduct.map LinearMap.id (pb b (inCone (singleMap i))) (kunPull θ (diagRel p) h) =
      TensorProduct.map (pb a (singleMap j)) LinearMap.id (kunPull θ (diagAbs X) h) := by
  have := congrArg (fun z => kunPull θ z h) (diagRel_abs p)
  simpa only [kunPull_comp, pullS_id] using this

variable {f : D ⟶ U} {g : E ⟶ V}

lemma kun_diagMix_rel (p : TruePair (g ≫ k) j) (q : TruePair (f ≫ j) k)
    (θ : (pair X.diagOff).HB (Sp.pt s) ℚ n) (h : a+b=n) :
    TensorProduct.map (pb a (inCone (singleMap f))) LinearMap.id (kunPull θ (diagMix p q) h) =
      TensorProduct.map LinearMap.id (pb b (pairPush g k)) (kunPull θ (diagRel p) h) := by
  have := congrArg (fun z => kunPull θ z h) (diagMix_rel p q)
  simpa only [kunPull_comp, pullS_id] using this

lemma kun_diagMix_swap (p : TruePair (g ≫ k) j) (q : TruePair (f ≫ j) k)
    {θ : (pair X.diagOff).HB (Sp.pt s) ℚ n} (sw : pb n (diagSwap X) θ = θ)
    (h : a+b=n) :
    kunPull θ (diagMix p q) h =
      Cx.sign (a*b) • TensorProduct.comm ℚ _ _
        (kunPull θ (diagMix q p) (show b+a=n by omega)) := by
  rw [← kunPull_braiding, ← diagMix_swap, kunPull, kunPull, pullS_comp_apply, sw]

end Tensors

end OAI.NumberTheory.Transcendence.Cell
