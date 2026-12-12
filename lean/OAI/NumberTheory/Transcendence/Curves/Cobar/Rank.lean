module

public import OAI.NumberTheory.Transcendence.Curves.Cobar.API
public import OAI.NumberTheory.Transcendence.Curves.Paths.PathBasis
public import OAI.NumberTheory.Transcendence.Curves.Paths.VanishSpec
public import OAI.NumberTheory.Transcendence.Geo.Betti.KunB
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Cartesian

import OAI.NumberTheory.Transcendence.MixedTate.MT.Pointed
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Local
import OAI.NumberTheory.Transcendence.Curves.Paths.BasisSpec
import OAI.NumberTheory.Transcendence.Geo.Betti.Path

/-!
# Betti ranks of the path cells

For a smooth affine curve with analytic path basis indexed by α:
the normalized cell has Betti cohomology concentrated in degree zero,
where the dimension is the number of words. It maps to the raw cell,
inducing iso on degree zero.

The normalized cell lives on smooth varieties; we do comparisons after
forgetting smoothness.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Curves.Cobar

open Cell

section

open Module (finrank)

variable {S : Scheme.{0}} {s : S.pt ℂ} {R : Type} [Field R]
  {X Y : Cell (SFT S)} {b c : ℕ} {i j r : ℤ} {p : Prop}

/-- Uniform treatment of exact and upper-bound statements. -/
structure Profile (s : S.pt ℂ) (R : Type) [Field R] (p : Prop)
    (X : Cell (SFT S)) (i : ℤ) (b : ℕ) : Prop where
  vanish {j : ℤ} (hj : j ≠ i) (hp : ¬p → i < j) : Subsingleton (X.HB s R j)
  le : finrank R (X.HB s R i) ≤ b
  ge (hp : p) : b ≤ finrank R (X.HB s R i)

namespace Profile

lemma high (h : Profile s R p X i b) (hj : i < j) :
    Subsingleton (X.HB s R j) := h.vanish hj.ne' (fun _ => hj)

lemma ofIso (e : X ≅ Y) (h : Profile s R p Y i b) :
    Profile s R p X i b where
  vanish hj hp := by
    have := h.vanish hj hp
    exact (pullBIso s R _ e).surjective.subsingleton
  le := by rw [← (pullBIso s R _ e).finrank_eq]; exact h.le
  ge hp := by rw [← (pullBIso s R _ e).finrank_eq]; exact h.ge hp

lemma unit : Profile s R p (𝟙_ _) 0 1 := by
  have e : finrank R ((single (SFT.base S)).HB s R 0) = 1 := by
    rw [← (unitB s R).finrank_eq, Module.finrank_self]
  exact ⟨fun hj _ => hb_base_subsingleton s R hj, e.le, fun _ => e.ge⟩

lemma shift (eq : r + i = j) (h : Profile s R p X i b) :
    Profile s R p (X.shift r) j b where
  vanish {k} hk hp := by
    have := h.vanish (j := k-r) (by omega) (by intro q; specialize hp q; omega)
    exact (shiftB X s R (add_sub_cancel r k)).injective.subsingleton
  le := by rw [(shiftB X s R eq).finrank_eq]; exact h.le
  ge hp := by rw [(shiftB X s R eq).finrank_eq]; exact h.ge hp

lemma tensor [KunB] (h : Profile s R p X i b) (h' : Profile s R p Y j c) :
    Profile s R p (X ⊗ Y) (i+j) (b*c) := by
  have he := (LinearEquiv.ofBijective _
    (kunιB_bijective s R X Y (show i+j=_ from rfl) (by
      intro a d had ha
      rcases lt_or_gt_of_ne ha with hl|hg
      · have := h'.high (j := d) (by omega)
        infer_instance
      · have := h.high hg
        infer_instance))).finrank_eq.symm
  rw [Module.finrank_tensorProduct] at he
  refine ⟨?_, he.le.trans (Nat.mul_le_mul h.le h'.le),
    fun hp => (Nat.mul_le_mul (h.ge hp) (h'.ge hp)).trans he.ge⟩
  intro k hk hp
  apply kunB_subsingleton
  intro a d had
  by_cases ha : i < a
  · have := h.high ha
    infer_instance
  by_cases hd : j < d
  · have := h'.high hd
    infer_instance
  have hpp : p := by by_contra hn; specialize hp hn; omega
  by_cases ea : a = i
  · have := h'.vanish (j := d) (by omega) (by tauto)
    infer_instance
  · have := h.vanish ea (by tauto)
    infer_instance

lemma cone [HBFinite] (f : X ⟶ Y) (eq : i + 1 = j)
    (h : Profile s R p X i b) (h' : Profile s R p Y j c) :
    Profile s R p (cone f) j (b+c) := by
  let g := pullB s R j (inCone f)
  let d := δB s R f eq
  have he : Function.Exact d g := exact_δS_pullS _ _ _ eq
  have hs : Function.Surjective g := by
    have := h.high (j := j) (by omega)
    exact fun y => (exact_pullS_pullS (SFT.anFunctor s) R f j y).mp (Subsingleton.elim ..)
  have hr := g.finrank_range_add_finrank_ker
  rw [he.linearMap_ker_eq, LinearMap.range_eq_top.mpr hs, finrank_top, add_comm] at hr
  refine ⟨?_,hr.ge.trans (Nat.add_le_add (d.finrank_range_le.trans h.le) h'.le),?_⟩
  · intro k hk hp
    have := h'.vanish hk hp
    have := h.vanish (j := k-1) (by omega) (by intro hn; specialize hp hn; omega)
    refine subsingleton_of_forall_eq 0 ?_
    intro z
    obtain ⟨a, rfl⟩ := (exact_δS_pullS (SFT.anFunctor s) R f (sub_add_cancel k 1) z).mp
      (Subsingleton.elim ..)
    rw [Subsingleton.elim a 0, map_zero]
  · intro hp
    have hin : Function.Injective d := by
      have := h'.vanish (j := i) (by omega) (by tauto)
      refine (injective_iff_map_eq_zero d).mpr fun z hz => ?_
      obtain ⟨a, rfl⟩ := (exact_pullS_δS (SFT.anFunctor s) R f eq z).mp hz
      rw [Subsingleton.elim a 0, map_zero]
    rw [LinearMap.finrank_range_of_inj hin] at hr
    exact (Nat.add_le_add (h.ge hp) (h'.ge hp)).trans hr.le

end Profile
end

/-! ## Rank inductions -/

variable {α : Type} [Finite α]

private lemma card_zero : Nat.card (Word α 0) = 1 := by
  let := Fintype.ofFinite α
  simp [Nat.card_eq_fintype_card,Word.card]

private lemma card_step (n : ℕ) :
    Nat.card (Word α (n+1)) = Nat.card (Word α n) + Nat.card α ^ (n+1) := by
  let := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card,Word.card]
  rw [Fin.sum_univ_castSucc]
  rfl

variable {k : Type} [Field k]
local notation "F" => SmFT.forget k

section

variable {s : (Sp k).pt ℂ} {R : Type} [Field R]
variable [KunB]

namespace Raw

variable {U : SchFT k}

omit [Finite α] in
lemma profile_pw (h : Profile s R False (single U) 1 (Nat.card α)) (n : ℕ) :
    Profile s R False (single (pw U n)) n (Nat.card α ^ n) := by
  induction n with
  | zero => rw [Nat.cast_zero, pow_zero]; exact Profile.unit
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    exact Profile.ofIso (tensorSingleIso (MonoidalCategory.tensor (SchFT k)) _ _).symm
      (ih.tensor h)

lemma profile [HBFinite] (x y : 𝟙_ _ ⟶ U)
    (h : Profile s R False (single U) 1 (Nat.card α)) (n : ℕ) :
    Profile s R False (cell x y n) 0 (Nat.card (Word α n)) := by
  induction n with
  | zero => rw [card_zero]; exact Profile.ofIso (baseIso x y) Profile.unit
  | succ n ih =>
    rw [card_step]
    exact Profile.ofIso (lastIso x y n) (.cone _ (show (-1:ℤ)+1=0 from rfl)
      (ih.shift (add_zero (-1))) ((profile_pw h (n+1)).shift (neg_add_cancel _)))

end Raw

variable {U : SmFT k} (x y : 𝟙_ _ ⟶ U)

omit [Finite α] in
lemma profile_block (h : Profile s R True (pair ((F).map x)) 1 (Nat.card α)) (n : ℕ) :
    Profile s R True ((block x n).map F) n (Nat.card α ^ n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, pow_zero]
    exact Profile.ofIso (Functor.Monoidal.εIso (mapFunctor F)).symm Profile.unit
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    exact Profile.ofIso (Functor.Monoidal.μIso (mapFunctor F) (block x n) (pair x)).symm
      (ih.tensor (.ofIso (mapPairIso F x) h))

omit [Finite α] in
lemma profile_layer (h : Profile s R True (pair ((F).map x)) 1 (Nat.card α)) (n : ℕ) :
    Profile s R True ((layer x n (point y)).map F) 0 (Nat.card α ^ n) :=
  .ofIso (mapShiftIso _ F _) (.shift (neg_add_cancel _)
    (.ofIso ((mapFunctor F).mapIso (pointL y _)) (profile_block x h n)))

lemma profile_path [HBFinite]
    (h : Profile s R True (pair ((F).map x)) 1 (Nat.card α)) (n : ℕ) :
    Profile s R True ((path x y n).map F) 0 (Nat.card (Word α n)) := by
  induction n with
  | zero =>
    rw [card_zero]
    exact Profile.ofIso
      ((mapFunctor F).mapIso (baseIso x (point y) ≪≫ pointIso y) ≪≫
        (Functor.Monoidal.εIso (mapFunctor F)).symm) Profile.unit
  | succ n ih =>
    rw [card_step]
    exact Profile.ofIso ((mapFunctor F).mapIso (lastIso x n (point y)) ≪≫ mapConeIso F _)
      (.cone _ (show (-1:ℤ)+1=0 from rfl)
        (.ofIso (mapShiftIso _ F _) (ih.shift (add_zero _))) (profile_layer x y h (n+1)))

end

/-! ## Comparing raw and normalized -/

section

variable {U : SmFT k} (x y : 𝟙_ _ ⟶ U) (n : ℕ)

open CartesianMonoidalCategory

def rawForgetIso :
    (Raw.cell x y n).map F ≅ Raw.cell ((F).map x) ((F).map y) n := by
  have e : toUnit ((F).obj (𝟙_ _)) = 𝟙 (𝟙_ (SchFT k)) := toUnit_unique ..
  exact Raw.change n F (𝟙 _)
    (by rw [e]; exact (Category.comp_id _).trans (Category.id_comp _).symm)
    (by rw [e]; exact (Category.comp_id _).trans (Category.id_comp _).symm)

def forgetToRaw :
    (path x y n).map F ⟶ Raw.cell ((F).map x) ((F).map y) n :=
  mapMap F (toRaw x y n) ≫ (rawForgetIso x y n).hom

def forgetOfRaw :
    Raw.cell ((F).map x) ((F).map y) n ⟶ (path x y n).map F :=
  (rawForgetIso x y n).inv ≫ mapMap F (ofRaw x y n)

lemma _root_.OAI.NumberTheory.Transcendence.Cell.Homotopic.mapMap {C D : Type*} [Category* C] [Category* D]
    {A B : Cell C} {f g : A ⟶ B} (h : Homotopic f g) (G : C ⥤ D) :
    Homotopic (mapMap G f) (mapMap G g) := (mapDG G).homotopic h

lemma forget_retract : Homotopic (𝟙 _) (forgetToRaw x y n ≫ forgetOfRaw x y n) := by
  rw [forgetToRaw, forgetOfRaw, Category.assoc, Iso.hom_inv_id_assoc,
    ← mapMap_comp, ← mapMap_id]
  exact (raw_retract x y n).mapMap F

variable {s : (Sp k).pt ℂ} {R : Type}

lemma left_inv_forget [Ring R] (i : ℤ) : Function.LeftInverse
    (pullB s R i (forgetToRaw x y n)) (pullB s R i (forgetOfRaw x y n)) := by
  intro z
  unfold pullB
  rw [← pullS_comp_apply, pullS_apply, ← (forget_retract x y n).pull_H,
    ← pullS_apply, pullS_id]
  rfl

lemma right_inv_forget [KunB] [HBFinite] [Field R]
    (h : Profile s R False (single ((F).obj U)) 1 (Nat.card α))
    (h' : Profile s R True (pair ((F).map x)) 1 (Nat.card α)) :
    Function.LeftInverse (pullB s R 0 (forgetOfRaw x y n))
      (pullB s R 0 (forgetToRaw x y n)) := by
  have hl := left_inv_forget (s := s) (R := R) x y n 0
  have hr := LinearMap.finrank_le_finrank_of_surjective hl.surjective
  have hs := (Raw.profile ((F).map x) ((F).map y) h n).le.trans
    ((profile_path x y h' n).ge trivial)
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hs.antisymm hr)).mpr hl.surjective
  intro z
  exact hi (hl _)

end

/-! ## Applying to curves -/

private def charBridge {X : Type} [TopologicalSpace X] (x : X) :
    (Additive (FundamentalGroup X x) →+ ℂ) ≃ₗ[ℂ] LoopChar x where
  toFun f := LoopChar.mk (fun p => f (Additive.ofMul p)) (by
    intro p q
    exact (map_add f (@Additive.ofMul (FundamentalGroup X x) q)
      (@Additive.ofMul (FundamentalGroup X x) p)).trans (add_comm ..))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := MonoidHom.toAdditiveLeft g.hom
  left_inv _ := rfl
  right_inv _ := rfl

namespace Curve

variable {s : k →+* ℂ} {A : Type} [CommRing A] [Algebra k A] [SmoothCurve k A]
  (b : PathBasis (Sol s A) α) (pt : Sol s A)

include b pt

open Module (finrank)

lemma rank_one : finrank ℂ ((single (SFT.aff k A)).HB (Sp.pt s) ℂ 1) = Nat.card α := by
  have : PathConnectedSpace (Sol s A) := ⟨⟨pt⟩, b.joined⟩
  let f := Sol.affPtHomeo s A
  have e : Betti.cohom ℂ ((SFT.aff k A).pt (Sp.pt s)) 1 ≃ₗ[ℂ] LoopChar pt :=
    LinearEquiv.ofBijective (Betti.pullH ℂ f 1) (Betti.pull_qiso_of_homeo _ f.isHomeomorph 1)
      ≪≫ₗ Betti.characterEquiv pt ≪≫ₗ charBridge pt
  rw [(singleB _ _ _ _).finrank_eq,e.finrank_eq,b.finrank_loopChar]

variable [CurveVanish]

lemma profile_single : Profile (Sp.pt s) ℂ False (single (SFT.aff k A)) 1 (Nat.card α) where
  vanish _ hp := CurveVanish.single s A ℂ (hp not_false)
  le := (rank_one b pt).le
  ge _ := (rank_one b pt).ge

lemma profile_pair (x : 𝟙_ _ ⟶ SFT.aff k A) :
    Profile (Sp.pt s) ℂ True (pair x) 1 (Nat.card α) := by
  have e := (LinearEquiv.ofBijective _
    (bijective_pullB_inCone_point (Sp.pt s) ℂ x one_ne_zero)).finrank_eq.trans (rank_one b pt)
  refine ⟨?_,e.le,fun _ => e.ge⟩
  intro j hj _
  rcases lt_trichotomy j 0 with h|rfl|h
  · exact hb_pair_point_subsingleton_neg _ _ _ h
  · have : PathConnectedSpace (Sol s A) := ⟨⟨pt⟩, b.joined⟩
    have := (Sol.affPtHomeo s A).surjective.pathConnectedSpace (Sol.affPtHomeo s A).continuous
    exact hb_pair_point_subsingleton_zero ..
  · have := (profile_single b pt).high (j := j) (by omega)
    exact (injective_pullB_inCone_point (Sp.pt s) ℂ x j).subsingleton

end Curve

end OAI.NumberTheory.Transcendence.Curves.Cobar
