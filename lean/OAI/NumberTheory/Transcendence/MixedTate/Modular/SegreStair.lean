module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreTiles
import OAI.NumberTheory.Transcendence.MixedTate.DA.Triangulated
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Square
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Plus
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Full
import OAI.NumberTheory.Transcendence.Geo.Deligne.Detect

/-!
# Constructing the test resolution

A variant of ordered Čech, using binary homotopy pushouts explicitly.
The entire resolution happens over the lattice of opens in the tower.
It augments to finite unions of chart opens and is a weak equivalence
upon evaluation in each stage for DA motives; moreover it only uses
pieces lying under a chart open.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

namespace PTower

open CategoryTheory AlgebraicGeometry Cell DAgm

variable {k : Type} [Field k]
variable {C : Type*} [Category* C]

namespace Push

variable {X Y Z T : Cell C}
variable (f : X ⟶ Y) (g : Z ⟶ T) (a : X ⟶ Z) (b : Y ⟶ T) (w : a ≫ g = f ≫ b)

abbrev po := cone (plus.lift f (-a))

def desc (w : a ≫ g = f ≫ b) : po f a ⟶ T :=
  coneDesc _ (plus.desc b g) (by
    rw [← Category.id_comp (plus.desc b g),← plus.total,Preadditive.add_comp,
      Preadditive.comp_add]
    simp [w])

open FreeAbelianGroup (of)

section
open Sum
def bracket (P R S W : Type) :=
  (Equiv.sumCongr (Equiv.sumAssoc P R S).symm (Equiv.refl W)).trans
    (Equiv.sumAssoc ..)

variable {P R S W : Type}
lemma brP (x : P) : bracket P R S W (inl (inl x)) = inl (inl x) := rfl
lemma brR (x : R) : bracket P R S W (inl (inr (inl x))) = inl (inr x) := rfl
lemma brS (x : S) : bracket P R S W (inl (inr (inr x))) = inr (inl x) := rfl
lemma brW (x : W) : bracket P R S W (inr x) = inr (inr x) := rfl
end
attribute [local simp] brP brR brS brW

def iso : cone (desc f g a b w) ≅ cone (coneMap f g a b w) := by
  unfold po
  refine diagIso
    (bracket X.ι Y.ι Z.ι T.ι)
    (Sum.rec (Sum.rec (fun _ => of (𝟙 _)) (Sum.rec (fun _ => of (𝟙 _)) (fun _ => of (𝟙 _))))
      (fun _ => of (𝟙 _)))
    (Sum.rec (Sum.rec (fun _ => of (𝟙 _)) (Sum.rec (fun _ => of (𝟙 _)) (fun _ => of (𝟙 _))))
      (fun _ => of (𝟙 _))) ?_ ?_ ?_ ?_
  · rintro ((_|(_ | _)) | _) <;> rfl
  · rintro ((_|(_ | _)) | _) ((_|(_ | _)) | _) <;> simp [desc]
  all_goals rintro ((_|(_ | _)) | _) <;> simp [desc]

lemma join_clear : ∃ p : Y ⟶ po f a, Clear0 p := by
  refine ⟨plus.inl Y Z ≫ inCone _, Clear0.comp ?_ ?_⟩
  · intro i hi
    refine ⟨.inl i,hi,𝟙 _,?_,?_⟩
    · simp
    · rintro (j | j) h
      · have : i ≠ j := fun e => h (congrArg _ e.symm)
        simp [ZArrow.delta_of_ne _ this]
      · simp
  · intro i hi
    refine ⟨.inr i,hi,𝟙 _,?_,?_⟩
    · simp
    · rintro (j | j) h
      · simp
      · have : i ≠ j := fun e => h (congrArg _ e.symm)
        simp [ZArrow.delta_of_ne _ this]

lemma desc_clear (xn : ∀ i, 0 ≤ X.deg i) (gb : Clear0 g) (bb : Clear0 b) :
    Clear0 (desc f g a b w) := by
  rintro (i | (i | i)) hi
  · change X.deg i + 1 = 0 at hi
    have := xn i
    omega
  · obtain ⟨j,h,jf,hf⟩ := bb i hi
    exact ⟨j,h,jf,hf.1,hf.2⟩
  · obtain ⟨j,h,jf,hf⟩ := gb i hi
    exact ⟨j,h,jf,hf.1,hf.2⟩

end Push

variable (F : C ⥤ SmFT k) {X Y Z T : Cell C}

def Wk (f : X ⟶ Y) : Prop := IsIso ((Q k).map (mapMap F f))

lemma wk_cone (f : X ⟶ Y) :
    Wk F f ↔ DAgm.Null ((cone f).map F) := by
  rw [Wk,iso_Q_iff]
  exact ⟨Thick.of_iso (mapConeIso F f),Thick.of_iso (mapConeIso F f).symm⟩

lemma wk_desc (f : X ⟶ Y) (g : Z ⟶ T) (a : X ⟶ Z) (b : Y ⟶ T)
    (w : a ≫ g = f ≫ b) (h : Wk F (coneMap f g a b w)) :
    Wk F (Push.desc f g a b w) :=
  (wk_cone ..).mpr (Thick.of_iso (mapIso F (Push.iso ..)) ((wk_cone ..).mp h))

lemma wk_coneMap (f : X ⟶ Y) (g : Z ⟶ T) (a : X ⟶ Z) (b : Y ⟶ T)
    (w : a ≫ g = f ≫ b) (ha : Wk F a) (hb : Wk F b) :
    Wk F (coneMap f g a b w) := by
  rw [wk_cone] at ha hb ⊢
  exact Thick.of_iso ((mapIso F (squareFlip ..)) ≪≫ mapConeIso F _)
    (.cone _ ha hb)

lemma wk_iso (e : X ≅ Y) : Wk F e.hom :=
  ((Q k).mapIso (mapIso F e)).isIso_hom

lemma Wk.trans {F} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Wk (k := k) F f) (hg : Wk F g) : Wk F (f ≫ g) := by
  unfold Wk at *
  rw [mapMap_comp,Functor.map_comp]
  infer_instance

lemma wk_map (G : C ⥤ C) {f : X ⟶ Y} (h : Wk (G ⋙ F) f) :
    Wk F (mapMap G f) := by
  unfold Wk at *
  rw [← isIso_comp_left_iff ((Q k).map (X.mapCompIso G F).hom),
    ← Functor.map_comp, ← mapCompIso_naturality,Functor.map_comp]
  infer_instance

lemma wk_nis {x y z t : C} (f : x ⟶ y) (g : z ⟶ t) (a : x ⟶ z) (b : y ⟶ t)
    (w : a ≫ g = f ≫ b)
    (exc : IsNisExcision (F.map g).base.hom (F.map b).base.hom)
    (pb : IsPullback (F.map a).base.hom (F.map f).base.hom
      (F.map g).base.hom (F.map b).base.hom) :
    Wk F (pairMap f g a b w) := by
  unfold Wk
  rw [← isIso_comp_right_iff _ ((Q k).map (mapPairIso F g).hom),
    ← Functor.map_comp, mapPairIso_naturality,Functor.map_comp,isIso_comp_left_iff]
  exact isIso_nis exc pb

end PTower

namespace PTower

open CategoryTheory AlgebraicGeometry Cell DAgm

variable {k : Type} [Field k] {I J K L : Op k} {F : Op k ⥤ SmFT k}

def MV (F : Op k ⥤ SmFT k) : Prop :=
  ∀ {I J K L : Op k}, I = J ⊓ K → L = J ⊔ K →
  ∀ (f : I ⟶ J) (g : K ⟶ L) (a : I ⟶ K) (b : J ⟶ L),
    IsNisExcision (F.map g).base.hom (F.map b).base.hom ∧
    IsPullback (F.map a).base.hom (F.map f).base.hom
      (F.map g).base.hom (F.map b).base.hom

def capOp (U : Op k) : Op k ⥤ Op k where
  obj X := X ⊓ U
  map f := homOfLE (inf_le_inf (leOfHom f) le_rfl)

def capTo (U : Op k) : capOp U ⟶ 𝟭 _ where
  app _ := homOfLE inf_le_left

lemma MV.cap (h : MV F) (U) : MV (capOp U ⋙ F) := by
  rintro _ J K _ rfl rfl f g a b
  refine h ?_ ?_ ((capOp U).map f) ((capOp U).map g) ((capOp U).map a) ((capOp U).map b)
  · change J ⊓ K ⊓ U = (J ⊓ U) ⊓ (K ⊓ U)
    simp [inf_assoc, inf_left_comm]
  · exact inf_sup_right J K U

lemma fibre_mv (n : ℕ) : MV (fibre k n) := by
  intro I J K L hI hL
  rw [inf_comm] at hI
  rw [sup_comm] at hL
  subst I L
  intro f g a b
  let U := K.val n
  let V := J.val n
  exact ⟨(IsOpenExcision.union U V).isNisExcision,
    isPullback_opens_inf_le (le_sup_left : U ≤ U ⊔ V) le_sup_right⟩

lemma sm_clear {X Y : Op k} (f : X ⟶ Y) : Clear0 (singleMap f) := by
  rintro ⟨⟩ _
  exact ⟨(),rfl,_,Entry.singleMap f⟩

lemma clear0_unique {X : Cell (Op k)} {f g : X ⟶ single I}
    (hf : Clear0 f) (hg : Clear0 g) : f = g := by
  refine row_ext0 (fun _ => rfl) ?_
  intro i hi j
  obtain ⟨⟨⟩,_,_,f⟩ := hf i hi
  obtain ⟨⟨⟩,_,_,g⟩ := hg i hi
  exact f.same g j (Subsingleton.elim ..)

/-- Resolution valid for all evaluations taking lattice operations
to Mayer–Vietoris squares. -/
structure Pack (J : Op k) where
  obj : Cell (Op k)
  nn : ∀ i, 0 ≤ obj.deg i
  small : ∀ i, Small (obj.X i)
  aug : obj ⟶ single J
  clear : Clear0 aug
  weak {F : Op k ⥤ SmFT k} : MV F → Wk F aug

namespace Pack

def basic (hj : Small J) : Pack J where
  obj := single J
  nn _ := le_rfl
  small _ := hj
  aug := 𝟙 _
  clear := .id _
  weak _ := wk_iso _ (Iso.refl _)

variable (K)

/-- Restrict the resolution to a smaller lattice element by intersection. -/
def part (P : Pack J) : Pack (J ⊓ K) where
  obj := P.obj.map (capOp K)
  nn := P.nn
  small i := by
    obtain ⟨a,h⟩ := P.small i
    exact ⟨a,inf_le_left.trans h⟩
  aug := evalArrow (capOp K) P.aug
  clear := (P.clear.map _).comp (by
    rintro ⟨⟩ _
    exact ⟨(),rfl,_,singleIso_entry ..⟩)
  weak h := (wk_map _ _ (P.weak (h.cap K))).trans (wk_iso _ _)

lemma part_arrow (P : Pack J) : ∃ f : (P.part K).obj ⟶ P.obj, Clear0 f := by
  change ∃ f : P.obj.map (capOp K) ⟶ P.obj, _
  refine ⟨P.obj.mapTrans (capTo K) ≫ P.obj.mapIdIso.hom,?_⟩
  intro i hi
  exact ⟨i,hi,_,(Entry.trans P.obj (capTo K) i).comp (Entry.idIso P.obj i)⟩

variable {K}

/-- Glue in one new small lattice element. We need no conditions
on choice of resolution map from the intersection except that
degree-zero cells go to degree-zero cells. -/
lemma glue (hi : I = J ⊓ K) (hl : L = J ⊔ K) (P : Pack J)
    (small : Small K)
    (R : Pack I) (f : R.obj ⟶ P.obj) (cf : Clear0 f) :
    ∃ S : Pack L, ∃ j : P.obj ⟶ S.obj, Clear0 j := by
  let ij : I ⟶ J := homOfLE (by rw [hi]; exact inf_le_left)
  let ik : I ⟶ K := homOfLE (by rw [hi]; exact inf_le_right)
  let jl : J ⟶ L := homOfLE (by rw [hl]; exact le_sup_left)
  let kl : K ⟶ L := homOfLE (by rw [hl]; exact le_sup_right)
  let a := R.aug ≫ singleMap ik
  let b := P.aug ≫ singleMap jl
  have cb : Clear0 b := P.clear.comp (sm_clear jl)
  have w : a ≫ singleMap kl = f ≫ b :=
    clear0_unique ((R.clear.comp (sm_clear ik)).comp (sm_clear kl)) (cf.comp cb)
  refine ⟨⟨Push.po f a,?_,?_,Push.desc f (singleMap kl) a b w,
    Push.desc_clear _ _ _ _ _ R.nn (sm_clear kl) cb,?_⟩,
    Push.join_clear f a⟩
  · rintro (i | (i | i))
    · exact add_nonneg (R.nn i) (by decide : (0:ℤ) ≤ 1)
    · exact P.nn i
    · exact le_rfl
  · rintro (i | (i | i))
    · exact R.small i
    · exact P.small i
    · exact small
  · intro F h
    apply wk_desc
    have e : R.aug ≫ singleMap ij = f ≫ P.aug :=
      clear0_unique (R.clear.comp (sm_clear ij)) (cf.comp P.clear)
    have weak := wk_coneMap F f _ _ _ e (R.weak h) (P.weak h)
    obtain ⟨exc,pb⟩ := h hi hl ij kl ik jl
    have mv := wk_nis F ij kl ik jl (Subsingleton.elim ..) exc pb
    unfold pairMap pair at mv
    have done := weak.trans mv
    rw [coneMap_comp] at done
    exact done

lemma succ_pack {n : ℕ} (P : Pack (spread k n)) :
    ∃ S : Pack (spread k (n+1)), ∃ j : P.obj ⟶ S.obj, Clear0 j := by
  obtain ⟨f,cf⟩ := P.part_arrow (atom k (n+1))
  exact glue rfl rfl P ⟨_,le_rfl⟩ _ f cf

variable (k)

def stairPack : (n : ℕ) → Pack (spread k n)
  | 0 => basic ⟨0, le_rfl⟩
  | n+1 => (stairPack n).succ_pack.choose

lemma stair_arrow {n m : ℕ} (h : n ≤ m) :
    ∃ j : (stairPack k n).obj ⟶ (stairPack k m).obj, Clear0 j := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨_, Clear0.id _⟩
  | succ m _ ih =>
    obtain ⟨i,hi⟩ := ih
    rw [stairPack]
    obtain ⟨j,hj⟩ := (stairPack k m).succ_pack.choose_spec
    exact ⟨i ≫ j,hi.comp hj⟩

end Pack

section

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
variable (H : C ⥤ D) [H.Faithful] [H.Full]

lemma clear_lift (X : Cell D) (Y : X.ι → C)
    (e : (i : X.ι) → H.obj (Y i) ≅ X.X i) :
    ∃ (A : Cell C) (j : A.map H ≅ X), Clear0 j.hom ∧ Clear0 j.inv := by
  refine ⟨_,liftIso H X Y e (fun _ _ => ZArrow.mapZ_surjective H _),
    fun i hi => ⟨i,hi,_,(liftIso_hom_spot ..).toRow⟩,
    fun i hi => ⟨i,hi,_,(liftIso_inv_spot ..).toRow⟩⟩

lemma clear_lift_arrow {A B : Cell C} {f : A.map H ⟶ B.map H} (c : Clear0 f) :
    ∃ g : A ⟶ B, Clear0 g := by
  obtain ⟨g,rfl⟩ := mapMap_surjective H f
  refine ⟨g,fun i hi => ?_⟩
  obtain ⟨j,hj,a,h⟩ := c i hi
  obtain ⟨b,rfl⟩ := H.map_surjective a
  refine ⟨j,hj,b,ZArrow.mapZ_injective H ?_,fun l hl => ZArrow.mapZ_injective H ?_⟩
  · rw [ZArrow.mapZ_of]
    exact h.1
  · rw [ZArrow.mapZ_zero]
    exact h.2 _ hl

end

local instance : (incl k).Full where
  map_surjective f := ⟨homOfLE (leOfHom f), Subsingleton.elim ..⟩

variable (k)

open Pack

lemma piece (n) : ∃ (A : Cell (Pieces k)) (j : A.map (incl k) ≅ (stairPack k n).obj),
    Clear0 j.hom ∧ Clear0 j.inv :=
  clear_lift (incl k) _ (fun i => ⟨_,(stairPack k n).small i⟩) (fun _ => Iso.refl _)

public theorem stair_exists : Nonempty (Stair k) := by
  choose A j cj using piece k
  refine ⟨A,?_,fun n => (j n).hom ≫ (stairPack k n).aug,
    fun n => (cj n).1.comp (stairPack k n).clear,?_⟩
  · intro n m h
    obtain ⟨f,hf⟩ := stair_arrow k h
    exact clear_lift_arrow (incl k) ((cj n).1.comp (hf.comp (cj m).2))
  · intro n
    rw [evalArrow,Functor.map_comp,isIso_comp_right_iff]
    exact (wk_iso _ (j n)).trans ((stairPack k n).weak (fibre_mv n))

end PTower

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre
