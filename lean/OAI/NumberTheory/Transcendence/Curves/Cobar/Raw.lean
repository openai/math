module

public import OAI.NumberTheory.Transcendence.Curves.Cobar.Face
public import OAI.NumberTheory.Transcendence.Curves.DG.Columns
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Face

/-!
# The raw path cell

From the unnormalized path cosimplicial object. We use it for simplex
evaluation and for maps, since all matrices have the simplest possible
form. Later we compare with a normalized cell.

API:
* `cell x y n`, `incl`, `proj`, `baseIso`, `attach`, `lastIso`.
* `map`, `along` over a functor (iso: `change`).
* `frame` presents the cell as a totalization of columns.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cobar

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Cell ZArrow
open FreeAbelianGroup (of)
open Betti (altSum)

section
variable {A : Type*} [Category* A] [Preadditive A] {X Y Z : A} {n : ℕ}

lemma comp_alt (f : X ⟶ Y) (g : Fin n → (Y ⟶ Z)) :
    f ≫ altSum g = altSum (fun i => f ≫ g i) := by simp [altSum, Preadditive.comp_sum, Preadditive.comp_zsmul]

lemma alt_comp (f : Fin n → (X ⟶ Y)) (g : Y ⟶ Z) :
    altSum f ≫ g = altSum (fun i => f i ≫ g) := by simp [altSum, Preadditive.sum_comp, Preadditive.zsmul_comp]

lemma alt_sq (f : Fin n → (X ⟶ Y)) (g : Fin (n+1) → (Y ⟶ Z))
    (h : ∀ a b, a ≤ b → f b ≫ g a.castSucc = f a ≫ g b.succ) :
    altSum f ≫ altSum g = 0 := by
  rw [comp_alt]
  simp_rw [alt_comp]
  exact Betti.altSum_altSum _ h

end

namespace Raw

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]
variable {U V W : C}
variable (x y : 𝟙_ C ⟶ U)
variable (n : ℕ)

/-- One face if k ≤ n. -/
abbrev One (n k : ℕ) := PLift (k ≤ n)
abbrev Idx (n : ℕ) := Σ k, One n k

@[implicit_reducible] def idx {n : ℕ} (k : ℕ) (h : k ≤ n) : Idx n := ⟨k, ⟨h⟩⟩

@[simp] lemma idx_fst {k : ℕ} (h : k ≤ n) : (idx k h).1 = k := rfl

def idxEquiv : Idx n ≃ Fin (n+1) where
  toFun i := ⟨i.1, Nat.lt_succ_of_le i.2.down⟩
  invFun i := idx i.val (Nat.le_of_lt_succ i.isLt)
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (Idx n) :=
  Fintype.ofEquiv (Fin (n+1)) (idxEquiv n).symm

@[implicit_reducible] def data : FaceData C where
  I := One n
  fintype := inferInstanceAs (Fintype (Idx n))
  face i _ := ⟨Nat.le_of_succ_le i.down⟩
  face_face _ _ _ _ := rfl
  X {k} _ := pw U k
  δ _ a := face x y a
  δ_δ _ _ _ h := by simpa only [eqToHom_refl, Category.id_comp] using face_face x y h

abbrev cell : Cell C := (data x y n).cell

def d (k : ℕ) : single (pw U k) ⟶ single (pw U (k+1)) :=
  altSum (fun a => singleMap (face x y a))

@[implicit_reducible] def columns : Columns C where
  X k := single (pw U k)
  d := d x y
  dd _ := alt_sq _ _ (by
    intro a b h
    rw [← singleMap_comp, face_face x y h, singleMap_comp])

lemma cell_X (i : Idx n) : (cell x y n).X i = pw U i.1 := rfl
lemma cell_deg (i : Idx n) : (cell x y n).deg i = -(i.1 : ℤ) := rfl

lemma cell_d_zero (i j : Idx n) (h : i.1 + 1 ≠ j.1) :
    (cell x y n).d i j = 0 :=
  (data x y n).d_deg _ _ h

lemma d_f (k : ℕ) (i j : Unit) : (d x y k).f i j =
    altSum (fun a => of (face x y a)) := by simp [d, altSum, Cell.sum_f]

lemma cell_d_next (k : ℕ) (h : k ≤ n) (h' : k+1 ≤ n) :
    (cell x y n).d (idx k h) (idx (k+1) h') = (d x y k).f () () := by
  rw [d_f]
  refine ((data x y n).d_succ (idx k h) (idx (k+1) h').2).trans (congrArg _ (funext fun a => ?_))
  change comp (delta _ (idx k h) (idx k h)) _ = _
  rw [delta_self, id_comp]; rfl

/-! ## Frame -/

def slot (k : ℕ) : Mat (single (pw U k)) (cell x y n) :=
  ⟨fun _ i => delta (pw U) k i.1⟩

def back (k : ℕ) : Mat (cell x y n) (single (pw U k)) :=
  ⟨fun i _ => delta (pw U) i.1 k⟩

lemma slot_f (k : ℕ) (i : Unit) (j : Idx n) : (slot x y n k).f i j = delta (pw U) k j.1 := rfl
lemma back_f (k : ℕ) (i : Idx n) (j : Unit) : (back x y n k).f i j = delta (pw U) i.1 k := rfl

lemma slot_high (k : ℕ) (h : n < k) : slot x y n k = 0 := Mat.ext fun _ i =>
  delta_of_ne (pw U) (h.trans_le' i.2.down).ne'

lemma slot_comp {k : ℕ} (h : k ≤ n) {T : Cell C} (m : Mat (cell x y n) T)
    (i : Unit) (j : T.ι) :
    (slot x y n k ≫ₘ m).f i j = m.f (idx k h) j := by
  erw [Mat.comp_f, Fintype.sum_eq_single (idx k h)]
  · simp [slot_f]
  intro l hl
  have : k ≠ l.1 := by rintro rfl; exact hl rfl
  simp [slot_f, this]

lemma comp_slot {T : Cell C} {k : ℕ} (m : Mat T (single (pw U k)))
    (i : T.ι) (j : Idx n) :
    (m ≫ₘ slot x y n k).f i j = comp (m.f i ()) (delta (pw U) k j.1) := by
  simp [Mat.comp_f, slot_f]

lemma slot_bd (k : ℕ) :
    (slot x y n k).bd = (d x y k).mat ≫ₘ slot x y n (k+1) := by
  rcases le_or_gt k n with h|h
  · have hz : (single (pw U k)).differential = 0 := rfl
    rw [Mat.bd, hz, Mat.zero_comp, sub_zero]
    ext i j
    rw [slot_comp _ _ _ h, comp_slot, differential_f]
    obtain ⟨l, hj⟩ := j
    by_cases h' : k + 1 = l
    · subst l
      dsimp only
      erw [delta_self, comp_id]
      exact cell_d_next x y n k h hj.down
    · simp only [delta_of_ne _ h', comp_zero]
      exact cell_d_zero _ _ _ _ _ h'
  · rw [slot_high _ _ _ _ h, slot_high _ _ _ _ (by omega)]; simp

lemma back_total :
    ∑ k ∈ Finset.range (n+1), back x y n k ≫ₘ slot x y n k = Mat.ident _ := by
  ext i j
  rw [Mat.sum_f, Finset.sum_eq_single_of_mem i.1
    (Finset.mem_range.mpr (Nat.lt_succ_of_le i.2.down))]
  · erw [comp_slot, back_f, delta_self, id_comp, Mat.ident_f]
    by_cases h : i = j
    · subst j
      rw [delta_self, delta_self]; rfl
    · have h' : i.1 ≠ j.1 := fun e => h ((idxEquiv n).injective (Fin.ext e))
      simp [h, h']
  · intro l _ hl
    simp [comp_slot, back_f, hl.symm]

def frame : Columns.Frame (columns x y) n (cell x y n) where
  o := slot x y n
  p := back x y n
  degree_o k i j h := delta_of_ne (pw U) (by
    rintro rfl
    exact h (sub_zero _))
  degree_p k i j h := delta_of_ne (pw U) (by
    rintro rfl
    exact h (show 0 - -(i.1 : ℤ) = _ by simp))
  bd_o := slot_bd x y n
  o_high := slot_high x y n
  pair_same k h := Mat.ext fun i j => by
    change (slot x y n k ≫ₘ back x y n k).f () () = (Mat.ident (single (pw U k))).f () ()
    rw [slot_comp _ _ _ h, back_f, Mat.ident_f]
    exact (delta_self (pw U) k).trans (delta_self (single (pw U k)).X ()).symm
  pair_ne k l h := by
    change slot x y n k ≫ₘ back x y n l = 0
    rcases le_or_gt k n with hk|hk
    · exact Mat.ext fun _ _ => by simp [slot_comp _ _ _ hk, back_f, h]
    · simp [slot_high _ _ _ _ hk]
  total := back_total x y n

abbrev layer (U : C) (n : ℕ) := (single (pw U n)).shift (-(n : ℤ))

/-- Last column. -/
def incl : layer U n ⟶ cell x y n := (frame x y n).incl

def attach : (cell x y n).shift (-1) ⟶ layer U (n+1) := (frame x y n).attach

def lastIso : cell x y (n+1) ≅ cone (attach x y n) :=
  (frame x y n).lastIso (frame x y (n+1))

def baseIso : cell x y 0 ≅ single (𝟙_ C) := (frame x y 0).baseIso

lemma incl_f (i : Unit) (j : Idx n) :
    (incl x y n).f i j = delta (pw U) n j.1 := by
  change (shiftDn _ _ ≫ₘ slot x y n n).f i j = _
  simp [Mat.comp_f, slot_f]

def proj {n m : ℕ} (h : m ≤ n) : cell x y n ⟶ cell x y m :=
  (frame x y n).project (frame x y m) h

@[reassoc] lemma proj_proj {n m l : ℕ} (h : m ≤ n) (g : l ≤ m) :
    proj x y h ≫ proj x y g = proj x y (g.trans h) :=
  (frame x y n).project_comp _ _ _ _

@[simp] lemma proj_self : proj x y (le_refl n) = 𝟙 _ :=
  (frame x y n).project_self

@[reassoc] lemma incl_lastIso :
    incl x y (n+1) ≫ (lastIso x y n).hom = inCone (attach x y n) :=
  (frame x y n).incl_lastIso _

@[reassoc] lemma lastIso_proj :
    (lastIso x y n).hom ≫ πCone (attach x y n) ≫
      (Columns.Frame.unshift _).hom = proj x y (Nat.le_succ n) :=
  (frame x y n).lastIso_proj _

lemma proj_f {n m : ℕ} (h : m ≤ n) (i : Idx n) (j : Idx m) :
    (proj x y h).f i j = delta (pw U) i.1 j.1 := by
  have e : slot x y n i.1 ≫ₘ (proj x y h).mat = slot x y m i.1 :=
    (frame x y n).o_project (frame x y m) h _
  exact (slot_comp x y n i.2.down (proj x y h).mat () j).symm.trans (congrArg (fun a => a.f () j) e)

def projData {n m : ℕ} (h : m ≤ n) : (data x y n).Hom (data x y m) where
  idx j := ⟨j.down.trans h⟩
  face_idx _ _ := rfl
  map := fun _ => 𝟙 _
  comm _ _ := by rw [eqToHom_refl, Category.id_comp, Category.id_comp, Category.comp_id]; rfl

lemma projData_cellHom {n m : ℕ} (h : m ≤ n) : (projData x y h).cellHom = proj x y h := by
  ext i j
  rw [FaceData.Hom.cellHom_f, FaceData.spot, proj_f]
  let t := idx j.1 (j.2.down.trans h)
  change comp (delta (data x y n).obj i t) (of (𝟙 _)) = delta (pw U) i.1 t.1
  rw [comp_id]
  by_cases e : i = t
  · subst i; rw [delta_self, delta_self]; rfl
  · rw [delta_of_ne _ e, delta_of_ne _ (fun (h : i.1 = t.1) => e ((idxEquiv n).injective (Fin.ext h)))]

/-! ## Pointed maps -/

variable {x y}
section

variable {x' y' : 𝟙_ C ⟶ V}
variable (f : U ⟶ V) (hx : x ≫ f = x') (hy : y ≫ f = y')

include hx hy

lemma map_comm (k : ℕ) :
    singleMap (pwMap f k) ≫ d x' y' k = d x y k ≫ singleMap (pwMap f (k+1)) := by
  unfold d
  rw [comp_alt, alt_comp]
  simp_rw [← singleMap_comp, face_pwMap f hx hy]

def map (hx : x ≫ f = x') (hy : y ≫ f = y') : cell x y n ⟶ cell x' y' n :=
  (frame x y n).mapTo (frame x' y' n) (fun k => singleMap (pwMap f k)) (map_comm f hx hy)

lemma slot_map (k : ℕ) :
    slot x y n k ≫ₘ (map n f hx hy).mat =
      (singleMap (pwMap f k)).mat ≫ₘ slot x' y' n k :=
  (frame x y n).o_mapTo _ _ (map_comm f hx hy) _

lemma map_f (i j : Idx n) :
    (map n f hx hy).f i j =
      comp (of (pwMap f i.1)) (delta (pw V) i.1 j.1) := by
  refine (slot_comp x y n i.2.down (map n f hx hy).mat () j).symm.trans ?_
  rw [slot_map, comp_slot]
  rfl

@[reassoc] lemma map_proj {m : ℕ} (h : m ≤ n) :
    map n f hx hy ≫ proj x' y' h = proj x y h ≫ map m f hx hy :=
  (frame x y n).mapTo_project (frame x' y' n) _ (map_comm f hx hy) _ _ _

@[reassoc] lemma incl_map :
    incl x y n ≫ map n f hx hy =
      shiftMap (singleMap (pwMap f n)) _ ≫ incl x' y' n :=
  (frame x y n).incl_mapTo (frame x' y' n) _ (map_comm f hx hy)

@[reassoc] lemma map_attach :
    shiftMap (map n f hx hy) (-1) ≫ attach x' y' n =
      attach x y n ≫ shiftMap (singleMap (pwMap f (n+1))) _ :=
  (frame x y n).mapTo_attach (frame x' y' n) _ (map_comm f hx hy)

lemma map_baseIso :
    map 0 f hx hy ≫ (baseIso x' y').hom = (baseIso x y).hom := by
  refine ((frame x y 0).baseIso_naturality (frame x' y' 0) _ (map_comm f hx hy)).trans ?_
  erw [pwMap_zero, singleMap_id, Category.comp_id]
  rfl

lemma map_f_off {i j : Idx n} (h : i ≠ j) : (map n f hx hy).f i j = 0 := by
  have e : i.1 ≠ j.1 := fun e => h ((idxEquiv n).injective (Fin.ext e))
  simp [map_f, e]

lemma map_spot (i : Idx n) :
    (map n f hx hy).Spot i i (of (pwMap f i.1)) :=
  ⟨⟨by simp [map_f], fun _ h => map_f_off n f hx hy h.symm⟩, fun _ h => map_f_off n f hx hy h⟩

end

lemma map_id (x y : 𝟙_ C ⟶ U) (n : ℕ) :
    map n (𝟙 U) (Category.comp_id x) (Category.comp_id y) = 𝟙 _ :=
  Hom.ext fun i => (map_spot ..).unique (by rw [pwMap_id]; exact Hom.Row.id ..)

lemma map_comp {x' y' : 𝟙_ C ⟶ V} {x'' y'' : 𝟙_ C ⟶ W}
    (f : U ⟶ V) (g : V ⟶ W) (hx : x ≫ f = x') (hy : y ≫ f = y')
    (hx' : x' ≫ g = x'') (hy' : y' ≫ g = y'') :
    map n f hx hy ≫ map n g hx' hy' =
      map n (f ≫ g) (by rw [← Category.assoc, hx, hx']) (by rw [← Category.assoc, hy, hy']) := by
  apply Hom.ext
  intro i
  apply ((map_spot n f hx hy i).comp (map_spot n g hx' hy' i)).unique
  erw [of_comp_of, ← pwMap_comp]
  apply Hom.Spot.toRow
  apply map_spot

/-! ## Change of category -/

variable {D : Type*} [Category* D] [CartesianMonoidalCategory D]
variable (F : C ⥤ D)
variable {Y : D} {x' y' : 𝟙_ D ⟶ Y}
variable (f : F.obj U ⟶ Y)

variable (hx : F.map x ≫ f = toUnit _ ≫ x') (hy : F.map y ≫ f = toUnit _ ≫ y')

include hx hy

lemma along_comm (i j : Idx n) :
    comp (of (pwAlong F f i.1)) ((cell x' y' n).d i j) =
      comp (mapZ F ((cell x y n).d i j)) (of (pwAlong F f j.1)) := by
  by_cases h : i.1 + 1 = j.1
  · obtain ⟨k, hi⟩ := i
    obtain ⟨l, hj⟩ := j
    change k + 1 = l at h
    subst l
    erw [cell_d_next _ _ _ k hi.down hj.down, cell_d_next _ _ _ k hi.down hj.down,
      d_f, d_f]
    simp [altSum, mapZ_sum, comp_sum, sum_comp, face_pwAlong F f hx hy]
  · simp [cell_d_zero _ _ _ _ _ h]

def along (hx : F.map x ≫ f = toUnit _ ≫ x') (hy : F.map y ≫ f = toUnit _ ≫ y') :
    (cell x y n).map F ⟶ cell x' y' n :=
  diag (Equiv.refl (Idx n)) (fun i => of (pwAlong F f i.1)) (fun _ => rfl)
    (along_comm n F f hx hy)

lemma along_spot (i : Idx n) :
    (along n F f hx hy).Spot i i (of (pwAlong F f i.1)) :=
  diag_spot (A := (cell x y n).map F) (B := cell x' y' n)
    (Equiv.refl (Idx n)) (fun i => of (pwAlong F f i.1)) _ (along_comm n F f hx hy) i

variable [F.Monoidal] [IsIso f]

/-- Change of category along a product-preserving functor. -/
def change (hx : F.map x ≫ f = toUnit _ ≫ x') (hy : F.map y ≫ f = toUnit _ ≫ y') :
    (cell x y n).map F ≅ cell x' y' n :=
  diagIso (Equiv.refl (Idx n)) (fun i => of (pwAlong F f i.1))
    (fun i => of (@inv _ _ (F.obj (pw U i.1)) (pw Y i.1) (pwAlong F f i.1) _)) (fun _ => rfl) (along_comm n F f hx hy)
    (fun _ => by erw [of_comp_of, IsIso.hom_inv_id])
    (fun _ => by erw [of_comp_of, IsIso.inv_hom_id])

lemma change_hom : (change n F f hx hy).hom = along n F f hx hy := rfl

lemma change_inv_spot (i : Idx n) :
    (change n F f hx hy).inv.Spot i i (of (@inv _ _ (F.obj (pw U i.1)) (pw Y i.1) (pwAlong F f i.1) _)) := by
  unfold change
  exact diagIso_inv_spot (A := (cell x y n).map F) (B := cell x' y' n)
    (Equiv.refl _) _ _ _ _ _ _ i

end Raw
end OAI.NumberTheory.Transcendence.Curves.Cobar
