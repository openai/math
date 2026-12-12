module

public import OAI.NumberTheory.Transcendence.Curves.Cobar.Normalize

/-!
# Relative cobar API

In a Cartesian monoidal category C and for a point x of U, we have for
each cutoff n the DG functor `functor x n` from cells over U to cells in C.
Think of this as an approximation to the derived fiber at x. There is
a map to the ordinary forgetful functor (`head`).

* `obj`, `map`, `proj` (one step), `project` (many), `head`;
  `baseIso`, `layer`, `incl`, `attach`, `lastIso`.
* `start` over x, DG natural.
* `contract` on the universal path object (identity over U).
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace OAI.NumberTheory.Transcendence.Cell

lemma natural_rightUnitor (C : Type*) [Category* C] [MonoidalCategory C] :
    DGF.Natural (tensorRightDG (MonoidalCategory.tensor C) (𝟙_ (Cell C))) (DGF.id C)
      (fun A => (ρ_ A).hom) :=
  DGF.Natural.comp (natural_tensorSingleRight (MonoidalCategory.tensor C) (𝟙_ C))
    (DGF.Natural.comp (mapTrans_natural unitR.hom) mapIdIso_natural)

lemma DGF.Natural.fromInv {C D : Type*} [Category* C] [Category* D]
    {F G : DGF C D} (e : ∀ X, F.obj X ≅ G.obj X)
    (h : Natural G F (fun X => (e X).inv)) :
    Natural F G (fun X => (e X).hom) :=
  Natural.inv (fun X => (e X).symm) h

lemma ColumnsDG.baseIso_hom {C D : Type*} [Category* C] [Category* D] (K : ColumnsDG C D) :
    DGF.Natural (K.total 0) (K.F 0) (fun X => (K.frame 0 X).baseIso.hom) :=
  DGF.Natural.fromInv _ K.natural_baseIso


lemma Columns.Frame.incl_map {C : Type*} [Category* C] {L K : Columns C} {n : ℕ}
    {A B : Cell C} (t : L.Frame n A) (u : K.Frame n B)
    {f : A ⟶ B} {g : L.X n ⟶ K.X n} (h : t.o n ≫ₘ f.mat = g.mat ≫ₘ u.o n) :
    t.incl ≫ f = shiftMap g _ ≫ u.incl := by
  apply Hom.mat_injective
  rw [Hom.comp_mat, t.incl_mat, Mat.assoc, h, Hom.comp_mat, u.incl_mat,
    shiftMap_mat, Mat.assoc, Mat.assoc, shiftUp_shiftDn_assoc]

end OAI.NumberTheory.Transcendence.Cell

namespace OAI.NumberTheory.Transcendence.Curves.Cobar

open Cell

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]
variable {U : C} (x : 𝟙_ C ⟶ U) (n : ℕ)
variable (X : Cell (Over U)) {Y Z : Cell (Over U)}

section
variable {X}

def map (f : X ⟶ Y) : obj x n X ⟶ obj x n Y := (functor x n).mapHom f

@[simp] lemma map_id : map x n (𝟙 X) = 𝟙 _ := DGF.mapHom_id ..

lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    map x n (f ≫ g) = map x n f ≫ map x n g :=
  DGF.mapHom_comp ..

instance (f : X ⟶ Y) [IsIso f] : IsIso (map x n f) :=
  inferInstanceAs (IsIso ((functor x n).functor.map f))

lemma map_frame (f : X ⟶ Y) :
    map x n f = (frame x n X).mapTo (frame x n Y) (fun k => forgetMap f ▷ block x k)
      (fun k => DGF.Natural.comm ((columns x).natural k) f) :=
  (columns x).mapHom n f

lemma o_map (f : X ⟶ Y) (k : ℕ) :
    (frame x n X).o k ≫ₘ (map x n f).mat =
      (forgetMap f ▷ block x k).mat ≫ₘ (frame x n Y).o k := by
  calc
    _ = (frame x n X).o k ≫ₘ
        ((frame x n X).mapTo (frame x n Y) (fun i => forgetMap f ▷ block x i)
          (fun i => DGF.Natural.comm ((columns x).natural i) f)).mat :=
      congrArg (fun a => (frame x n X).o k ≫ₘ a.mat) (map_frame x n f)
    _ = _ := Columns.Frame.o_mapTo _ _ _ _ _

end

section
variable {n} {m : ℕ}

def project (h : m ≤ n) (X : Cell (Over U)) : obj x n X ⟶ obj x m X :=
  (frame x n X).project (frame x m X) h

lemma natural_project (h : m ≤ n) :
    DGF.Natural (functor x n) (functor x m) (project x h) :=
  (columns x).natural_project _ _ h

@[reassoc] lemma map_project {X} (f : X ⟶ Y) (h : m ≤ n) :
    map x n f ≫ project x h Y = project x h X ≫ map x m f :=
  DGF.Natural.comm (natural_project x h) f

@[simp] lemma project_self : project x (le_refl n) X = 𝟙 _ :=
  (frame x n X).project_self

@[reassoc] lemma project_project {l} (h : m ≤ n) (g : l ≤ m) :
    project x h X ≫ project x g X = project x (g.trans h) X :=
  (frame x n X).project_comp ..

lemma o_project (h : m ≤ n) (k : ℕ) :
    (frame x n X).o k ≫ₘ (project x h X).mat = (frame x m X).o k :=
  Columns.Frame.o_project ..

end

abbrev proj := project x (Nat.le_succ n)

/-- Zeroth truncation is forgetful. -/
def baseIso : obj x 0 X ≅ forget X :=
  (frame x 0 X).baseIso ≪≫ ρ_ _

lemma natural_baseIso :
    DGF.Natural (functor x 0) (mapDG (Over.forget U)) (fun X => (baseIso x X).hom) := by
  exact DGF.Natural.comp (columns x).baseIso_hom (DGF.Natural.whiskerLeft (natural_rightUnitor C) (mapDG (Over.forget U)))

@[reassoc] lemma baseIso_naturality {X} (f : X ⟶ Y) :
    map x 0 f ≫ (baseIso x Y).hom = (baseIso x X).hom ≫ forgetMap f :=
  DGF.Natural.comm (natural_baseIso x) f

def head : obj x n X ⟶ forget X :=
  project x (Nat.zero_le n) X ≫ (baseIso x X).hom

lemma head_zero : head x 0 X = (baseIso x X).hom := by simp [head]

instance headZeroIso : IsIso (head x 0 X) := by rw [head_zero]; infer_instance

@[reassoc] lemma project_head {m} (h : m ≤ n) :
    project x h X ≫ head x m X = head x n X := by simp [head, project_project_assoc]

lemma natural_head :
    DGF.Natural (functor x n) (mapDG (Over.forget U)) (head x n) :=
  DGF.Natural.comp (natural_project x (Nat.zero_le n)) (natural_baseIso x)

@[reassoc] lemma map_head {X} (f : X ⟶ Y) :
    map x n f ≫ head x n Y = head x n X ≫ forgetMap f :=
  DGF.Natural.comm (natural_head x n) f

private lemma o_head_aux (k : ℕ) :
    (frame x n X).o k ≫ₘ (head x n X).mat =
      (Columns.Frame.base ((columns x).col X)).o k ≫ₘ (ρ_ (forget X)).hom.mat := by
  rw [head, baseIso, Iso.trans_hom, Hom.comp_mat, Mat.assoc_of (o_project ..),
    Hom.comp_mat, ← Mat.assoc]
  exact congrArg (fun m => m ≫ₘ (ρ_ (forget X)).hom.mat)
    ((frame x 0 X).o_project (Columns.Frame.base _) le_rfl k)

lemma o_head :
    (frame x n X).o 0 ≫ₘ (head x n X).mat = (ρ_ (forget X)).hom.mat := by
  rw [o_head_aux, Columns.Frame.base_o_zero, Mat.ident_comp]

lemma o_head_succ (k : ℕ) : (frame x n X).o (k+1) ≫ₘ (head x n X).mat = 0 := by
  rw [o_head_aux, Columns.Frame.o_high _ _ (Nat.zero_lt_succ _), Mat.zero_comp]

/-! ## Layers -/

abbrev layer := (col x X n).shift (-(n : ℤ))

def incl : layer x n X ⟶ obj x n X := (frame x n X).incl

def attach : (obj x n X).shift (-1) ⟶ layer x (n+1) X := (frame x n X).attach

def lastIso : obj x (n+1) X ≅ cone (attach x n X) :=
  (frame x n X).lastIso (frame x (n+1) X)

@[reassoc] lemma incl_lastIso :
    incl x (n+1) X ≫ (lastIso x n X).hom = inCone (attach x n X) :=
  (frame x n X).incl_lastIso _

@[reassoc] lemma lastIso_proj :
    (lastIso x n X).hom ≫ πCone (attach x n X) ≫
      (Columns.Frame.unshift _).hom = proj x n X :=
  (frame x n X).lastIso_proj _

@[reassoc] lemma incl_map {X} (f : X ⟶ Y) :
    incl x n X ≫ map x n f = shiftMap (forgetMap f ▷ block x n) _ ≫ incl x n Y := by
  rw [map_frame]
  exact (frame x n X).incl_mapTo ..

@[reassoc] lemma map_attach {X} (f : X ⟶ Y) :
    shiftMap (map x n f) (-1) ≫ attach x n Y =
      attach x n X ≫ shiftMap (forgetMap f ▷ block x (n+1)) _ := by
  rw [map_frame]
  exact (frame x n X).mapTo_attach ..

instance : IsIso (incl x 0 X) := by
  have e : incl x 0 X = (shiftZeroIso _).hom ≫ (frame x 0 X).baseIso.inv := by
    apply Hom.mat_injective
    erw [incl, Columns.Frame.incl_mat, Hom.comp_mat, Columns.Frame.baseIso_inv]; rfl
  rw [e]
  exact inferInstanceAs (IsIso ((shiftZeroIso _).hom ≫ (frame x 0 X).baseIso.inv))

/-! ## Base point -/

section
variable (A : Cell C)

def liftBase : col x (A.map (atPt x)) 0 ⟶ obj x n (A.map (atPt x)) :=
  let t := frame x n (A.map (atPt x))
  (t.o 0).hom (t.degree_o 0) (by
    rw [Columns.Frame.bd_o]
    change (d x (A.map (atPt x)) 0).mat ≫ₘ _ = _
    rw [d, Rel.d_atPt_zero]
    simp)

/-- Basepoint map over x. -/
def start : A ⟶ obj x n (A.map (atPt x)) :=
  (atPtIso x A).inv ≫ (ρ_ _).inv ≫ liftBase x n A

lemma liftBase_mat : (liftBase x n A).mat = (frame x n (A.map (atPt x))).o 0 := rfl

lemma start_mat :
    (start x n A).mat = (atPtIso x A).inv.mat ≫ₘ (ρ_ (forget (A.map (atPt x)))).inv.mat ≫ₘ
      (frame x n (A.map (atPt x))).o 0 := rfl

@[reassoc] lemma start_head :
    start x n A ≫ head x n (A.map (atPt x)) = (atPtIso x A).inv := by
  apply Hom.mat_injective
  rw [Hom.comp_mat, start_mat, Mat.assoc, Mat.assoc, o_head, mat_iso_inv_hom, Mat.comp_ident]

@[reassoc] lemma start_project {m} (h : m ≤ n) :
    start x n A ≫ project x h (A.map (atPt x)) = start x m A := by
  apply Hom.mat_injective
  rw [Hom.comp_mat, start_mat, start_mat, Mat.assoc, Mat.assoc, o_project]

end

lemma natural_liftBase :
    DGF.Natural ((mapDG (atPt x)).comp ((columns x).F 0))
      ((mapDG (atPt x)).comp (functor x n)) (liftBase x n) := by
  intro A B m
  rw [DGF.comp_map, DGF.comp_map, liftBase_mat, liftBase_mat, (columns x).o_map,
    Nat.cast_zero, Mat.ε_zero]; rfl

lemma natural_start :
    DGF.Natural (DGF.id C) ((mapDG (atPt x)).comp (functor x n)) (start x n) :=
  DGF.Natural.comp
    (DGF.Natural.inv _ (atPtIso_natural x))
    (DGF.Natural.comp
      (DGF.Natural.whiskerLeft (DGF.Natural.inv _ (natural_rightUnitor C))
        ((mapDG (atPt x)).comp (mapDG (Over.forget U))))
      (natural_liftBase x n))

@[reassoc] lemma start_naturality {A B : Cell C} (f : A ⟶ B) :
    f ≫ start x n B = start x n A ≫ map x n (mapMap (atPt x) f) :=
  DGF.Natural.comm (natural_start x n) f

section
variable {X}
variable {A : Cell C} (f : A.map (atPt x) ⟶ X)

/-- Extend a map from x into X to a map into the relative cobar. -/
def via : A ⟶ obj x n X := start x n A ≫ map x n f

@[reassoc] lemma via_head :
    via x n f ≫ head x n X = (atPtIso x A).inv ≫ forgetMap f := by
  rw [via, Category.assoc, map_head, start_head_assoc]

@[reassoc] lemma via_project {m} (h : m ≤ n) :
    via x n f ≫ project x h X = via x m f := by
  rw [via, Category.assoc, map_project, start_project_assoc]; rfl

lemma via_mat :
    (via x n f).mat =
      ((atPtIso x A).inv ≫ forgetMap f ≫ (ρ_ _).inv).mat ≫ₘ (frame x n X).o 0 := by
  rw [via, Hom.comp_mat, start_mat, Mat.assoc, Mat.assoc, o_map]
  rw [rightUnitor_inv_naturality, Hom.comp_mat, Hom.comp_mat, Mat.assoc, Mat.assoc]
  rfl

end

/-! ## Total path contraction -/

/-- The basepoint arrow into the universal path object. -/
def pointTotal : (𝟙_ (Cell C)).map (atPt x) ⟶ total U :=
  (mapSingleIso (atPt x) _).hom ≫
    singleMap (Over.homMk x (by
      change x ≫ 𝟙 _ = toUnit _ ≫ x
      rw [toUnit_unique (toUnit _) (𝟙 _), Category.id_comp, Category.comp_id]))

lemma pointTotal_forget :
    (atPtIso x _).inv ≫ forgetMap (pointTotal x) =
      singleMap x ≫ (totalIso U).inv := by
  ext ⟨⟩ ⟨⟩
  simp [pointTotal, forgetMap, atPtIso, totalIso, Cell.comp_f]
  let A := 𝟙_ (Cell C)
  have h : (atPtIso x A).inv.f PUnit.unit PUnit.unit = FreeAbelianGroup.of (𝟙 (𝟙_ C)) := by
    let f := A.mapIdIso.inv
    let g := (A.mapCompIso (atPt x) (Over.forget U)).hom
    have hf : f.f PUnit.unit PUnit.unit = FreeAbelianGroup.of (𝟙 (𝟙_ C)) :=
      ZArrow.delta_self A.X PUnit.unit
    have hg : g.f PUnit.unit PUnit.unit = FreeAbelianGroup.of (𝟙 (𝟙_ C)) :=
      ZArrow.delta_self ((A.map (atPt x)).map (Over.forget U)).X PUnit.unit
    calc
      _ = ∑ j, ZArrow.comp (f.f PUnit.unit j) (g.f j PUnit.unit) :=
        Cell.comp_f f g PUnit.unit PUnit.unit
      _ = ZArrow.comp (f.f PUnit.unit PUnit.unit) (g.f PUnit.unit PUnit.unit) := by
        change (∑ j : PUnit, ZArrow.comp (f.f PUnit.unit j) (g.f j PUnit.unit)) = _
        exact Fintype.sum_unique _
      _ = _ := (congrArg₂ ZArrow.comp hf hg).trans (ZArrow.id_comp _)
  change ZArrow.comp ((atPtIso x A).inv.f PUnit.unit PUnit.unit) (FreeAbelianGroup.of x) = _
  exact (congrArg (fun a => ZArrow.comp a (FreeAbelianGroup.of x)) h).trans (ZArrow.id_comp _)

/-- Unit path from x, and its retraction. -/
def sectionTotal : 𝟙_ (Cell C) ⟶ obj x n (total U) :=
  via x n (pointTotal x)

def augment : forget (total U) ⟶ 𝟙_ (Cell C) :=
  (totalIso U).hom ≫ singleMap (toUnit U)

def augTotal : obj x n (total U) ⟶ 𝟙_ (Cell C) :=
  head x n _ ≫ augment

@[reassoc] lemma sectionTotal_augTotal : sectionTotal x n ≫ augTotal x n = 𝟙 _ := by
  rw [sectionTotal, augTotal, ← Category.assoc, via_head, pointTotal_forget,
    augment, Category.assoc, Iso.inv_hom_id_assoc, ← singleMap_comp,
    toUnit_unique (x ≫ toUnit U) (𝟙 _), singleMap_id]
  rfl

lemma slotReturn (l : ℕ) :
    (frame x l (total U)).o 0 ≫ₘ (augTotal x l ≫ sectionTotal x n).mat =
      (returnBase x ▷ block x 0).mat ≫ₘ (frame x n (total U)).o 0 := by
  rw [augTotal, sectionTotal, Category.assoc, Hom.comp_mat, Mat.assoc_of (o_head ..),
    Hom.comp_mat, via_mat, ← Mat.assoc, ← Mat.assoc,
    ← Hom.comp_mat, ← Hom.comp_mat]
  congr 2
  rw [← Category.assoc (atPtIso x _).inv, pointTotal_forget]
  have e : augment ≫ singleMap x ≫ (totalIso U).inv = returnBase x := by
    rw [augment, Category.assoc, ← Category.assoc (singleMap (toUnit U)),
      ← singleMap_comp]
    rfl
  rw [Category.assoc, ← Category.assoc augment, e, rightUnitor_inv_naturality,
      Iso.hom_inv_id_assoc]
  rfl

lemma slotReturn_succ (l k : ℕ) :
    (frame x l (total U)).o (k+1) ≫ₘ (augTotal x l ≫ sectionTotal x n).mat = 0 := by
  rw [augTotal, Category.assoc, Hom.comp_mat, Mat.assoc_of (o_head_succ ..), Mat.zero_comp]

namespace Contraction

def s (k : ℕ) : col x (total U) (k+1) ⟶ col x (total U) k :=
  outBlock x (total U) (k+1) ≫ Rel.s U k ≫ inBlock x (total U) k

def idPart (X : Cell (Over U)) (k : ℕ) : col x X k ⟶ col x X k :=
  outBlock x X k ≫ inBlock x X k

lemma d_s_zero :
    d x (total U) 0 ≫ s x 0 = idPart x (total U) 0 - returnBase x ▷ block x 0 := by
  rw [s, d_outBlock_assoc, ← Category.assoc (Rel.d ..), Rel.d_zero_s, idPart,
    Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub]
  congr 1
  change (_ ◁ 𝟙 (𝟙_ (Cell C))) ≫ _ ≫ (_ ◁ 𝟙 (𝟙_ (Cell C))) = _
  rw [whiskerLeft_id, Category.id_comp, Category.comp_id]
  rfl

lemma d_s_succ (k : ℕ) :
    s x k ≫ d x (total U) k + d x (total U) (k+1) ≫ s x (k+1) =
    idPart x (total U) (k+1) := by
  rw [s, s, Category.assoc, Category.assoc, inBlock_d, d_outBlock_assoc,
    ← Category.assoc (Rel.d _ _ (k+1)), Rel.d_succ_s,
    Preadditive.sub_comp, Category.id_comp, Category.assoc,
    Preadditive.comp_sub, add_sub_cancel]
  rfl

lemma slot_idPart (k : ℕ) :
    (frame x (n+1) X).o k ≫ₘ (proj x n X ≫ leave x n X ≫ enter x n X).mat =
      (idPart x X k).mat ≫ₘ (frame x n X).o k := by
  rw [proj, idPart, Hom.comp_mat, Mat.assoc_of (o_project ..), Hom.comp_mat,
    Mat.assoc_of (o_leave ..), Mat.assoc, o_enter, Hom.comp_mat, Mat.assoc]

def H (n : ℕ) : ∀ k, Mat (col x (total U) k) (obj x n (total U))
  | 0 => 0
  | k+1 => (s x k).mat ≫ₘ (frame x n (total U)).o k

lemma step : Homotopic
    (proj x n (total U) ≫ leave x n (total U) ≫ enter x n (total U))
    (augTotal x (n+1) ≫ sectionTotal x n) := by
  apply (frame x (n+1) (total U)).homotopic (H x n)
  · rintro (_|k)
    · exact Mat.degree_zero
    · exact ((s x k).degree_mat.comp ((frame x n _).degree_o k)).of_eq (by omega)
  · rintro (_|k) h
    · rfl
    · rw [H, Columns.Frame.o_high _ _ (by omega), Mat.comp_zero]
  intro i
  rw [slot_idPart]
  cases i with
  | zero =>
    rw [slotReturn, H, H, Mat.zero_bd, zero_add, ← Mat.assoc, ← Hom.comp_mat]
    erw [d_s_zero, Hom.sub_mat, Mat.sub_comp]
  | succ k =>
    rw [slotReturn_succ, sub_zero, H, H, Mat.comp_bd, Hom.mat_bd, Mat.zero_comp, add_zero,
      Columns.Frame.bd_o, ← Mat.assoc, ← Mat.assoc, ← Mat.add_comp,
      ← Hom.comp_mat, ← Hom.comp_mat, ← Hom.add_mat]
    erw [d_s_succ]

end Contraction

/-- The transition for the identity over U is homotopic to augmentation
followed by inclusion of the basepoint. -/
lemma contract :
    Homotopic (proj x n (total U)) (augTotal x (n+1) ≫ sectionTotal x n) := by
  have h := (leave_enter x n (total U)).comp_left (proj x n (total U))
  rw [Category.comp_id] at h
  exact h.trans (Contraction.step x n)

/-! ## The two path cells -/

variable (y : 𝟙_ C ⟶ U)

/-- The normalized path cell. -/
abbrev path (x y : 𝟙_ C ⟶ U) (n : ℕ) := obj x n (point y)

namespace PathBridge

lemma point_comm (k : ℕ) :
    (pointL y _).hom ≫ Raw.d x y k =
      Rel.d x (point y) k ≫ (pointL y _).hom := by
  rw [Rel.d_point, pointL_natural]

def relIso (n : ℕ) : Rel.obj x n (point y) ≅ Raw.cell x y n :=
  (Rel.frame x n (point y)).mapIso (Raw.frame x y n) (fun _ => pointL y _)
    (point_comm x y)

lemma o_relIso (n k : ℕ) :
    (Rel.frame x n (point y)).o k ≫ₘ (relIso x y n).hom.mat =
      (pointL y _).hom.mat ≫ₘ (Raw.frame x y n).o k :=
  (Rel.frame x n (point y)).o_mapIso (Raw.frame x y n)
    (fun _ => pointL y _) (point_comm x y) k

lemma o_relIso_inv (n k : ℕ) :
    (Raw.frame x y n).o k ≫ₘ (relIso x y n).inv.mat =
      (pointL y _).inv.mat ≫ₘ (Rel.frame x n (point y)).o k := by
  unfold relIso Columns.Frame.mapIso
  dsimp only
  rw [Columns.Frame.o_mapTo]

end PathBridge

open PathBridge

/-- Normalized maps into raw. -/
def toRaw (n : ℕ) : path x y n ⟶ Raw.cell x y n :=
  leave x n _ ≫ (relIso x y n).hom

def ofRaw (n : ℕ) : Raw.cell x y n ⟶ path x y n :=
  (relIso x y n).inv ≫ enter x n _

lemma raw_retract (n : ℕ) : Homotopic (𝟙 _) (toRaw x y n ≫ ofRaw x y n) := by
  rw [toRaw, ofRaw, Category.assoc, Iso.hom_inv_id_assoc]
  exact leave_enter ..

lemma o_toRaw (n k : ℕ) :
    (frame x n (point y)).o k ≫ₘ (toRaw x y n).mat =
      ((pointL y _).hom ≫ Block.p x k).mat ≫ₘ (Raw.frame x y n).o k := by
  rw [toRaw, Hom.comp_mat, Mat.assoc_of (o_leave ..), Mat.assoc, o_relIso,
    ← Mat.assoc, ← Hom.comp_mat, outBlock, pointL_natural]

lemma o_ofRaw (n k : ℕ) :
    (Raw.frame x y n).o k ≫ₘ (ofRaw x y n).mat =
      (Block.i x k ≫ (pointL y _).inv).mat ≫ₘ (frame x n (point y)).o k := by
  rw [ofRaw, Hom.comp_mat, Mat.assoc_of (o_relIso_inv ..), Mat.assoc, o_enter,
    ← Mat.assoc, ← Hom.comp_mat, inBlock]
  rw [show (pointL y _).inv ≫ forget (point y) ◁ Block.i x k =
      Block.i x k ≫ (pointL y _).inv by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← pointL_natural]; simp]

@[reassoc] lemma project_toRaw {n m} (h : m ≤ n) :
    project x h (point y) ≫ toRaw x y m = toRaw x y n ≫ Raw.proj x y h := by
  apply Hom.mat_injective
  apply (frame x n (point y)).preExt
  intro k
  rw [Hom.comp_mat, Hom.comp_mat, Mat.assoc_of (o_project ..), Mat.assoc_of (o_toRaw ..),
    Mat.assoc, o_toRaw, Raw.proj, Columns.Frame.o_project]

@[reassoc] lemma project_ofRaw {n m} (h : m ≤ n) :
    Raw.proj x y h ≫ ofRaw x y m = ofRaw x y n ≫ project x h (point y) := by
  apply Hom.mat_injective
  apply (Raw.frame x y n).preExt
  intro k
  rw [Hom.comp_mat, Hom.comp_mat, Raw.proj, Mat.assoc_of (Columns.Frame.o_project ..),
    Mat.assoc_of (o_ofRaw ..), Mat.assoc, o_ofRaw, o_project]

@[reassoc] lemma incl_toRaw (n : ℕ) :
    incl x n (point y) ≫ toRaw x y n =
      shiftMap ((pointL y _).hom ≫ Block.p x n) _ ≫ Raw.incl x y n := by
  exact (frame x n _).incl_map (Raw.frame x y n) (o_toRaw x y n n)

@[reassoc] lemma incl_ofRaw (n : ℕ) :
    Raw.incl x y n ≫ ofRaw x y n =
      shiftMap (Block.i x n ≫ (pointL y _).inv) _ ≫ incl x n (point y) := by
  exact (Raw.frame x y n).incl_map (frame x n _) (o_ofRaw x y n n)

end OAI.NumberTheory.Transcendence.Curves.Cobar
