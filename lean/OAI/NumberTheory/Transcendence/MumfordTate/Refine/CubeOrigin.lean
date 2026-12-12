module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.CubeCell
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohOps

/-!
# Origin map of a cube

`Cube.fromOrigin`: from a singleton into `cell X` at `Cube.empty`.
`Cube.toOrigin`: induced projection on cochains, definitionally `val`.
Analogous `fromBaseOrigin` and `toBaseOrigin` for the base cell.
Compatibility with `Cube.toPair`.

Also general `Cell.IsOrigin` API (`incl`, `eval`).
-/

@[expose] public section
noncomputable section
open CategoryTheory Opposite
open FreeAbelianGroup (of)

namespace OAI.NumberTheory.Transcendence
open ZArrow
open Cx (NatX ScalarF)

variable {C D : Type*} [Category* C] [Category* D]
variable {R : Type*} [Ring R] {n : ℤ}

namespace Cell

/-- A degree-zero slot with no outgoing differential. -/
structure IsOrigin (A : Cell C) (i : A.ι) : Prop where
  deg : A.deg i = 0
  closed (j) : A.d i j = 0

namespace IsOrigin
variable {A B : Cell C} {i : A.ι} {j : B.ι} (h : A.IsOrigin i) (k : B.IsOrigin j)

lemma of_nonneg (deg : A.deg i = 0) (hn : ∀ t, 0 ≤ A.deg t) : A.IsOrigin i :=
  ⟨deg, fun j => A.d_deg _ _ (by have := hn j; omega)⟩

include h
lemma map (F : C ⥤ D) : (A.map F).IsOrigin i where
  deg := h.deg
  closed t := by simp [h.closed]

def incl : single (A.X i) ⟶ A where
  f _ t := delta A.X i t
  f_deg _ t e := delta_of_ne _ (by rintro rfl; exact e h.deg.symm)
  comm _ t := by
    rw [Fintype.sum_eq_single i (fun x hx => by simp [Ne.symm hx])]
    simp [h.closed]

lemma incl_f (u) (t) : h.incl.f u t = delta A.X i t := rfl

lemma incl_spot (u) : h.incl.Spot u i (of (𝟙 _)) :=
  ⟨⟨delta_self .., fun _ e => delta_of_ne _ (Ne.symm e)⟩,
    fun _ e => False.elim (e (Subsingleton.elim (α := Unit) ..))⟩

lemma incl_comp_f (f : A ⟶ B) (u) (t) : (h.incl ≫ f).f u t = f.f i t := by
  rw [(h.incl_spot u).post]; simp

@[reassoc] lemma incl_naturalityZ (f : A ⟶ B) (a) (w : f.Row i j a) :
    h.incl ≫ f = singleZ a ≫ k.incl := by
  ext u t
  rw [incl_comp_f, w.entry, comp_f]
  simp [incl_f]

@[reassoc] lemma incl_naturality (f : A ⟶ B) (a) (w : f.Row i j (of a)) :
    h.incl ≫ f = singleMap a ≫ k.incl :=
  h.incl_naturalityZ k f (of a) w

lemma map_incl (F : C ⥤ D) :
    mapMap F h.incl = (mapSingleIso F _).hom ≫ (h.map F).incl := by
  ext u t
  rcases eq_or_ne t i with rfl | e
  · simp [comp_f, incl_f]
  · simp [comp_f, incl_f, Ne.symm e]

variable (P : Cᵒᵖ ⥤ Cx)

set_option backward.isDefEq.respectTransparency false in
def eval : A.coh P ⟶ P.obj (op (A.X i)) where
  f n := ⟨⟨fun x => x.val i n, rfl⟩, fun _ _ => rfl⟩
  comm e x := by
    symm
    change ((A.coh P).d e x).val _ _ = _
    rw [val_d' _ _ _ e]
    simp [h.deg, h.closed]

@[simp] lemma eval_apply (x : (A.coh P).E n) :
    (h.eval P).f n x = x.val i n := rfl

lemma eval_linear [ScalarF R P] : (h.eval P).Linear R := fun _ _ _ => rfl

@[reassoc] lemma pull_incl :
    pull P h.incl ≫ (cohSingleIso P _).hom = h.eval P := by
  ext n x
  change ((pull P h.incl).f n x).val () n = x.val i n
  rw [(h.incl_spot _).toRow.val_pull]
  simp

lemma eval_nat {Q : Cᵒᵖ ⥤ Cx} (u : NatX P Q) :
    (h.eval Q).comp (A.cohNat u) = (u.app _).comp (h.eval P) := rfl

@[reassoc] lemma eval_naturality (f : A ⟶ B) (a) (w : f.Row i j (of a)) :
    pull P f ≫ h.eval P = k.eval P ≫ P.map a.op := by
  ext n x
  change ((pull P f).f n x).val i n = _
  rw [w.val_pull, act_of]
  rfl

lemma eval_along {F : C ⥤ D} {Q : Dᵒᵖ ⥤ Cx} (u : NatX P (F.op ⋙ Q)) :
    ((h.map F).eval Q).comp (A.cohAlong F u) = (u.app _).comp (h.eval P) := rfl

end IsOrigin
end Cell

namespace Cube

variable (ι : Type) [LinearOrder ι] [Fintype ι]

lemma baseOrigin : (baseCell ι).IsOrigin empty :=
  Cell.IsOrigin.of_nonneg (by simp) (by simp)

def fromBaseOrigin : Cell.single empty ⟶ baseCell ι :=
  (baseOrigin ι).incl

variable {ι}
section
variable (P : (Cube ι)ᵒᵖ ⥤ Cx)

def toBaseOrigin : (baseCell ι).coh P ⟶ P.obj (op empty) :=
  (baseOrigin ι).eval P

@[simp] lemma toBaseOrigin_apply (x : ((baseCell ι).coh P).E n) :
    (toBaseOrigin P).f n x = x.val empty n := rfl

lemma toBaseOrigin_linear [ScalarF R P] : (toBaseOrigin P).Linear R :=
  (baseOrigin ι).eval_linear P

@[reassoc] lemma pull_fromBaseOrigin :
    Cell.pull P (fromBaseOrigin ι) ≫ (Cell.cohSingleIso P _).hom = toBaseOrigin P :=
  (baseOrigin ι).pull_incl P

lemma toBaseOrigin_nat {Q : (Cube ι)ᵒᵖ ⥤ Cx} (u : NatX P Q) :
    (toBaseOrigin Q).comp ((baseCell ι).cohNat u) =
      (u.app _).comp (toBaseOrigin P) := rfl

end

variable (X : Cube ι ⥤ C)

lemma cellOrigin : (cell X).IsOrigin empty :=
  (baseOrigin ι).map X

def fromOrigin : Cell.single (X.obj empty) ⟶ cell X := (cellOrigin X).incl

lemma fromOrigin_spot (u) :
    (fromOrigin X).Spot u empty (of (𝟙 _)) :=
  (cellOrigin X).incl_spot u

variable {X} in
@[reassoc] lemma fromOrigin_cellMap {Y : Cube ι ⥤ C} (τ : X ⟶ Y) :
    fromOrigin X ≫ cellMap τ = Cell.singleMap (τ.app empty) ≫ fromOrigin Y :=
  (cellOrigin X).incl_naturality (cellOrigin Y) _ _ (cellMap_spot τ empty).toRow

lemma map_fromBaseOrigin :
    Cell.mapMap X (fromBaseOrigin ι) =
      (Cell.mapSingleIso X _).hom ≫ fromOrigin X :=
  (baseOrigin ι).map_incl X

lemma map_fromOrigin (F : C ⥤ D) :
    Cell.mapMap F (fromOrigin X) =
      (Cell.mapSingleIso F _).hom ≫ fromOrigin (X ⋙ F) ≫ (cellMapIso X F).hom := by
  rw [fromOrigin, Cell.IsOrigin.map_incl]
  have e := (cellOrigin (X ⋙ F)).incl_naturality ((cellOrigin X).map F)
    _ (𝟙 _) (cellMapIso_spot X F empty).toRow
  rw [Cell.singleMap_id, Category.id_comp] at e
  rw [fromOrigin, e]
  rfl

variable (P : Cᵒᵖ ⥤ Cx)

def toOrigin : (cell X).coh P ⟶ P.obj (op (X.obj empty)) :=
  (cellOrigin X).eval P

@[simp] lemma toOrigin_apply (x : ((cell X).coh P).E n) :
    (toOrigin X P).f n x = x.val empty n := rfl

lemma toOrigin_linear [ScalarF R P] : (toOrigin X P).Linear R :=
  (cellOrigin X).eval_linear P

@[reassoc] lemma pull_fromOrigin :
    Cell.pull P (fromOrigin X) ≫ (Cell.cohSingleIso P _).hom = toOrigin X P :=
  (cellOrigin X).pull_incl P

@[reassoc] lemma map_toBaseOrigin :
    ((baseCell ι).cohMapIso X P).hom ≫ toBaseOrigin (X.op ⋙ P) =
      toOrigin X P := rfl

lemma toOrigin_nat {Q : Cᵒᵖ ⥤ Cx} (u : NatX P Q) :
    (toOrigin X Q).comp ((cell X).cohNat u) =
      (u.app _).comp (toOrigin X P) := rfl

variable {X} in
@[reassoc] lemma toOrigin_cellMap {Y : Cube ι ⥤ C} (τ : X ⟶ Y) :
    Cell.pull P (cellMap τ) ≫ toOrigin X P =
      toOrigin Y P ≫ P.map (τ.app empty).op :=
  (cellOrigin X).eval_naturality (cellOrigin Y) P _ _ (cellMap_spot τ empty).toRow

variable {U : C} (j : U ⟶ X.obj empty) [Mono j] (h : Factors X j)

@[reassoc] lemma fromOrigin_toPair :
    fromOrigin X ≫ toPair X j h = Cell.inCone (Cell.singleMap j) := by
  ext u t
  rw [(fromOrigin_spot X u).post]
  cases t with
  | inl w => simp [toPair_empty_inl]
  | inr w => cases u; cases w; simp [toPair_empty_inr]

lemma toOrigin_toPair :
    (toOrigin X P).comp (Cell.pull P (toPair X j h)) =
      (Cx.fiber.π _).comp (Cell.cohPairIso P j).hom := by
  rw [Cell.cohPairIso_π]
  change Cell.pull P _ ≫ toOrigin X P = Cell.pull P _ ≫ _
  rw [← pull_fromOrigin, ← Category.assoc, ← Cell.pull_comp, fromOrigin_toPair]


@[reassoc] lemma inCone_augIso :
    Cell.inCone (aug X) ≫ (augIso X).hom = fromOrigin X := by
  ext u a
  rw [Cell.inCone_comp_f]
  cases u
  rw [(augIso_spot_inr X).toRow.entry a, (fromOrigin_spot X _).toRow.entry a]
  rfl

variable (ι) in
@[reassoc] lemma inCone_augBaseIso :
    Cell.inCone (augBase ι) ≫ (augBaseIso ι).hom = fromBaseOrigin ι := by
  have h : (augBaseIso ι).hom.Spot (.inr ()) empty (of (𝟙 _)) := by
    unfold augBaseIso; apply Cell.diagIso_hom_spot
  ext u a
  cases u
  rw [Cell.inCone_comp_f, h.toRow.entry a, fromBaseOrigin,
    ((baseOrigin ι).incl_spot _).toRow.entry a]
  rfl

end Cube
end OAI.NumberTheory.Transcendence
