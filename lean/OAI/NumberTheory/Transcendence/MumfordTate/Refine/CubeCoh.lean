module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.BaseChange
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.CubeCell
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohOps

/-!
# Cohomology of split cubes

For any contravariant cohomology:

* `vanish_split`: for a cartesian cube with individually split
  legs and a lower bound on cohomology, the total cube has
  lower bound improved by the number of axes.
* `acyclic_of_iso`: one invertible leg suffices for total acyclicity.

Later local criteria let us descend these vanishings from the split
case.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite
open FreeAbelianGroup (of)

namespace OAI.NumberTheory.Transcendence.Cube

variable {ι : Type} [LinearOrder ι] [Fintype ι] {C : Type*} [Category* C]
variable (P : Cᵒᵖ ⥤ Cx) (Q : (Cube ι)ᵒᵖ ⥤ Cx)
variable (X : Cube ι ⥤ C)
open Cell Cx


lemma vanish_iff {A B : Cx} (e : A ≅ B) (n : ℤ) :
    Subsingleton (A.H n) ↔ Subsingleton (B.H n) :=
  (isoHEquiv e n).toEquiv.subsingleton_congr

lemma acyclic_iff {A B : Cx} (e : A ≅ B) : A.Acyclic ↔ B.Acyclic :=
  forall_congr' (vanish_iff e)

lemma vanish_cell_iff (n : ℤ) :
    Subsingleton (((cell X).coh P).H n) ↔ Subsingleton (((baseCell ι).coh (X.op ⋙ P)).H n) :=
  vanish_iff (cohMapIso _ X P) n

lemma acyclic_cell_iff :
    ((cell X).coh P).Acyclic ↔ ((baseCell ι).coh (X.op ⋙ P)).Acyclic :=
  forall_congr' (vanish_cell_iff P X)

lemma qiso_pull_augBase :
    (pull Q (augBase ι)).Qiso ↔ ((baseCell ι).coh Q).Acyclic :=
  (qiso_pull_iff ..).trans (acyclic_iff (pullIso Q (augBaseIso ι))).symm

lemma qiso_pull_aug :
    (pull P (aug X)).Qiso ↔ ((cell X).coh P).Acyclic :=
  (qiso_pull_iff ..).trans (acyclic_iff (pullIso P (augIso X))).symm

lemma acyclic_iff_hinge (i : ι) :
    ((cell X).coh P).Acyclic ↔ (pull P (hingeMap X i)).Qiso :=
  (acyclic_iff (pullIso P (splitIso X i))).trans (qiso_pull_iff ..).symm

variable {X}

lemma acyclic_of_iso (hx : IsCartesian X) (i : ι) (hs : IsIso (leg X i)) :
    ((cell X).coh P).Acyclic := by
  rw [acyclic_iff_hinge P X i]
  have := hx.iso_hinge i hs
  unfold hingeMap
  exact iso_qiso (asIso (pull P (cellMap (Functor.whiskerRight (hinge i) X))))

lemma injective_pull {Y : Cube ι ⥤ C} (τ : X ⟶ Y) (h : IsSplitEpi τ) (n : ℤ) :
    Function.Injective ((pull P (cellMap τ)).H n) := by
  suffices Function.LeftInverse ((pull P (cellMap (section_ τ))).H n) ((pull P (cellMap τ)).H n)
    from this.injective
  intro x
  rw [← AddMonoidHom.comp_apply, ← comp_H, ← pull_comp, ← cellMap_comp]
  simp

variable (X) in
def unitIso [IsEmpty ι] : Cell.single (X.obj empty) ≅ cell X :=
  diagIso ⟨fun _ ↦ empty, fun _ ↦ (), fun _ ↦ rfl, fun _ ↦ Subsingleton.elim (α := Cube ι) ..⟩
    (fun _ ↦ of (𝟙 _)) (fun _ ↦ of (𝟙 _)) (fun _ ↦ rfl)
    (by simp) (by simp) (by simp)

lemma vanish_split (hx : IsCartesian X)
    (hs : ∀ i, IsSplitEpi (leg X i))
    (b : ℤ) (hlow : ∀ a, ∀ n < b, Subsingleton ((P.obj (op (X.obj a))).H n))
    (n : ℤ) (hn : n < b + Fintype.card ι) :
    Subsingleton (((cell X).coh P).H n) := by
  induction hcard : Fintype.card ι generalizing ι n with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hcard
    rw [vanish_iff (pullIso P (unitIso X)), vanish_iff (cohSingleIso P _)]
    exact hlow _ n (by omega)
  | succ m ih =>
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
    have hc : Fintype.card (Rest i) = m := by have := rest_card i; omega
    rw [vanish_iff (pullIso P (splitIso X i))]
    have l := coneLES P (hingeMap X i)
    refine zero_of_exact_surj_inj (l.right (sub_add_cancel n 1)) (l.left _) (l.mid _) ?_ ?_
    · have h := ih (hx.upper_comp i) (fun j ↦ hx.split_upper i j (hs _))
        (fun a ↦ hlow _) (n-1) (by omega) hc
      exact fun _ ↦ ⟨0, h.elim ..⟩
    · exact injective_pull P _ (hx.split_hinge i (hs i)) n

/-! ## Formal part of pair comparison -/

variable (X)
variable {U : C} (j : U ⟶ X.obj empty) [Mono j] (h : Factors X j)

lemma qiso_pull_toPair
    (Y : Cube ι ⥤ C) (e : punctCell Y ≅ punctCell X)
    (e' : Cell.single (Y.obj empty) ≅ Cell.single U)
    (he : e.hom ≫ augLift X j h = aug Y ≫ e'.hom)
    (ha : ((cell Y).coh P).Acyclic) :
    (pull P (toPair X j h)).Qiso := by
  have hau : (pull P (augLift X j h)).Qiso := by
    apply (iso_qiso (pullIso P e)).cancel_left
    change (pull P (augLift X j h) ≫ pull P e.hom).Qiso
    rw [← pull_comp, he, pull_comp]
    exact ((qiso_pull_aug ..).mpr ha).comp (iso_qiso (pullIso P e'))
  rw [toPair, pull_comp]
  exact (iso_qiso (pullIso P (augIso X).symm)).comp (qiso_pull_coneMap _ _ _ _ _ _ hau
    (iso_qiso (pullIso P (Iso.refl _))))

end OAI.NumberTheory.Transcendence.Cube
