module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Suspension
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Monoidal

/-!
# The torus box and its crossed factor

A cell on a product of Gm's single, shifted once per slot.
Its all-crossed factor is `Tpow`.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open Cell DAgm

section
variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] {A : C}

lemma whiskerLeft_diff (B : C) (f : A ⟶ A) :
    B ◁ (𝟙 _ - f) = 𝟙 _ - B ◁ f :=
  (tensorLeft B).map_sub.trans (congrArg₂ _ ((tensorLeft B).map_id A) rfl)

lemma whiskerRight_diff (f : A ⟶ A) (B : C) :
    (𝟙 _ - f) ▷ B = 𝟙 _ - f ▷ B :=
  (tensorRight B).map_sub.trans (congrArg₂ _ ((tensorRight B).map_id A) rfl)

end

variable (k : Type) [Field k]

namespace Plus
open Pretriangulated

lemma cone_back {k : Type} [Field k] {A B : Cell (SmFT k)}
    (f : A ⟶ B) (r : B ⟶ A) (e : f ≫ r = 𝟙 _) (s : cone f ⟶ B)
    (w : inCone f ≫ s = 𝟙 _ - r ≫ f) :
    (Q k).map s ≫ (Q k).map (inCone f) = 𝟙 _ := by
  have h := triangle_distinguished f
  have : Mono ((Q k).map f) :=
    mono_of_mono_fac (f := (Q k).map r) (h := 𝟙 _) (by rw [← Functor.map_comp,e,(Q k).map_id])
  have : Epi ((Q k).map (inCone f)) :=
    (triangle f).epi₂ h ((triangle f).mor₃_eq_zero_of_mono₁ h this)
  have z : (Q k).map f ≫ (Q k).map (inCone f) = 0 :=
    comp_distTriang_mor_zero₁₂ _ h
  rw [← cancel_epi ((Q k).map (inCone f)), ← Category.assoc, ← Functor.map_comp, w,
    Functor.map_sub,(Q k).map_id,Functor.map_comp, Preadditive.sub_comp, Category.assoc, z]
  simp

abbrev enter : single (SmFT.base k) ⟶ single (G k) := singleMap (SmFT.torusPt 1)
def exit : single (G k) ⟶ single (SmFT.base k) := singleMap (SmFT.toBase _)

lemma enter_exit : enter k ≫ exit k = 𝟙 _ := by
  rw [enter,exit,← singleMap_comp, (SmFT.isTerminal k).hom_ext (_ ≫ _) (𝟙 _), singleMap_id]

def backL : L k ⟶ single (G k) :=
  coneDesc (enter k) (𝟙 _ - exit k ≫ enter k)
    (by rw [Preadditive.comp_sub, ← Category.assoc, enter_exit]; simp)

def π : U k ⟶ T k := shiftMap (inCone (enter k)) 1
def σ : T k ⟶ U k := shiftMap (backL k) 1

lemma π_σ : π k ≫ σ k = 𝟙 _ - minus k := by
  rw [π,σ,← shiftMap_comp,backL,inCone_desc,shiftMap_sub, shiftMap_id,
    exit, enter,← singleMap_comp]
  rfl

lemma σ_π : (Q k).map (σ k) ≫ (Q k).map (π k) = 𝟙 _ := by
  have := congrArg (shiftFunctor _ (1:ℤ)).map
    (cone_back _ _ (enter_exit k) (backL k) (inCone_desc ..))
  simpa only [Functor.map_comp,(shiftFunctor ..).map_id,shift_Q_map] using! this

lemma minus_idem : minus k ≫ minus k = minus k := by
  have e := (SmFT.isTerminal k).hom_ext
    (SmFT.torusPt (1:kˣ) ≫ SmFT.toBase _) (𝟙 _)
  rw [minus,← Slice.map_comp,zero,Category.assoc,
    ← Category.assoc (SmFT.torusPt _), e,Category.id_comp]

lemma minus_π : (Q k).map (minus k) ≫ (Q k).map (π k) = 0 := by
  have : minus k ≫ π k ≫ σ k = 0 := by rw [π_σ,Preadditive.comp_sub,minus_idem]; simp
  rw [← Category.comp_id ((Q k).map (π k)), ← σ_π, ← Category.assoc _ _ ((Q k).map (π k)),
    ← Category.assoc _ _ ((Q k).map (π k)), ← Functor.map_comp, ← Functor.map_comp,
    this]
  simp

end Plus
open Plus

namespace Box

@[implicit_reducible]
def box : ℕ → SmFT k :=
  Nat.rec (SmFT.base k) fun _ => cylinder

abbrev J (n : ℕ) := Slice (box k n) n

def zIso : J k 0 ≅ Tpow k 0 := (single _).shiftZeroIso

def incIso (n : ℕ) :
    ((J k n).shift 1).map (cy k) ≅ J k (n+1) :=
  (mapIso (cy k) ((single _).shiftAddIso' n 1 (n+1:ℕ) (by omega)).symm) ≪≫
    Slice.along _ _ _

lemma inc_spot (n : ℕ) :
    (incIso k n).hom.Spot () () (FreeAbelianGroup.of (𝟙 _)) := by
  refine (((shiftAddIso'_inv_spot (single (box k n)) n 1 (n+1:ℕ) (by omega) ()).map (cy k)).comp
    (Slice.along_spot ..)).congr ?_
  simp

def succIso (n) : U k ⊗ J k n ≅ J k (n+1) :=
  coordIso _ _ _ ≪≫ incIso k n

lemma succ_spot (n : ℕ) :
    (succIso k n).hom.Spot ((),()) () (FreeAbelianGroup.of (𝟙 _)) :=
  ((coordIso_spot _ _ (J k n) ()).comp (inc_spot k n)).congr (ZArrow.id_comp _)

def clean : ∀ {n : ℕ}, Fin n → (box k n ⟶ box k n)
  | 0 => Fin.elim0
  | _+1 => Fin.cases (SmFT.prodMap (Plus.zero k) (𝟙 _))
      (fun i => SmFT.prodMap (𝟙 _) (clean i))

abbrev reset {n} (i : Fin n) : J k n ⟶ J k n := Slice.map (clean k i) _

lemma succ_nat {n} (f : G k ⟶ G k) (g : box k n ⟶ box k n) :
    (succIso k n).hom ≫ Slice.map (SmFT.prodMap f g) _ =
      (Slice.map f 1 ⊗ₘ Slice.map g n) ≫ (succIso k n).hom := by
  ext ⟨⟨⟩,⟨⟩⟩ j
  refine ((succ_spot k n).comp (Slice.spot ..)).compare
    (((Slice.spot ..).tensorHom (Slice.spot ..)).comp (succ_spot k n)) ?_ _
  simp [SmFT.tensorHom_prod]

lemma clean_zero (n) :
    clean k (0 : Fin (n+1)) = SmFT.prodMap (Plus.zero k) (𝟙 (box k n)) := by
  rw [clean]; rfl

lemma clean_succ {n} (i : Fin n) :
    clean k i.succ = SmFT.prodMap (𝟙 (G k)) (clean k i) := by
  rw [clean]; rfl

lemma reset_zero (n) :
    (succIso k n).hom ≫ reset k 0 = minus k ▷ J k n ≫ (succIso k n).hom := by
  rw [reset,clean_zero, succ_nat,Slice.map_id,tensorHom_id]

lemma reset_succ {n} (i : Fin n) :
    (succIso k n).hom ≫ reset k i.succ = U k ◁ reset k i ≫ (succIso k n).hom := by
  rw [reset,clean_succ,succ_nat,Slice.map_id,id_tensorHom]

def proj : ∀ n, J k n ⟶ Tpow k n
  | 0 => (zIso k).hom
  | n+1 => (succIso k n).inv ≫ (π k ⊗ₘ proj n)

def back : ∀ n, Tpow k n ⟶ J k n
  | 0 => (zIso k).inv
  | n+1 => (σ k ⊗ₘ back n) ≫ (succIso k n).hom

@[reassoc] lemma succ_proj (n) :
    (succIso k n).hom ≫ proj k (n+1) = (π k ⊗ₘ proj k n) := by
  rw [proj,Iso.hom_inv_id_assoc]

lemma back_proj (n) :
    (Q k).map (back k n) ≫ (Q k).map (proj k n) = 𝟙 _ := by
  induction n with
  | zero => rw [back,proj,← Functor.map_comp,Iso.inv_hom_id,(Q k).map_id]
  | succ n ih =>
    rw [← Functor.map_comp,back,Category.assoc,succ_proj,Functor.map_comp,
      ← tensor_Q_map,← tensor_Q_map,tensorHom_comp_tensorHom,σ_π,ih]
    exact id_tensorHom_id ..

abbrev project (n) : J k n ⟶ J k n := proj k n ≫ back k n

@[reassoc] lemma project_succ (n) :
    (succIso k n).hom ≫ project k (n+1) =
      ((𝟙 _ - minus k) ⊗ₘ project k n) ≫ (succIso k n).hom := by
  rw [project, succ_proj_assoc, back, ← Category.assoc, tensorHom_comp_tensorHom, π_σ]

lemma project_reset {n} (i : Fin n) : project k n ≫ reset k i = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [← cancel_epi (succIso k n).hom, ← Category.assoc,project_succ,Category.assoc, Limits.comp_zero]
    induction i using Fin.cases with
    | zero =>
      rw [reset_zero, ← Category.assoc, tensorHom_comp_whiskerRight,
        Preadditive.sub_comp,minus_idem]
      simp
    | succ i =>
      rw [reset_succ, ← Category.assoc,tensorHom_comp_whiskerLeft,ih]
      simp

lemma back_reset {n} (i : Fin n) :
    (Q k).map (back k n) ≫ (Q k).map (reset k i) = 0 := by
  rw [← Category.id_comp ((Q k).map (back k n)), ← back_proj, Category.assoc,
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← Category.assoc,
    project_reset, Functor.map_zero, Limits.comp_zero]

lemma project_induction (n) (p : (J k n ⟶ J k n) → Prop)
    (unit : p (𝟙 _)) (comp : ∀ f g, p f → p g → p (f ≫ g))
    (kill : ∀ i, p (𝟙 _ - reset k i)) :
    p (project k n) := by
  induction n with
  | zero => rw [project,proj,back,Iso.hom_inv_id]; exact unit
  | succ n ih =>
    let e := succIso k n
    let pull (x : J k n ⟶ J k n) := e.inv ≫ U k ◁ x ≫ e.hom
    have left : p (pull (project k n)) := by
      refine ih (fun x => p (pull x)) ?_ ?_ ?_
      · simp [pull,unit]
      · intro f g a b
        simpa only [pull,whiskerLeft_comp,Category.assoc,e.hom_inv_id_assoc] using comp _ _ a b
      · intro i
        dsimp only [pull,e]
        rw [whiskerLeft_diff,Preadditive.sub_comp, ← reset_succ, Preadditive.comp_sub,
          Category.id_comp,Iso.inv_hom_id_assoc,Iso.inv_hom_id]
        exact kill _
    suffices project k (n+1) = (𝟙 _ - reset k 0) ≫ pull (project k n) from
      this.symm ▸ comp _ _ (kill 0) left
    rw [← cancel_epi (succIso k n).hom, project_succ, MonoidalCategory.tensorHom_def,whiskerRight_diff]
    simp only [pull,e,Preadditive.sub_comp,Preadditive.comp_sub,Category.id_comp]
    rw [← Category.assoc (succIso k n).hom (reset k 0),reset_zero]
    simp only [Category.assoc,Iso.hom_inv_id_assoc]

lemma proj_one :
    proj k 1 ≫ (TpowOneIso k).hom =
      Slice.map (SmFT.fst (G k) (SmFT.base k)) 1 ≫ π k := by
  have w : (succIso k 0).hom ≫ Slice.map (SmFT.fst _ _) 1 =
      U k ◁ (zIso k).hom ≫ (ρ_ (U k)).hom := by
    ext ⟨⟨⟩,⟨⟩⟩ j
    refine ((succ_spot k 0).comp (Slice.spot ..)).compare
      ((((single (box k 0)).shiftZeroIso_hom_spot ()).whiskerLeft (U k) ()).comp
        (rightUnitor_hom_spot ..)) ?_ _
    simp
    exact (ZArrow.id_comp _).symm
  rw [← cancel_epi (succIso k 0).hom,succ_proj_assoc,proj,TpowOneIso, tensorHom_def'_assoc,
    ← Category.assoc (succIso k 0).hom,w,Category.assoc]
  exact congrArg (_ ≫ ·) (rightUnitor_naturality (π k))

lemma kummer_proj (u : kˣ) :
    Slice.map (SmFT.pair (SmFT.torusPt u) (𝟙 _)) 1 ≫ proj k 1 ≫ (TpowOneIso k).hom =
      shiftMap (kummer u) 1 := by
  rw [proj_one, ← Category.assoc, ← Slice.map_comp,SmFT.pair_fst,
    kummer_def,shiftMap_comp]
  rfl

end Box
end OAI.NumberTheory.Transcendence.MixedTate.DAK
