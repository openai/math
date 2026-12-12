module

public import OAI.NumberTheory.Transcendence.Geo.Betti.CrossS
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Diagonal

/-!
# Singular cohomology notation for the regulator construction

The singular cohomology is over ℂ; schemes are over ℚ. Here we give
especially the single-scheme abbreviations, using singular cohomology
of the singleton-cell and comparing it with singular cohomology of
the analytification. Also for crossing two singleton cells.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory FreeAbelianGroup

namespace OAI.NumberTheory.Transcendence.MixedTate.Zeta

open Cell Betti Elliptic Kernel

abbrev CellQ := Cell (SchFT ℚ)

/-- Singular cohomology. -/
abbrev H (A : CellQ) (i : ℤ) := A.HB Qc ℂ i

variable {A B C : CellQ} {X Y Z : SchFT ℚ} {i j k : ℤ}

abbrev hPull (f : A ⟶ B) : H B i →ₗ[ℂ] H A i := pullB Qc ℂ i f

abbrev cross (e : i+j=k) : H A i →ₗ[ℂ] H B j →ₗ[ℂ] H (A ⊗ B) k := crossB Qc ℂ e

abbrev delta (f : A ⟶ B) (e : i+1=j) : H A i →ₗ[ℂ] H (cone f) j := δB Qc ℂ f e

theorem hPull_comp (f : A ⟶ B) (g : B ⟶ C) (x : H C i) :
    hPull (f ≫ g) x = hPull f (hPull g x) :=
  pullS_comp_apply ..

/-- Künneth spanning, induction form. -/
def Generated : Prop :=
  ∀ {A B : CellQ} {k : ℤ} {P : H (A ⊗ B) k → Prop},
    P 0 → (∀ a b, P a → P b → P (a+b)) →
    (∀ {i j : ℤ} (e : i+j=k) x y, P (cross e x y)) →
    ∀ z, P z

/-! ## Schemes -/

abbrev S (X : SchFT ℚ) := single X

abbrev Hs (X : SchFT ℚ) (i : ℤ) := H (S X) i

/-- Scheme pull. -/
def sp (f : X ⟶ Y) : Hs Y i →ₗ[ℂ] Hs X i := hPull (singleMap f)

theorem sp_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : Hs Z i) :
    sp (f ≫ g) x = sp f (sp g x) := by
  rw [sp, singleMap_comp, hPull_comp]
  rfl

theorem sp_id (x : Hs X i) : sp (𝟙 X) x = x := by
  simp [sp, hPull, pullB]

/-- Formal map pull. -/
def zp : (X ⟶ℤ Y) →+ Hs Y i →ₗ[ℂ] Hs X i :=
  (pullSAdd (SFT.anFunctor Qc) ℂ i).comp singleEquiv.toAddMonoidHom

theorem zp_eq (f : X ⟶ℤ Y) :
    zp (i := i) f = hPull (singleZ f) := rfl

theorem zp_of (f : X ⟶ Y) :
    zp (i := i) (of f) = sp f := rfl

theorem zp_comp (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) (x : Hs Z i) :
    zp (ZArrow.comp f g) x = zp f (zp g x) := by
  rw [zp_eq, singleZ_comp, hPull_comp, zp_eq, zp_eq]

/-- Singular cohomology on the space. -/
def plain : Hs X i ≃ₗ[ℂ] cohom ℂ (X.pt Qc) i := singleB Qc ℂ i X

theorem plain_sp (f : X ⟶ Y) (x : Hs Y i) :
    plain (sp f x) = pullH ℂ (f.an Qc) i (plain x) :=
  singleB_pullB Qc ℂ i f x

/-- Singleton of product vs tensor. -/
def split (X Y : SchFT ℚ) : S (X.prod Y) ≅ S X ⊗ S Y :=
  (tensorSingleIso (MonoidalCategory.tensor (SchFT ℚ)) X Y).symm

def prod (e : i+j=k) : Hs X i →ₗ[ℂ] Hs Y j →ₗ[ℂ] Hs (X.prod Y) k :=
  (cross e).compr₂ (hPull (split X Y).hom)

/-- Product pulled by the diagonal. -/
def cup (e : i+j=k) : Hs X i →ₗ[ℂ] Hs X j →ₗ[ℂ] Hs X k :=
  (prod e).compr₂ (sp (SFT.pair (𝟙 X) (𝟙 X)))

theorem prod_eq (e : i+j=k) (x : Hs X i) (y : Hs Y j) :
    prod e x y = hPull (split X Y).hom (cross e x y) := rfl

theorem plain_prod (e : i+j=k) (x : Hs X i) (y : Hs Y j) :
    plain (prod e x y) = cupH e (plain (sp (X.fst Y) x)) (plain (sp (X.snd Y) y)) := by
  rw [plain_sp, plain_sp]
  exact singleS_crossS (SFT.anFunctor Qc) ℂ e x y

private theorem plain_pair (e : i+j=k) (f : X ⟶ Y) (g : X ⟶ Z)
    (x : Hs Y i) (y : Hs Z j) :
    plain (sp (SFT.pair f g) (prod e x y)) = cupH e (plain (sp f x)) (plain (sp g y)) := by
  rw [plain_sp, plain_prod, pullH_cupH, ← plain_sp, ← plain_sp,
    ← sp_comp, ← sp_comp, SFT.pair_fst, SFT.pair_snd]

theorem plain_cup (e : i+j=k) (x : Hs X i) (y : Hs X j) :
    plain (cup e x y) = cupH e (plain x) (plain y) :=
  (plain_pair e (𝟙 X) (𝟙 X) x y).trans (by rw [sp_id, sp_id])

theorem sp_cup (e : i+j=k) (f : X ⟶ Y) (x : Hs Y i) (y : Hs Y j) :
    sp f (cup e x y) = cup e (sp f x) (sp f y) := by
  apply plain.injective
  rw [plain_sp, plain_cup, pullH_cupH, plain_cup, plain_sp, plain_sp]

theorem prod_cup (e : i+j=k) (x : Hs X i) (y : Hs Y j) :
    prod e x y = cup e (sp (X.fst Y) x) (sp (X.snd Y) y) := by
  apply plain.injective
  rw [plain_prod, plain_cup]

theorem zp_prod (e : i+j=k) (f : X ⟶ℤ Y) (g : X ⟶ℤ Z)
    (x : Hs Y i) (y : Hs Z j) :
    zp (paired f g) (prod e x y) = cup e (zp f x) (zp g y) := by
  induction f using FreeAbelianGroup.induction_on with
  | of f =>
    induction g using FreeAbelianGroup.induction_on with
    | of g =>
      rw [paired_of, zp_of, zp_of, zp_of]
      apply plain.injective
      rw [plain_pair, plain_cup]
    | _ => simp [*]
  | _ => simp [*]

theorem Generated.prod_ind (h : Generated) {P : Hs (X.prod Y) k → Prop}
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (gen : ∀ {i j : ℤ} (e : i+j=k) (x : Hs X i) (y : Hs Y j), P (prod e x y))
    (z) : P z := by
  obtain ⟨u, rfl⟩ := (pullBIso Qc ℂ k (split X Y)).surjective z
  refine h (P := fun u => P (hPull (split X Y).hom u))
    (by simpa only [map_zero]) (fun _ _ a b => by rw [map_add]; exact add _ _ a b) gen u

end OAI.NumberTheory.Transcendence.MixedTate.Zeta
