module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.MoreSite
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CycleSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.KugaExt
public import OAI.NumberTheory.Transcendence.Geo.An.Arrow
public import OAI.NumberTheory.Transcendence.Geo.Betti.PullH

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open UpperHalfPlane CongruenceSubgroup

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable {M : ℕ}

/-! ## Spaces and first operations -/

namespace CurveModel

abbrev Y' (C : CurveModel M) : SmFT ℚ where
  toSFT := C.Y

@[simp] lemma Y'_toSFT (C : CurveModel M) : C.Y'.toSFT = C.Y := rfl

def diamondY' (C : CurveModel M) (γ : Gamma0 M) : C.Y' ⟶ C.Y' :=
  ⟨C.diamondY γ⟩

@[simp] lemma diamondY'_base (C : CurveModel M) (γ : Gamma0 M) :
    (C.diamondY' γ).base = C.diamondY γ := rfl

end CurveModel

namespace Model

variable (S : Model M) {m : ℕ}

/-- The Kuga–Sato variety. -/
abbrev K (m : ℕ) : SmFT ℚ where
  toSFT := S.kuga m

@[simp] lemma K_toSFT (m : ℕ) : (S.K m).toSFT = S.kuga m := rfl

instance smooth_family : Smooth S.family.π :=
  inferInstanceAs (Smooth (S.E.alg.π ≫ S.Y.π))

abbrev E' : SmFT ℚ where
  toSFT := S.family

@[simp] lemma E'_toSFT : S.E'.toSFT = S.family := rfl

def familyBase' : S.E' ⟶ S.Y' := ⟨S.familyBase⟩

def kBase' (m : ℕ) : S.K m ⟶ S.Y' := ⟨S.kBase m⟩

def kProj' (i : Fin m) : S.K m ⟶ S.E' := ⟨S.kProj i⟩

@[simp] lemma familyBase'_base : S.familyBase'.base = S.familyBase := rfl
@[simp] lemma kBase'_base (m : ℕ) : (S.kBase' m).base = S.kBase m := rfl
@[simp] lemma kProj'_base (i : Fin m) : (S.kProj' i).base = S.kProj i := rfl

@[reassoc (attr := simp)]
lemma kProj'_familyBase' (i : Fin m) :
    S.kProj' i ≫ S.familyBase' = S.kBase' m :=
  SmFT.Hom.ext (S.kProj_familyBase i)

instance : IsIso (S.kBase 0) := by
  have : IsIso (S.kBase 0).hom := inferInstanceAs (IsIso (𝟙 S.Y.X))
  exact SFT.isIso_of_hom _

instance : IsIso (S.kBase' 0) := by
  have : IsIso (S.kBase' 0).base := inferInstanceAs (IsIso (S.kBase 0))
  exact SmFT.isIso_of_base _

variable {A : SmFT ℚ}

lemma K_ext {f g : A ⟶ S.K m} (h : f ≫ S.kBase' m = g ≫ S.kBase' m)
    (he : ∀ i, f ≫ S.kProj' i = g ≫ S.kProj' i) : f = g :=
  SmFT.Hom.ext (S.kuga_ext (congrArg SmFT.Hom.base h)
    (fun i => congrArg SmFT.Hom.base (he i)))

lemma K_eq_iff {f g : S.K m ⟶ A} :
    f = g ↔ ∀ w, f.base.pt (S.unif w) = g.base.pt (S.unif w) := by
  rw [← S.kuga_eq_iff_unif, SmFT.Hom.base_injective.eq_iff]

section lift

variable (y : A ⟶ S.Y') (e : Fin m → (A ⟶ S.E'))
  (he : ∀ i, e i ≫ S.familyBase' = y)

def kLift' : A ⟶ S.K m :=
  ⟨S.kLift y.base (fun i => (e i).base.hom)
    (fun i => congrArg (fun f : A ⟶ S.Y' => f.base.hom) (he i))⟩

@[reassoc (attr := simp)] lemma kLift'_kBase' :
    S.kLift' y e he ≫ S.kBase' m = y :=
  SmFT.Hom.ext (S.kLift_base ..)

@[reassoc (attr := simp)] lemma kLift'_kProj' (i : Fin m) :
    S.kLift' y e he ≫ S.kProj' i = e i :=
  SmFT.Hom.ext (SFT.Hom.ext (S.kLift_proj ..))

end lift

instance (i : Fin 1) : IsIso (S.kProj' i) := by
  refine ⟨S.kLift' S.familyBase' (fun _ => 𝟙 S.E') (by simp), ?_, ?_⟩
  · refine S.K_ext (by simp) (fun j => ?_)
    simp [Subsingleton.elim j i]
  simp

/-! ## The last factor -/

def init (m : ℕ) : S.K (m+1) ⟶ S.K m :=
  S.kLift' (S.kBase' (m+1)) (fun i => S.kProj' i.castSucc) (by simp)

/-- Projection to the last elliptic factor. -/
abbrev last (m : ℕ) : S.K (m+1) ⟶ S.E' := S.kProj' (Fin.last m)

@[reassoc (attr := simp)] lemma init_kBase' (m : ℕ) :
    S.init m ≫ S.kBase' m = S.kBase' (m+1) := S.kLift'_kBase' ..

@[reassoc (attr := simp)] lemma init_kProj' (i : Fin m) :
    S.init m ≫ S.kProj' i = S.kProj' i.castSucc := S.kLift'_kProj' ..

@[simp] lemma last_eq (m : ℕ) : S.last m = S.kProj' (Fin.last m) := rfl

instance (m : ℕ) : IsProper (S.init m).base.hom := by
  have h : IsProper ((S.init m).base.hom ≫ (S.kBase m).hom) := by
    change IsProper (S.init m ≫ S.kBase' m).base.hom
    rw [init_kBase', kBase'_base]
    exact IsProjective.isProper _
  exact IsProper.of_comp _ (S.kBase m).hom

lemma K_succ_ext {f g : A ⟶ S.K (m+1)}
    (h : f ≫ S.init m = g ≫ S.init m)
    (h' : f ≫ S.last m = g ≫ S.last m) :
    f = g := by
  refine S.K_ext ?_ (Fin.lastCases h' (fun i => ?_))
  · simpa using h =≫ S.kBase' m
  · simpa using h =≫ S.kProj' i

@[simp] lemma init_unif (w : KCover (m+1)) :
    (S.init m).base.pt (S.unif w) = S.unif (w.1, fun i => w.2 i.castSucc) := by
  apply S.kuga_pt_ext
  · rw [← SFT.pt_comp, ← kBase'_base, ← SmFT.comp_base, init_kBase']
    simp
  · intro i
    rw [← SFT.pt_comp, ← kProj'_base, ← SmFT.comp_base, init_kProj']
    simp

/-! ## Diamonds -/

def familyDiamond' (γ : Gamma0 M) : S.E' ⟶ S.E' :=
  ⟨S.familyDiamond γ⟩

def diamond (m : ℕ) (γ : Gamma0 M) : S.K m ⟶ S.K m :=
  ⟨S.kDiamond γ m⟩

@[simp] lemma familyDiamond'_base (γ : Gamma0 M) :
    (S.familyDiamond' γ).base = S.familyDiamond γ := rfl

@[simp] lemma diamond_base (m : ℕ) (γ : Gamma0 M) :
    (S.diamond m γ).base = S.kDiamond γ m := rfl

@[reassoc (attr := simp)] lemma diamond_kBase' (m : ℕ) (γ : Gamma0 M) :
    S.diamond m γ ≫ S.kBase' m = S.kBase' m ≫ S.diamondY' γ :=
  SmFT.Hom.ext (S.kDiamond_base γ)

@[reassoc (attr := simp)] lemma diamond_kProj' (γ : Gamma0 M) (i : Fin m) :
    S.diamond m γ ≫ S.kProj' i = S.kProj' i ≫ S.familyDiamond' γ :=
  SmFT.Hom.ext (S.kDiamond_proj γ i)

@[reassoc (attr := simp)] lemma diamond_init (γ : Gamma0 M) :
    S.diamond (m+1) γ ≫ S.init m = S.init m ≫ S.diamond m γ := by
  refine S.K_ext ?_ (fun i => ?_) <;> simp

/-! ## Scaling -/

def familyScale' (a : ℤ) : S.E' ⟶ S.E' := ⟨S.familyScale a⟩

def scale (m : ℕ) (a : ℤ) : S.K m ⟶ S.K m :=
  ⟨S.kScale (fun _ => a)⟩

@[simp] lemma familyScale'_base (a : ℤ) :
    (S.familyScale' a).base = S.familyScale a := rfl

@[simp] lemma scale_base (m : ℕ) (a : ℤ) :
    (S.scale m a).base = S.kScale (fun _ => a) := rfl

@[reassoc (attr := simp)] lemma scale_kBase' (m : ℕ) (a : ℤ) :
    S.scale m a ≫ S.kBase' m = S.kBase' m :=
  SmFT.Hom.ext (S.kScale_base _)

@[reassoc (attr := simp)] lemma scale_kProj' (a : ℤ) (i : Fin m) :
    S.scale m a ≫ S.kProj' i = S.kProj' i ≫ S.familyScale' a :=
  SmFT.Hom.ext (S.kScale_proj _ i)

@[reassoc (attr := simp)] lemma scale_init (a : ℤ) :
    S.scale (m+1) a ≫ S.init m = S.init m ≫ S.scale m a := by
  refine S.K_ext ?_ (fun i => ?_) <;> simp

@[simp] lemma scale_one (m : ℕ) :
    S.scale m 1 = 𝟙 _ :=
  S.K_eq_iff.mpr (fun w => by simp)

@[reassoc] lemma scale_mul (m : ℕ) (a b : ℤ) :
    S.scale m (a*b) = S.scale m a ≫ S.scale m b :=
  S.K_eq_iff.mpr (fun w => by simp [mul_assoc, mul_left_comm])

@[simp] lemma familyScale'_one : S.familyScale' 1 = 𝟙 _ := by
  rw [← cancel_epi (S.kProj' (0 : Fin 1))]
  simp [← S.scale_kProj']

@[reassoc] lemma scale_diamond (m : ℕ) (a : ℤ) (γ : Gamma0 M) :
    S.scale m a ≫ S.diamond m γ = S.diamond m γ ≫ S.scale m a :=
  S.K_eq_iff.mpr (fun w => by simp [mul_div_assoc])

/-- Negation in the last factor. -/
def lastNeg (m : ℕ) : S.K (m+1) ⟶ S.K (m+1) :=
  ⟨S.kScale (Fin.lastCases (-1) (fun _ => 1))⟩

@[simp] lemma lastNeg_base (m : ℕ) :
    (S.lastNeg m).base = S.kScale (Fin.lastCases (-1) (fun _ => 1)) := rfl

@[reassoc (attr := simp)] lemma lastNeg_kBase' (m : ℕ) :
    S.lastNeg m ≫ S.kBase' (m+1) = S.kBase' (m+1) :=
  SmFT.Hom.ext (S.kScale_base _)

@[reassoc] lemma lastNeg_kProj' (i : Fin (m+1)) :
    S.lastNeg m ≫ S.kProj' i =
      S.kProj' i ≫ S.familyScale' (Fin.lastCases (-1) (fun _ => 1) i) :=
  SmFT.Hom.ext (S.kScale_proj _ i)

@[reassoc (attr := simp)] lemma lastNeg_last (m : ℕ) :
    S.lastNeg m ≫ S.kProj' (Fin.last m) = S.kProj' (Fin.last m) ≫ S.familyScale' (-1) := by
  rw [lastNeg_kProj', Fin.lastCases_last]

@[reassoc (attr := simp)] lemma lastNeg_init (m : ℕ) :
    S.lastNeg m ≫ S.init m = S.init m := by
  refine S.K_ext ?_ (fun i => ?_) <;> simp [lastNeg_kProj']

@[reassoc (attr := simp)] lemma lastNeg_involutive (m : ℕ) :
    S.lastNeg m ≫ S.lastNeg m = 𝟙 _ := by
  refine S.K_eq_iff.mpr (fun w => ?_)
  simp
  congr
  funext i
  induction i using Fin.lastCases <;> simp

@[reassoc] lemma lastNeg_diamond (m : ℕ) (γ : Gamma0 M) :
    S.lastNeg m ≫ S.diamond (m+1) γ = S.diamond (m+1) γ ≫ S.lastNeg m :=
  S.K_eq_iff.mpr (fun w => by simp [mul_div_assoc])

end Model

/-! ## Kummer -/

namespace KummerChart

variable {S : Model M} (c : KummerChart S) {m : ℕ}

def xi' : S.E' ⟶ SmFT.pOne ℚ := S.E'.pLift c.xi

def π (m : ℕ) : S.K (m+1) ⟶ (S.K m).prod (SmFT.pOne ℚ) :=
  SmFT.pair (S.init m) (S.last m ≫ c.xi')

@[reassoc (attr := simp)] lemma π_fst (m : ℕ) :
    c.π m ≫ SmFT.fst _ _ = S.init m :=
  SmFT.pair_fst ..

@[reassoc (attr := simp)] lemma π_snd (m : ℕ) :
    c.π m ≫ SmFT.snd _ _ = S.last m ≫ c.xi' :=
  SmFT.pair_snd ..

instance (m : ℕ) : IsProper (c.π m).base.hom := by
  let f := SmFT.fst (S.K m) (SmFT.pOne ℚ)
  have : IsProper ((c.π m).base.hom ≫ f.base.hom) := by
    change IsProper (c.π m ≫ SmFT.fst ..).base.hom
    rw [π_fst]
    infer_instance
  exact IsProper.of_comp _ f.base.hom

end KummerChart

namespace Model

variable (S : Model M) {m : ℕ}

lemma K_succ_pt_ext {x y : (S.kuga (m+1)).pt Qc}
    (h : (S.init m).base.pt x = (S.init m).base.pt y)
    (h' : (S.kProj (Fin.last m)).pt x = (S.kProj (Fin.last m)).pt y) :
    x = y := by
  refine S.kuga_pt_ext ?_ (Fin.lastCases h' (fun i => ?_))
  · rw [← S.kBase'_base, ← S.init_kBase', SmFT.comp_base, SFT.pt_comp, SFT.pt_comp, h]
  · rw [← S.kProj'_base, ← S.init_kProj', SmFT.comp_base, SFT.pt_comp, SFT.pt_comp, h]

/-- The last-variable chart at a fixed base point. -/
def lastChart (w : KCover m) (z : ℂ) : (S.kuga (m+1)).pt Qc :=
  S.unif (w.1, Fin.snoc w.2 z)

@[simp] lemma init_lastChart (w : KCover m) (z : ℂ) :
    (S.init m).base.pt (S.lastChart w z) = S.unif w := by
  simp [lastChart]

@[simp] lemma last_lastChart (w : KCover m) (z : ℂ) :
    (S.kProj (Fin.last m)).pt (S.lastChart w z) = S.expTotal (w.1, z) := by
  simp [lastChart]

lemma exists_lastChart {w : KCover m} {x : (S.kuga (m+1)).pt Qc}
    (h : S.unif w = (S.init m).base.pt x) : ∃ z, S.lastChart w z = x := by
  have h₀ : S.familyBase.pt ((S.kProj (Fin.last m)).pt x) = S.u w.1 := by
    rw [← SFT.pt_comp, kProj_familyBase, ← kBase'_base, ← init_kBase',
      SmFT.comp_base, SFT.pt_comp, ← h]
    simp
  obtain ⟨z, hz⟩ := S.surj_exp w.1 (S.E.mkPt _ (congrArg Subtype.val h₀))
  refine ⟨z, S.K_succ_pt_ext (by simpa) ?_⟩
  rw [last_lastChart]
  exact Subtype.ext (congrArg AGp.pt.val hz)

lemma lastChart_eq_iff {w : KCover m} {z t : ℂ} :
    S.lastChart w z = S.lastChart w t ↔ S.exp w.1 z = S.exp w.1 t := by
  refine ⟨fun h => AGp.pt.ext ?_, fun h => S.K_succ_pt_ext (by simp) (Subtype.ext ?_)⟩
  · simpa only [last_lastChart, expTotal_val] using
      congrArg Subtype.val (congrArg (S.kProj (Fin.last m)).pt h)
  · simp [h]

lemma lastNeg_lastChart (w : KCover m) (z : ℂ) :
    (S.lastNeg m).base.pt (S.lastChart w z) = S.lastChart w (-z) := by
  simp only [lastNeg_base, lastChart, kScale_unif]
  congr 2
  funext i
  induction i using Fin.lastCases <;> simp

end Model

namespace KummerChart

variable {S : Model M} (c : KummerChart S) {m : ℕ}

/-- Last coordinate of the Kummer map on the chart. -/
def ξ (z : ℍ) (t : ℂ) : (PSpace.rel (Fin 2) (Sp ℚ)).pt Qc :=
  c.xi'.base.pt (S.expTotal (z,t))

lemma ξ_relPt (z : ℍ) (t : ℂ) :
    PSpace.relPt (c.ξ z t) = c.xi.pt (S.exp z t).val :=
  PSpace.relPt_relLift (X := S.family) c.xi (S.expTotal (z,t))

lemma ξ_eq_iff (z : ℍ) (t t' : ℂ) :
    c.ξ z t = c.ξ z t' ↔ S.exp z t = S.exp z t' ∨ S.exp z t = -S.exp z t' := by
  rw [← PSpace.relPt_injective.eq_iff, ξ_relPt, ξ_relPt, c.xi_eq_iff]

lemma surj_ξ (z : ℍ) : Function.Surjective (c.ξ z) := by
  intro x
  obtain ⟨y, hy⟩ := c.xi_surj (S.u z).val (PSpace.relPt x)
  obtain ⟨t,rfl⟩ := S.surj_exp z y
  exact ⟨t, PSpace.relPt_injective ((c.ξ_relPt ..).trans hy)⟩

lemma π_lastChart (w : KCover m) (z : ℂ) :
    (c.π m).base.pt (S.lastChart w z) =
      SFT.pairPt (S.unif w) (c.ξ w.1 z) := by
  simp [π, ξ]

lemma surj_π_pt (m : ℕ) :
    Function.Surjective (fun x : (S.kuga (m+1)).pt Qc => (c.π m).base.pt x) := by
  intro p
  obtain ⟨w, hw⟩ := S.surj_unif m ((SFT.fst _ _).pt p)
  obtain ⟨z, hz⟩ := c.surj_ξ w.1 ((SFT.snd _ _).pt p)
  refine ⟨S.lastChart w z, (c.π_lastChart ..).trans ?_⟩
  refine SFT.prod_pt_ext ?_ ?_
  · rw [SFT.fst_pairPt]
    exact hw
  · rw [SFT.snd_pairPt, hz]

@[reassoc (attr := simp)] lemma lastNeg_π (m : ℕ) :
    S.lastNeg m ≫ c.π m = c.π m := by
  refine S.K_eq_iff.mpr (fun v => ?_)
  obtain ⟨w, hw⟩ := S.surj_unif m ((S.init m).base.pt (S.unif v))
  obtain ⟨z,hz⟩ := S.exists_lastChart hw
  rw [SmFT.comp_base, SFT.pt_comp, ← hz, S.lastNeg_lastChart,
    π_lastChart, π_lastChart, (c.ξ_eq_iff w.1 (-z) z).mpr (.inr (map_neg ..))]

lemma π_pt_eq_iff {x y : (S.kuga (m+1)).pt Qc} :
    (c.π m).base.pt x = (c.π m).base.pt y ↔
    x = y ∨ x = (S.lastNeg m).base.pt y := by
  constructor
  · intro h
    have h₁ : (S.init m).base.pt x = (S.init m).base.pt y := by
      rw [← c.π_fst, SmFT.comp_base, SFT.pt_comp, SFT.pt_comp, h]
    obtain ⟨w, hw⟩ := S.surj_unif m ((S.init m).base.pt x)
    obtain ⟨z,rfl⟩ := S.exists_lastChart hw
    obtain ⟨t,rfl⟩ := S.exists_lastChart (hw.trans h₁)
    rw [S.lastNeg_lastChart, S.lastChart_eq_iff, S.lastChart_eq_iff, map_neg, ← c.ξ_eq_iff]
    rw [π_lastChart, π_lastChart] at h
    simpa only [SFT.snd_pairPt] using congrArg (SFT.snd _ _).pt h
  · rintro (rfl|rfl)
    · rfl
    rw [← SFT.pt_comp, ← SmFT.comp_base, lastNeg_π]

end KummerChart

/-! ## Low degree -/

open Betti

/-- For the open Kuga–Sato variety of fiber dimension m,
there exist linear combinations `z` of scalar multiplications,
nonzero on fiberwise volume (holomorphic vertical degree m),
such that on Betti cohomology in degrees ≤ m, their image
is invariant by diamond `γ`. -/
class LowDegree : Prop where
  exists_z {M : ℕ} (S : Model M) (m : ℕ) (γ : Gamma0 M) :
    ∃ z : FreeAbelianGroup ℤ,
      FreeAbelianGroup.lift (fun a : ℤ => a^m) z ≠ 0 ∧
      ∀ i : ℤ, i ≤ m → ∀ x : cohom ℂ ((S.kuga m).pt Qc) i,
        let y := FreeAbelianGroup.lift (fun a =>
          pullH ℂ ((S.kScale (fun _ => a)).an Qc) i x) z
        pullH ℂ ((S.kDiamond γ m).an Qc) i y = y

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
