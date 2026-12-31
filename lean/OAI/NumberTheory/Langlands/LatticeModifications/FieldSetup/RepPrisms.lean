module

public import OAI.NumberTheory.Langlands.LatticeModifications.RepDefs
public import OAI.NumberTheory.Langlands.AdeleBase

/-! Local splitting at finite places. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Matrix
local notation "mg" => GeneralLinearGroup.map

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F) (p : Nat.Primes)

def Wp : MGL S.n (Adele F) →* GL S.Main ℚ_[p.val] :=
  (mg (Adele.padic _)).comp S.W.toMonoidHom

def shearP : GL S.Main ℚ_[p.val] := mg (Adele.padic _) S.shear

variable {p} (v : AbovePrime S.E p)
local notation "w" => v.val.toPlace
local notation "C" => Place.Comp v.val.toPlace

def Bv : GL S.Main C := mg (algebraMap _ _) S.B

def down (σ : S.Emb) : AbovePrime F p :=
  ⟨v.val.restrict σ.toRingHom, (v.val.p_restrict _).trans v.property⟩

def up (σ : S.Emb) : (S.down v σ).val.toPlace.Comp →+* C :=
  Place.map σ.toRingHom rfl

def rowsAt (g : MGL S.n (Adele F)) : S.Rows C := fun σ =>
  mg (S.up v σ) (MGL.eval (S.down v σ).val.toPlace g)

lemma eval_splitAdele (g : MGL S.n (Adele F)) (σ : S.Emb) :
    mg (Adele.eval w).toRingHom (S.splitAdele g σ) = S.rowsAt v g σ := by
  ext i j
  exact Adele.map_apply σ.toRingHom (show Place.restrict w _ = _ from rfl) (g i j)

lemma Wv (hw : S.IsW S.W) (g : MGL S.n (Adele F)) :
    S.Bv v * mg (algebraMap _ _) (S.Wp p g) =
      S.splitW (S.rowsAt v g, S.rowsAt v g) * S.Bv v := by
  let e := GeneralLinearGroup.map (n := S.Main) (Adele.eval w).toRingHom
  have h1 : e (mg (algebraMap _ _) S.B) = S.Bv v := by ext; rfl
  have h2 : mg (algebraMap _ _) (S.Wp p g) =
      e (mg (Adele.map (algebraMap ℚ S.E)) (S.W g)) := by
    ext i j
    exact (Adele.eval_map_rat_finite v (S.W g i j)).symm
  rw [h2, hw, map_mul, map_mul, map_inv, h1, ←mul_assoc, mul_inv_cancel_left]
  simp only [e, S.map_splitW, S.eval_splitAdele v]

variable (p)

lemma Wp_congr (hw : S.IsW S.W) {g g' : MGL S.n (Adele F)}
    (h : ∀ t : AbovePrime F p, MGL.eval t.val.toPlace g = MGL.eval t.val.toPlace g') :
    S.Wp p g = S.Wp p g' := by
  obtain ⟨u, hu⟩ := FinPlace.p_surjective (K := S.E) p
  obtain ⟨t⟩ : Nonempty (AbovePrime S.E p) := ⟨⟨u, hu⟩⟩
  apply glMap_injective (algebraMap _ t.val.toPlace.Comp) (RingHom.injective _)
  apply mul_left_cancel (a := S.Bv t)
  rw [Wv _ _ hw, Wv _ _ hw]
  have : S.rowsAt t g = S.rowsAt t g' := by funext; unfold rowsAt; rw [h]
  rw [this]

lemma eval_split_finite (t : FinPlace F) (x) :
    MGL.eval t.toPlace (MGL.split S.n F x) = 1 := by
  change mg (Adele.eval t.toPlace).toRingHom
    (GeneralLinearGroup.scalar _ (MGL.splitUnit S.n F x)) = _
  rw [GeneralLinearGroup.map_scalar]
  refine Eq.trans (congrArg _ ?_) (map_one (GeneralLinearGroup.scalar _))
  exact Idele.split_finite _ _ t

lemma padic_oo (r : ℝ) :
    mg (Adele.padic p.val) (Rep.oo S.Main r) = 1 := by
  rw [Rep.oo, GeneralLinearGroup.map_scalar]
  refine Eq.trans (congrArg _ ?_) (map_one (GeneralLinearGroup.scalar _))
  ext
  apply (algebraMap _ (FinPlace.rat p.val).toPlace.Comp).injective
  change algebraMap _ _ (Adele.padic _ (Idele.archScalar ℚ _).val) = algebraMap _ _ 1
  rw [map_one]
  rw [Adele.algebraMap_padic]
  exact congrArg Units.val (Idele.archScalar_finite _ _ _)

lemma absWp (hw : S.IsW S.W) (g : MGL S.n (Adele F)) (c r : ℝ) :
    mg (Adele.padic p.val) (S.absAdele g c r) = S.Wp p g * S.shearP p := by
  rw [absAdele, map_mul, map_mul, padic_oo, one_mul]
  apply congrArg₂ (· * ·) _ rfl
  apply S.Wp_congr p hw
  intro t
  rw [map_mul, eval_split_finite, one_mul]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
