module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Pt
public import OAI.NumberTheory.RankCircuits.Analytic.HW.Variable

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve

variable {F K L : Type*} [Field F] [Field K] [Field L]
variable {E : WeierstrassCurve F} {B : WeierstrassCurve K} {D : WeierstrassCurve L}

namespace Pt

section Map
variable (f : F →+* K) (h : E.map f = B)

open scoped Classical in
/-- Transport points along a field map. -/
def map (f : F →+* K) (h : E.map f = B) : Pt E →+ Pt B :=
  h ▸ (letI := f.toAlgebra; Affine.Point.baseChange F K (W' := E.toAffine))

lemma map_injective : Function.Injective (map f h) := by
  classical
  subst B
  let := f.toAlgebra
  exact Affine.Point.map_injective (W' := E.toAffine) (Algebra.ofId F K)

@[simp] lemma map_eq_zero (P : Pt E) : map f h P = 0 ↔ P = 0 :=
  map_eq_zero_iff _ (map_injective f h)

lemma map_ne_zero {P : Pt E} (hp : P ≠ 0) : map f h P ≠ 0 :=
  (map_eq_zero ..).not.mpr hp

@[simp] lemma map_inj {P Q : Pt E} : map f h P = map f h Q ↔ P = Q :=
  (map_injective f h).eq_iff

@[simp] lemma x_map (P : Pt E) : (map f h P).x = f P.x := by
  subst B; cases P
  · exact (map_zero f).symm
  · rfl

@[simp] lemma y_map (P : Pt E) : (map f h P).y = f P.y := by
  subst B; cases P
  · exact (map_zero f).symm
  · rfl

@[simp] lemma dy_map (P : Pt E) : (map f h P).dy = f P.dy := by
  subst B
  simp [dy, map_ofNat]

lemma exists_map {Q : Pt B} (hx : Q.x ∈ Set.range f) (hy : Q.y ∈ Set.range f) :
    ∃ P, map f h P = Q := by
  by_cases hq : Q = 0
  · exact ⟨0, by rw [map_zero, hq]⟩
  subst B
  obtain ⟨u,hu⟩ := hx; obtain ⟨v,hv⟩ := hy
  have hns : E.toAffine.Nonsingular u v :=
    (Affine.map_nonsingular _ f.injective u v).mp (by rw [hu,hv]; exact ns hq)
  refine ⟨ofNS hns, eq_of_xy (map_ne_zero _ _ (ofNS_ne hns)) hq ?_ ?_⟩
  · rw [x_map, x_ofNS, hu]
  · rw [y_map, y_ofNS, hv]

lemma map_surjective (hf : Function.Surjective f) : Function.Surjective (map f h) :=
  fun _ => exists_map f h (hf _) (hf _)

lemma map_map (g : K →+* L) (hg : B.map g = D) (P : Pt E) :
    map g hg (map f h P) =
      map (g.comp f) (by rw [← E.map_map, h, hg]) P := by
  apply ext <;> simp

end Map

section Change
variable [E.IsElliptic]
variable {E' : WeierstrassCurve F} (c : VariableChange F) (h : c • E = E')

open scoped Classical in
/-- Transport points along a variable change. -/
def change (c : VariableChange F) (h : c • E = E') : Pt E ≃+ Pt E' :=
  h ▸ (HW.VC.equiv E c).symm

lemma x_change_symm {P : Pt E'} (hp : P ≠ 0) :
    ((change c h).symm P).x = (c.u:F)^2 * P.x + c.r := by
  subst E'; rw [← ofNS_ns hp]; rfl

lemma y_change_symm {P : Pt E'} (hp : P ≠ 0) :
    ((change c h).symm P).y = (c.u:F)^3 * P.y + c.s*(c.u:F)^2*P.x + c.t := by
  subst E'; rw [← ofNS_ns hp]; rfl

lemma x_change {P : Pt E} (hp : P ≠ 0) :
    (change c h P).x = (P.x - c.r) / (c.u:F)^2 := by
  have H : change c h P ≠ 0 := by simpa using hp
  have hx := x_change_symm c h H
  rw [AddEquiv.symm_apply_apply] at hx
  rw [hx, add_sub_cancel_right, mul_div_cancel_left₀ _ (pow_ne_zero _ c.u.ne_zero)]

lemma y_change {P : Pt E} (hp : P ≠ 0) :
    (change c h P).y = (P.y - c.s*(P.x - c.r) - c.t) / (c.u:F)^3 := by
  have H : change c h P ≠ 0 := by simpa using hp
  have hx := x_change_symm c h H
  have hy := y_change_symm c h H
  rw [AddEquiv.symm_apply_apply] at hx hy
  rw [hy, hx, eq_div_iff (pow_ne_zero _ c.u.ne_zero)]
  ring

lemma map_change [B.IsElliptic] {B' : WeierstrassCurve K} (d : VariableChange K)
    (hd : d • B = B') (f : F →+* K) (hf : E.map f = B) (hf' : E'.map f = B')
    (hc : c.map f = d) (P : Pt E) :
    map f hf' (change c h P) = change d hd (map f hf P) := by
  by_cases hp : P = 0
  · simp [hp]
  subst d
  apply ext
  · simp
  · rw [x_map, x_change _ _ hp, x_change _ _ (map_ne_zero _ _ hp), x_map]
    rw [map_div₀, map_sub, map_pow]; rfl
  · rw [y_map, y_change _ _ hp, y_change _ _ (map_ne_zero _ _ hp), x_map, y_map]
    rw [map_div₀, map_sub, map_sub, map_mul, map_sub, map_pow]; rfl

end Change

end Pt

/-! ## Rational curves -/

variable [CharZero F] [CharZero K] [CharZero L]

/-- Extend a rational curve. Uses Rat.castHom to avoid algebra diamonds. -/
abbrev spread (A : WeierstrassCurve ℚ) (F : Type*) [Field F] [CharZero F] :=
  A.map (Rat.castHom F)

lemma spread_map (A : WeierstrassCurve ℚ) (f : F →+* K) :
    (spread A F).map f = spread A K := by
  rw [spread, spread, WeierstrassCurve.map_map]
  exact congrArg A.map (Subsingleton.elim ..)

namespace Pt
variable {A : WeierstrassCurve ℚ} (f : F →+* K)

/-- Functoriality on a rational curve. -/
def act : Pt (spread A F) →+ Pt (spread A K) :=
  map f (spread_map A f)

variable (P : Pt (spread A F))

@[simp] lemma act_eq_zero : act f P = 0 ↔ P = 0 := map_eq_zero ..
@[simp] lemma x_act : (act f P).x = f P.x := x_map ..
@[simp] lemma y_act : (act f P).y = f P.y := y_map ..

@[simp] lemma act_id : act (RingHom.id F) P = P := by apply ext <;> simp

lemma act_act (g : K →+* L) : act g (act f P) = act (g.comp f) P := by apply ext <;> simp

lemma act_injective : Function.Injective (act (A := A) f) :=
  map_injective ..

@[simp] lemma act_inj {P Q : Pt (spread A F)} : act f P = act f Q ↔ P = Q :=
  (act_injective f).eq_iff

lemma exists_act {Q : Pt (spread A K)} (hx : Q.x ∈ Set.range f) (hy : Q.y ∈ Set.range f) :
    ∃ P : Pt (spread A F), act f P = Q :=
  exists_map f _ hx hy

section
variable [A.IsElliptic] {A' : WeierstrassCurve ℚ}

/-- Transport along the extension of a rational variable change. -/
abbrev spreadChange (c : VariableChange ℚ) (h : c • A = A') :
    Pt (spread A F) ≃+ Pt (spread A' F) :=
  change (c.map (Rat.castHom F)) (by rw [spread, spread, map_variableChange, h])

lemma spreadChange_act (c : VariableChange ℚ) (h : c • A = A') :
    spreadChange c h (act f P) = act f (spreadChange c h P) := by
  symm
  apply map_change
  rw [VariableChange.map_map]
  exact congrArg c.map (Subsingleton.elim ..)

end
end Pt
end OAI.NumberTheory.RankCircuits.XL.Reef
