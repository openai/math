module

public import OAI.NumberTheory.Langlands.Harmonic.ModelE
public import OAI.NumberTheory.Langlands.Harmonic.MotionPanels
import OAI.NumberTheory.Langlands.Aug

/-!
# Exterior product on quotients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Context

open CategoryTheory

variable {Z : Type} [Group Z] (n m : ℕ) {c : Context Z}

def west : free Z (n+m) ⟶ free Z n := toFree fun i => coord _ (Fin.castAdd _ i)
def east : free Z (n+m) ⟶ free Z m := toFree fun i => coord _ (Fin.natAdd _ i)

variable {n m}

lemma comp_west (f : c ⟶ free Z (n+m)) (i) :
    (f ≫ west n m).label i = f.label (Fin.castAdd _ i) := by simp [west]

lemma comp_east (f : c ⟶ free Z (n+m)) (i) :
    (f ≫ east n m).label i = f.label (Fin.natAdd _ i) := by simp [east]

def across (f : c ⟶ free Z n) (g : c ⟶ free Z m) : c ⟶ free Z (n+m) :=
  toFree (Fin.append f.label g.label)

lemma across_west (f : c ⟶ free Z n) (g : c ⟶ free Z m) : across f g ≫ west n m = f :=
  hom_ext fun i => by rw [comp_west,across,toFree_label,Fin.append_left]

lemma across_east (f : c ⟶ free Z n) (g : c ⟶ free Z m) : across f g ≫ east n m = g :=
  hom_ext fun i => by rw [comp_east,across,toFree_label,Fin.append_right]

lemma across_ext {f g : c ⟶ free Z (n+m)}
    (p : f ≫ west n m = g ≫ west n m) (q : f ≫ east n m = g ≫ east n m) : f = g := by
  refine hom_ext fun i => ?_
  induction i using Fin.addCases with
  | left => rw [←comp_west,←comp_west,p]
  | right => rw [←comp_east,←comp_east,q]

end OAI.NumberTheory.Langlands.FundamentalCurve.Context

namespace OAI.NumberTheory.Langlands.PTensor

variable {A B C D : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup C] [NormedSpace ℂ C]
  [NormedAddCommGroup D] [NormedSpace ℂ D]

def reed :
    A ⊗π[ℂ] B ⊗π[ℂ] (C ⊗π[ℂ] D) →L[ℂ] A ⊗π[ℂ] C ⊗π[ℂ] (B ⊗π[ℂ] D) :=
  lift (zip (tmul ℂ) (tmul ℂ))

lemma reed_invol :
    reed.comp (reed (A := A) (B := B) (C := C) (D := D)) = .id _ _ := by
  ext x y
  induction x with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ hx hy => simp only [add_apply,map_add,hx,hy]
  | tmul =>
    induction y with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ hx hy => simp only [map_add,hx,hy]
    | tmul => simp [reed,zip_tmul_tmul]

def interchange4 :
    A ⊗π[ℂ] B ⊗π[ℂ] (C ⊗π[ℂ] D) ≃L[ℂ] A ⊗π[ℂ] C ⊗π[ℂ] (B ⊗π[ℂ] D) :=
  ContinuousLinearEquiv.equivOfInverse' reed reed reed_invol reed_invol

lemma interchange4_tmul (x : A) (y : B) (z : C) (w : D) :
    interchange4 ((x ⊗πₜ[ℂ] y) ⊗πₜ[ℂ] (z ⊗πₜ[ℂ] w)) =
      (x ⊗πₜ[ℂ] z) ⊗πₜ[ℂ] (y ⊗πₜ[ℂ] w) := by
  change reed _ = _
  simp [reed,zip_tmul_tmul]

end OAI.NumberTheory.Langlands.PTensor

namespace OAI.NumberTheory.Langlands.Harmonic

open Arena PTensor FundamentalCurve.Context CategoryTheory HeckeLFunctions

variable {K : Type} [Group K] [TopologicalSpace K]
  (H : Harmonic K)
  {Γ Δ : Type} [Group Γ] [Group Δ] {n m : ℕ}
  (s : Routine K Γ n) (t : Routine K Δ m)

namespace Routine

omit [TopologicalSpace K]

/-- Concatenated powers with external action. -/
def external : Routine K (Γ × Δ) (n+m) where
  sub g := across (west n m ≫ s.sub g.1) (east n m ≫ t.sub g.2)
  one := across_ext (by simp [s.one,across_west]) (by simp [t.one,across_east])
  mul g h := across_ext
    (by rw [Category.assoc, across_west, across_west, ←Category.assoc, across_west]; simp [s.mul])
    (by rw [Category.assoc, across_east, across_east, ←Category.assoc, across_east]; simp [t.mul])

lemma external_west (g) : (s.external t).sub g ≫ west n m = west n m ≫ s.sub g.1 :=
  across_west ..

lemma external_east (g) : (s.external t).sub g ≫ east n m = east n m ≫ t.sub g.2 :=
  across_east ..

end Routine

variable (n m)

/-- Exterior product. -/
def exteriorR : H.R n ⊗π[ℂ] H.R m ≃L[ℂ] H.R (n+m) :=
  (tensEquiv _ _).toContinuousLinearEquiv.trans (H.unary.joinEquiv n m)

lemma exteriorR_tmul (x y) :
    H.exteriorR n m (x ⊗πₜ[ℂ] y) =
      H.pullR (west n m) x * H.pullR (east n m) y := by
  have h : H.pullR (west n m) = H.unary.reindex (Fin.castAdd m) := by
    apply pow_ext; simp [west]
  have k : H.pullR (east n m) = H.unary.reindex (Fin.natAdd n) := by
    apply pow_ext; simp [east]
  rw [h,k]
  exact Arena.join_box ..

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Exterior product with coefficients. -/
def exteriorRE :
    H.RE E n ⊗π[ℂ] H.RE F m ≃L[ℂ] H.RE (E ⊗π[ℂ] F) (n+m) :=
  interchange4.trans (PTensor.congr (.refl ℂ _) (H.exteriorR n m))

variable {n m}

lemma exteriorRE_tmul (x : H.RE E n) (y : H.RE F m) :
    H.exteriorRE n m (x ⊗πₜ[ℂ] y) =
      H.prodRE _ (tmul ℂ)
        (H.pullRE (west n m) (.id _ _) x)
        (H.pullRE (east n m) (.id _ _) y) := by
  induction x using PTensor.induction_on with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ hx hy => simp [hx,hy]
  | tmul =>
    induction y using PTensor.induction_on with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ hx hy => simp [hx,hy]
    | tmul =>
      rw [exteriorRE,ContinuousLinearEquiv.trans_apply,interchange4_tmul,congr_tmul,
        exteriorR_tmul]
      simp [prodRE,pullRE]

lemma exteriorRE_homog {d d' x y}
    (hx : (H.grE E n).Homog d x) (hy : (H.grE F m).Homog d' y) :
    (H.grE (E ⊗π[ℂ] F) (n+m)).Homog (d+d')
      (H.exteriorRE n m (x ⊗πₜ[ℂ] y)) := by
  rw [exteriorRE_tmul]
  exact H.prodRE_homog _ (H.pullRE_pres _ _ hx) (H.pullRE_pres _ _ hy)

variable (a : RAct Γ E) (b : RAct Δ F)

private lemma pullRE_square {c d : ℕ} (f : free (TimeGroup K) c ⟶ free (TimeGroup K) d)
    (u v) (h : u ≫ f = f ≫ v) (ρ : E →L[ℂ] E) (x) :
    H.pullRE f (.id _ _) (H.pullRE v ρ x) = H.pullRE u ρ (H.pullRE f (.id _ _) x) := by
  rw [← ContinuousLinearMap.comp_apply,← H.pullRE_comp,
    ← ContinuousLinearMap.comp_apply (g := H.pullRE u ρ),← H.pullRE_comp,h]
  rfl

lemma exteriorRE_eqv (g z) :
    H.exteriorRE n m
      (map (H.pullRE (s.sub g.1) (a g.1)) (H.pullRE (t.sub g.2) (b g.2)) z) =
      H.pullRE ((s.external t).sub g) (a.external b g) (H.exteriorRE n m z) := by
  induction z with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ hx hy => simp [hx,hy]
  | tmul =>
    rw [map_tmul,exteriorRE_tmul,exteriorRE_tmul,
      H.pullRE_square _ _ _ (s.external_west t g),
      H.pullRE_square _ _ _ (s.external_east t g)]
    exact (prodTwist_natural _ _ _ _ _ _ _ (fun _ _ => map_tmul ..) _ _).symm

/-- First conclusion of prop:qproduct in the model.
Each invariant space here represents the whole graded sum by
`invar_decomposition`. -/
theorem quotient_product [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (h : H.TightForms) :
    ∃ e : H.invar s.sub a ⊗π[ℂ] H.invar t.sub b ≃L[ℂ]
        H.invar (s.external t).sub (a.external b),
      ∀ x y, (e (x ⊗πₜ[ℂ] y)).val = H.exteriorRE n m (x.val ⊗πₜ[ℂ] y.val) := by
  obtain ⟨u,hu⟩ := RAct.product (H.action_tame s h a).1 (H.action_tame t h b).1
    (Separates.tensor separates_finite (H.separates_R _))
  obtain ⟨v,hv⟩ := RAct.fixed_transport
    (a := (a.tensor (H.action s)).external (b.tensor (H.action t)))
    (b := (a.external b).tensor (H.action (s.external t)))
    (H.exteriorRE n m) (H.exteriorRE_eqv s t a b)
  refine ⟨u.trans v,fun x y => (hv _).trans ?_⟩
  exact congrArg (H.exteriorRE n m) (hu x y)

end OAI.NumberTheory.Langlands.Harmonic

namespace OAI.NumberTheory.Langlands.CGrade

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (g : CGrade V) {Γ : Type} (r : Γ → V →L[ℂ] V)

theorem fixed_decomposition (h : ∀ i, g.Pres g (r i)) :
    ∃ e : ((d : g.degrees) → g.fixedPiece r d) ≃L[ℂ] fixed r,
      ∀ x, (e x).val = ∑ d, (x d).val := by
  let f : ((d : g.degrees) → g.fixedPiece r d) →L[ℂ] V :=
    ∑ d, (Submodule.subtypeL _).comp (ContinuousLinearMap.proj d)
  have eq x : f x = ∑ d, (x d).val := sum_apply ..
  let a := f.codRestrict (fixed r) (fun x => by
    rw [eq]
    exact Submodule.sum_mem _ fun d _ => (x d).prop.2)
  let b : fixed r →L[ℂ] ((d : g.degrees) → g.fixedPiece r d) :=
    ContinuousLinearMap.pi fun d =>
      ((g.proj d).comp (fixed r).subtypeL).codRestrict _ (fun x => g.proj_fixedPiece r h x.prop d)
  refine ⟨ContinuousLinearEquiv.equivOfInverse' a b ?_ ?_,eq⟩
  · refine ContinuousLinearMap.ext fun x => Subtype.ext ((eq (b x)).trans ?_)
    exact (Finset.sum_attach _ (fun d => g.proj d x.val)).trans (g.decomp x.val)
  · refine ContinuousLinearMap.ext fun x => funext fun d => Subtype.ext ?_
    change g.proj d (f x) = (x d).val
    rw [eq,map_sum,Finset.sum_eq_single d]
    · exact Homog.proj_self (x d).prop.1
    · intro j _ hj
      have hj' : g.Homog j (x j).val := (x j).prop.1
      rw [hj'.proj,ite_eq_right (fun e => hj (Subtype.ext e.symm))]
    · simp

end OAI.NumberTheory.Langlands.CGrade

namespace OAI.NumberTheory.Langlands.Harmonic

open FundamentalCurve.Context CategoryTheory

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)
  {Γ : Type} {n : ℕ}
  (s : Γ → (free (TimeGroup K) n ⟶ free (TimeGroup K) n))
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (a : Γ → E →L[ℂ] E)

theorem invar_decomposition :
    ∃ e : ((d : (H.grE E n).degrees) → H.invarPiece s a d) ≃L[ℂ] H.invar s a,
      ∀ x, (e x).val = ∑ d, (x d).val :=
  (H.grE E n).fixed_decomposition _ fun _ => H.pullRE_pres ..

theorem invarPiece_outside {d} (h : d ∉ (H.grE E n).degrees) :
    H.invarPiece s a d = ⊥ :=
  bot_unique fun _ hx => CGrade.Homog.zero hx.1 h

end OAI.NumberTheory.Langlands.Harmonic
