module

public import OAI.NumberTheory.Transcendence.Exponential.RR.FSpec
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Comparison

/-!
# Complex transport as holonomy substitution

We evaluate (truncated word) holonomy by substituting a tuple
of nilpotent matrices. This gives the horizontal solution.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.F

open Curves Matrix KaehlerDifferential
open scoped Kronecker

variable {k α I : Type} [Field k]
  [Fintype α] [Fintype I] [DecidableEq I]
  {r : ℕ} {M : α → Matrix I I k}

namespace Stops

variable {R S : Type} [CommRing R] [CommRing S]

omit [Fintype α] in
lemma prod_map (M : α → Matrix I I k) (σ : k →+* R) (l : List α) :
    (l.map fun a => (M a).map σ).prod = (l.map M).prod.map σ := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, Matrix.map_mul]

/-- Word substitution, after embedding the matrix entries. -/
def subst (h : Stops M r) (σ : k →+* R) : TWords R α r →ₐ[R] Matrix I I R :=
  Series.eval (fun a => (M a).map σ) (by
    intro l hl
    rw [prod_map, h l hl]; simp)

lemma subst_apply (h : Stops M r) (σ : k →+* R) (u : TWords R α r) :
    h.subst σ u = ∑ w : Word α r, u w • (w.val.map M).prod.map σ := by
  simp_rw [subst, Series.eval_apply, prod_map]

lemma subst_map (h : Stops M r) (σ : k →+* R) (τ : R →+* S) (u : TWords R α r) :
    h.subst (τ.comp σ) (Series.map τ u) = (h.subst σ u).map τ := by
  ext i j
  simp [subst_apply, Matrix.sum_apply]

@[simp]
lemma subst_X (h : Stops M r) (σ : k →+* R) (a : α) :
    h.subst σ (Series.X a) = (M a).map σ :=
  Series.eval_X ..

/-- Differential of the word series. -/
def rhs (v : α → R) (u : TWords R α r) : TWords R α r :=
  (∑ a, v a • Series.X a) * u

lemma subst_rhs (h : Stops M r) (σ : k →+* R) (v : α → R) (u : TWords R α r) :
    h.subst σ (rhs v u) = (∑ a, v a • (M a).map σ) * h.subst σ u := by
  simp [rhs]

@[simp]
lemma rhs_nil (v : α → R) (u : TWords R α r) : rhs v u [] = 0 := by
  change Series.aug (rhs v u) = 0
  simp [rhs]

lemma rhs_cons (v : α → R) (u : TWords R α r)
    (a : α) (l : List α) (hl : (Bound.fin r).Allows (a :: l).length) :
    rhs v u (a :: l) = v a * u l := by
  classical
  simp [rhs, Finset.sum_mul, Series.X_mul_apply_cons _ _ _ hl]

end Stops

section
variable {A : Type} [CommRing A] [Algebra k A]
  (ω : α → Ω[A⁄k])
  {σ : k →+* ℂ} {x y z : Sol σ A} [IsAnalyticCurve (Sol σ A)]

namespace Stops

lemma word_deriv (γ : πpath x y) (w : Word α r) :
    HasPathDerivAt (fun _ p => regularHolonomy ω (.fin r) p w) γ
      (fun u z => rhs (fun a => (oneForm σ (ω a)).eval u z)
        (regularHolonomy ω (.fin r) γ) w) := by
  rcases w with ⟨(_|⟨a,l⟩), hw⟩
  · simpa [regularHolonomy] using HasPathDerivAt.const γ 1
  · simp only [rhs_cons _ _ _ _ hw]
    exact holonomy_deriv_cons _ γ _ _ hw

lemma subst_fundamental (h : Stops M r) (x : Sol σ A) :
    Fundamental ω M x (fun _ γ => h.subst σ (regularHolonomy ω (.fin r) γ)) where
  initial := by rw [regularHolonomy, holonomy_refl, map_one]
  deriv γ i j := by
    simp_rw [← h.subst_rhs, subst_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact HasPathDerivAt.sum (fun w _ => (word_deriv ω γ w).mul_const _)

/-- Prefixing a product to a solution cascades, yielding uniqueness by
descending induction since long prefixes vanish. -/
lemma fundamental_unique (h : Stops M r) {T S : PathFn x (Matrix I I ℂ)}
    (hT : Fundamental ω M x T) (hS : Fundamental ω M x S) (γ : πpath x y) :
    T γ = S γ := by
  let P (l : List α) := (l.map (fun a => (M a).map σ)).prod
  have d {F : PathFn x (Matrix I I ℂ)} (hF : Fundamental ω M x F)
      (l : List α) (i j : I) {z} (p : πpath x z) :
      HasPathDerivAt (fun _ q => (P l * F q) i j) p
        (fun u t => (∑ a, (oneForm σ (ω a)).eval u t • (P (l ++ [a]) * F p)) i j) := by
    have D : HasPathDerivAt (fun _ q => (P l * F q) i j) p
        (fun u t => (P l * ((∑ a, (oneForm σ (ω a)).eval u t • (M a).map σ) * F p)) i j) := by
      exact HasPathDerivAt.sum (s := Finset.univ)
        (fun k _ => (hF.deriv p k j).const_mul (P l i k))
    refine D.congr (fun u t _ _ => ?_)
    simp [Matrix.sum_mul, Matrix.mul_sum, P, Matrix.mul_assoc]
  have aux (n : ℕ) (l : List α) (hl : r < l.length + n) {z} (p : πpath x z) :
      P l * T p = P l * S p := by
    induction n generalizing l z with
    | zero => simp [P, prod_map, h l (by omega)]
    | succ n ih =>
      ext i j
      refine PathFn.unique_all (F := fun _ q => (P l * T q) i j)
        (G := fun _ q => (P l * S q) i j) ?_ ?_ p
      · rw [hT.initial, hS.initial]
      · intro y q
        refine ⟨_, d hT l i j q, (d hS l i j q).congr (fun u z _ _ => ?_)⟩
        simp_rw [ih (l ++ [_]) (by simp; omega)]
  simpa [P] using aux (r+1) [] (by simp) γ

lemma fundamental_parallel (h : Stops M r) (x : Sol σ A) :
    Fundamental ω M x (fun _ γ => parallel ω M γ) :=
  Classical.epsilon_spec ⟨_, h.subst_fundamental ω x⟩

lemma fundamental_iff (h : Stops M r) (T : PathFn x (Matrix I I ℂ)) :
    Fundamental ω M x T ↔ ∀ y (γ : πpath x y), T γ = parallel ω M γ := by
  refine ⟨fun hT _ γ => h.fundamental_unique ω hT (h.fundamental_parallel ω x) γ, fun e => ?_⟩
  rw [show T = (fun _ γ => parallel ω M γ) from funext fun y => funext (e y)]
  exact h.fundamental_parallel ω x

lemma parallel_eq (h : Stops M r) (γ : πpath x y) :
    parallel ω M γ = h.subst σ (regularHolonomy ω (.fin r) γ) :=
  h.fundamental_unique ω (h.fundamental_parallel ω x) (h.subst_fundamental ω x) γ

lemma parallel_refl (h : Stops M r) (x : Sol σ A) :
    parallel ω M (.refl x) = 1 :=
  (h.fundamental_parallel ω x).initial

lemma parallel_trans (h : Stops M r) (p : πpath x y) (q : πpath y z) :
    parallel ω M (p.trans q) = parallel ω M q * parallel ω M p := by
  simp only [h.parallel_eq (σ := σ) ω, regularHolonomy, holonomy_trans, map_mul]

lemma parallel_mul (h : Stops M r) (p : πpath x y) :
    parallel ω M p * parallel ω M p.symm = 1 :=
  by rw [← h.parallel_trans, Path.Homotopic.Quotient.symm_trans, h.parallel_refl]

lemma parallel_zero (p : πpath x y) : parallel ω (fun _ => (0 : Matrix I I k)) p = 1 := by
  have h : Stops (fun _ : α => (0 : Matrix I I k)) 0 := by
    intro l hl
    cases l with
    | nil => simp at hl
    | cons => simp
  have g : Fundamental ω (fun _ => (0 : Matrix I I k)) x (fun _ _ => 1) := by
    refine ⟨rfl, fun γ i j => ?_⟩
    simpa using HasPathDerivAt.const γ ((1 : Matrix I I ℂ) i j)
  exact ((h.fundamental_iff ω _).mp g _ p).symm

lemma parallel_restrict (h : Stops M r) {B : Type} [CommRing B] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B] [IsAnalyticCurve (Sol σ B)]
    {u v : Sol σ B} (p : πpath u v) :
    parallel ω M (p.map (Sol.restrictC A)) =
      parallel (omegaMap (IsScalarTower.toAlgHom k A B) ∘ ω) M p := by
  rw [h.parallel_eq, h.parallel_eq]
  congr 1
  ext l hl
  rw [regularHolonomy_apply _ _ hl, regularHolonomy_apply _ _ hl,
    regularWord.restrict, List.map_map]

end Stops

omit [IsAnalyticCurve (Sol σ A)] in
@[simp] lemma parallel_cast (M : α → Matrix I I k) (p : πpath x y)
    {x' y'} (hx : x' = x) (hy : y' = y) :
    parallel ω M (p.cast hx hy) = parallel ω M p := by
  subst x' y'
  simp

end

/-! ## Sheets -/

variable {A D : Type} [CommRing A] [Algebra k A] {Y : FinEt k A}

lemma finite_over {Ω : Type} [Field Ω] {σ : k →+* Ω} (x : Sol σ A) :
    Finite (Over Y x) :=
  Set.finite_coe_iff.mpr (Sol.finite_restrictFiber Y x)

variable [Algebra k qbar] {a : Point k A}

lemma GaloisCover.nonempty (h : GaloisCover Y a) : Nonempty (Sheet Y a) := by
  obtain ⟨p⟩ := h.point
  refine ⟨⟨p.val.extend _, ?_⟩⟩
  ext x : 1
  change algebraMap k qbar ((p.val.restrict A) x) = _
  rw [p.property]
  rfl

section
variable {Ω : Type} [Field Ω] {σ : k →+* Ω}

@[simp]
lemma conjugate_apply (v : Sol σ qbar) (p : Sheet Y a) (y : Y) :
    (conjugate v p).val y = v (p.val y) := rfl

lemma bijective_conjugate (v : Sol σ qbar) :
    Function.Bijective (conjugate (a := a) (Y := Y) v) := by
  have inj : Function.Injective v := v.toRingHom.injective
  refine ⟨fun p q e => Subtype.ext (Sol.ext fun y => inj ?_), fun p => ?_⟩
  · simpa using congrArg (fun z => z.val y) e
  have lifts (y : Y) : ∃ t, v t = p.val y := by
    let := v.toRingHom.toAlgebra
    let := (a.extend (algebraMap k qbar)).toRingHom.toAlgebra
    let := (a.extend σ).toRingHom.toAlgebra
    let : IsScalarTower A qbar Ω := .of_algebraMap_eq (fun x => (v.commutes (a x)).symm)
    let t : algebraicClosure qbar Ω := ⟨p.val y, mem_algebraicClosure_iff.mpr (by
      let g : Y →ₐ[A] Ω := ⟨p.val.toRingHom, fun x => DFunLike.congr_fun p.property x⟩
      exact (((Algebra.IsIntegral.isIntegral (R := A) y).map g).tower_top).isAlgebraic)⟩
    obtain ⟨x,h⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := qbar)).2 t
    exact ⟨x, congrArg Subtype.val h⟩
  choose q hq using lifts
  let q' : Sol (algebraMap k qbar) Y :=
    { toFun := q
      map_one' := inj (by simp [hq])
      map_mul' := fun _ _ => inj (by simp [hq])
      map_zero' := inj (by simp [hq])
      map_add' := fun _ _ => inj (by simp [hq])
      commutes' := fun x => inj (by change v (q _) = _; simp [hq]) }
  refine ⟨⟨q', Sol.ext fun x => inj ?_⟩, Subtype.ext (Sol.ext hq)⟩
  change v (q (algebraMap A Y x)) = v (algebraMap k qbar (a x))
  rw [v.commutes, hq]
  exact DFunLike.congr_fun p.property x

/-- The enumeration of sheets at an embedding. -/
def frame (e : D ≃ Sheet Y a) (v : Sol σ qbar) : D ≃ Over Y (a.extend σ) :=
  e.trans (Equiv.ofBijective (conjugate v) (bijective_conjugate v))

end

section

variable {σ : k →+* ℂ} {x y z : Sol σ A}

/-- Transport sheets along a path via covering monodromy. -/
def travel (Y : FinEt k A) (p : πpath x y) : Over Y x ≃ Over Y y :=
  (Covering.action (Y.proj_finCovering σ).covering).act p

omit [Algebra k qbar] in
@[simp] lemma travel_refl (x : Sol σ A) : travel Y (.refl x) = Equiv.refl _ :=
  PathAction.act_refl ..

omit [Algebra k qbar] in
lemma travel_trans (p : πpath x y) (q : πpath y z) (s : Over Y x) :
    travel Y (p.trans q) s = travel Y q (travel Y p s) :=
  PathAction.act_trans ..

def loopPerm (e : D ≃ Sheet Y a) (v : Sol σ qbar) (γ : Loops a σ) : Equiv.Perm D :=
  (frame e v).trans ((travel Y γ).trans (frame e v).symm)

lemma sheets_apply [DecidableEq D] (e : D ≃ Sheet Y a) (v : Sol σ qbar)
    (γ : Loops a σ) (i j : D) :
    sheets e v γ i j = if loopPerm e v γ j = i then 1 else 0 := by
  classical
  rw [sheets, of_apply]
  exact if_congr ((frame e v).symm_apply_eq.symm) rfl rfl

end

section

variable {σ : k →+* ℂ} (e : D ≃ Sheet Y a) (v : Sol σ qbar)

lemma loopPerm_one : loopPerm e v 1 = Equiv.refl _ := by
  change loopPerm e v (Path.Homotopic.Quotient.refl _) = _
  simp [loopPerm]

lemma loopPerm_mul (γ δ : Loops a σ) (j : D) :
    loopPerm e v (γ * δ) j = loopPerm e v γ (loopPerm e v δ j) := by
  change loopPerm e v (Path.Homotopic.Quotient.trans δ γ) j = _
  simp [loopPerm, travel_trans]

lemma sheets_one [DecidableEq D] : sheets e v 1 = 1 := by
  ext
  rw [sheets_apply, loopPerm_one, Equiv.refl_apply, one_apply]
  exact if_congr eq_comm rfl rfl

lemma sheets_mul [Fintype D] (γ δ : Loops a σ) :
    sheets e v (γ * δ) = sheets e v γ * sheets e v δ := by
  classical
  ext
  rw [sheets_apply, loopPerm_mul]
  simp [mul_apply, sheets_apply]

namespace Stops

variable (ω : α → Ω[A⁄k]) [IsAnalyticCurve (Sol σ A)]

lemma monodromy_one [DecidableEq D] (h : Stops M r) :
    monodromy ω M e v 1 = 1 := by
  rw [monodromy, sheets_one]
  rw [show parallel ω M (1 : Loops a σ) = 1 from h.parallel_refl _ _, one_kronecker_one]

lemma monodromy_mul [Fintype D] (h : Stops M r) (γ δ : Loops a σ) :
    monodromy ω M e v (γ * δ) = monodromy ω M e v γ * monodromy ω M e v δ := by
  rw [monodromy, sheets_mul]
  have : parallel ω M (γ * δ) = parallel ω M γ * parallel ω M δ :=
    h.parallel_trans ω δ γ
  rw [this, mul_kronecker_mul, monodromy, monodromy]

end Stops
end

/-! ## Certificate -/

variable [CurveConn]

omit [Algebra k qbar] in
lemma line_geoConn [NumberField k] (l : Line k) : GeoConn k l.R := by
  let σ := (IsAlgClosed.lift (R := ℚ) (M := ℂ) (S := k)).toRingHom
  exact (CurveConn.iff_connected _ σ).mpr ((l.solEquiv σ).symm.surjective.connectedSpace (l.solEquiv σ).symm.continuous)

lemma equiv_sheet [CurveTopo] [SmoothCurve k A]
    (g : GeoConn k A) (a b : Point k A) : Nonempty (Sheet Y a ≃ Sheet Y b) := by
  let σ := qbar.val.toRingHom.comp (algebraMap k qbar)
  let v : Sol σ qbar := ⟨qbar.val.toRingHom, fun _ => rfl⟩
  have := g.pathConnected σ
  let p : πpath (a.extend σ) (b.extend σ) :=
    .mk (PathConnectedSpace.somePath _ _)
  exact ⟨(frame (.refl _) v).trans ((travel Y p).trans (frame (.refl _) v).symm)⟩

theorem complex_certificate [CurveTopo] [FreeCurve] [SmoothCurve k A] [NumberField k]
    (g : GeoConn k A) (a : Point k A) :
    ComplexCertificate k A a where
  tests := by
    have t (σ : k →+* ℂ) : (⊤ : Subgroup (Loops a σ)).FG := by
      have := g.connected σ
      obtain ⟨β,_,⟨b⟩⟩ := FreeCurve.exists_basis A σ
      let f := (b.loops (a.extend σ)).symm
      exact Group.fg_def.mp (Group.fg_of_surjective (f := f.toMonoidHom) f.surjective)
    choose s hs using t
    exact ⟨⟨fun σ => s σ, hs⟩, fun σ => (s σ).finite_toSet⟩
  sheets _ b := ⟨finite_over _, equiv_sheet g a b⟩
  conjugates _ _ _ _ v := bijective_conjugate v
  horizontal _ _ _ _ _ _ _ _ h σ x T := by
    have : IsAnalyticCurve (Sol σ A) := analyticCurve
    exact h.fundamental_iff _ T

end OAI.NumberTheory.Transcendence.Exponential.RR.F
