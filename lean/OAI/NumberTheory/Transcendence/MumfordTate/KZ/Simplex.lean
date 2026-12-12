module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Times
public import Mathlib.Data.Fin.Tuple.Sort
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.CertIntegral

/-!
# Simplex partition of a cube for KZ integrals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect

open Set Filter Topology

open MeasureTheory Betti
variable {n : ℕ}

lemma box_ae_tile : @box n =ᵐ[volume] tile :=
  Measure.pi_Ioo_ae_eq_pi_Icc

lemma ordered_tile : ordered n ⊆ tile :=
  fun _ hx => mem_tile.mpr hx.2

namespace Staircase

abbrev P (n : ℕ) := Equiv.Perm (Fin n)

def chamber (e : P n) : Set (BoxSpace n) :=
  (fun x => x ∘ e) ⁻¹' ordered n

lemma cover : ⋃ e : P n, chamber e = tile := by
  refine (iUnion_subset fun e x hx => ?_).antisymm ?_
  · exact mem_tile.mpr (e.surjective.forall.mpr hx.2)
  · intro x hx
    exact mem_iUnion.mpr ⟨_, Tuple.monotone_sort (OrderDual.toDual ∘ x), fun _ => mem_tile.mp hx _⟩

lemma measurable (e : P n) : MeasurableSet (chamber e) :=
  (isClosed_ordered n).measurableSet.preimage
    (continuous_pi fun _ => continuous_apply _).measurable

lemma disj : Pairwise (Function.onFun (AEDisjoint volume) (chamber (n := n))) := by
  intro e f hef
  obtain ⟨i, hi⟩ := not_forall.mp (mt Equiv.ext hef)
  let M : Submodule ℝ (BoxSpace n) := LinearMap.eqLocus (LinearMap.proj (e i)) (LinearMap.proj (f i))
  refine measure_mono_null (fun x hx => ?_) (Measure.addHaar_submodule volume M ?_)
  · exact congrFun (Tuple.unique_antitone hx.1.1 hx.2.1) i
  · intro h
    have : (e i).val = (f i).val := by
      let x : BoxSpace n := fun j => j.val
      have hx : x ∈ M := h ▸ Submodule.mem_top
      exact Nat.cast_injective (R := ℝ) hx
    exact hi (Fin.ext this)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma integral_chamber (e : P n) (f : BoxSpace n → E) :
    ∫ x in chamber e, f x = ∫ x in ordered n, f (x ∘ e.symm) := by
  let p := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
  have hp (x) : p x = x ∘ e.symm := by
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    simp [p, MeasurableEquiv.coe_piCongrLeft]
  have hpre : p ⁻¹' chamber e = ordered n := by
    ext x
    change (p x) ∘ e ∈ ordered n ↔ _
    rw [hp, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  rw [← (volume_measurePreserving_piCongrLeft _ e).setIntegral_preimage_emb p.measurableEmbedding,
    hpre]
  simp_rw [← hp]
  rfl

lemma integral_tile {f : BoxSpace n → E} (hf : IntegrableOn f tile) :
    ∫ x in tile, f x = ∑ e : P n, ∫ x in ordered n, f (x ∘ e.symm) := by
  rw [← cover] at hf ⊢
  rw [integral_iUnion_ae (fun e => (measurable e).nullMeasurableSet) disj hf, tsum_fintype]
  simp_rw [integral_chamber]

end Staircase

open PolyImplicit MvPolynomial

/-! ## Polynomial reparametrization of leaves -/

abbrev PolyMap (d n : ℕ) := Fin n → MvPolynomial (Fin d) ℚ
abbrev EqPoly (n m : ℕ) := MvPolynomial (Fin n ⊕ Fin m) ℚ

variable {d m k : ℕ} {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]

namespace PolyMap

def atX (f : PolyMap d n) (x : Fin d → A) (i : Fin n) : A := aeval x (f i)

lemma map_atX (g : A →ₐ[ℚ] B) (f : PolyMap d n) (x : Fin d → A) :
    g ∘ f.atX x = f.atX (g ∘ x) := by
  funext i
  exact DFunLike.congr_fun (comp_aeval x g) (f i)

@[fun_prop] lemma smooth (f : PolyMap d n) {r : WithTop ℕ∞} :
    ContDiff ℝ r (f.atX : BoxSpace d → BoxSpace n) := by
  rw [contDiff_pi]
  exact fun i => contDiff_aeval (f i)

def ext (f : PolyMap d n) : EqPoly n m →ₐ[ℚ] EqPoly d m :=
  aeval (Sum.elim (rename Sum.inl ∘ f) (X ∘ Sum.inr))

lemma aeval_ext (f : PolyMap d n) (q : EqPoly n m) (x : Fin d → A) (y : Fin m → A) :
    aeval (Sum.elim x y) (f.ext q) = aeval (Sum.elim (f.atX x) y) q := by
  rw [ext, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext i
  cases i <;> simp [aeval_rename, Function.comp_def, atX]

lemma pderiv_ext (f : PolyMap d n) (q : EqPoly n m) (i : Fin m) :
    pderiv (Sum.inr i) (f.ext q) = f.ext (pderiv (Sum.inr i) q) := by
  have h (g : MvPolynomial (Fin d) ℚ) :
      pderiv (Sum.inr i) (rename Sum.inl g) = 0 := by
    induction g using MvPolynomial.induction_on <;>
      simp [*, pderiv_X]
  have hX (j : Fin n ⊕ Fin m) :
      pderiv (Sum.inr i) (f.ext (X j)) = f.ext (pderiv (Sum.inr i) (X j)) := by
    cases j <;> simp [ext, pderiv_X, h, Pi.single_apply, apply_ite]
  induction q using MvPolynomial.induction_on with
  | C => simp [ext]
  | add => simp [*]
  | mul_X => rw [map_mul, pderiv_mul, pderiv_mul, hX]; simp [*]

end PolyMap

namespace Eqns

variable (p : Eqns n m)

/-- Vertical Jacobian. -/
def J : EqPoly n m := (Matrix.of fun i j => pderiv (Sum.inr i) (p j)).det

/-- Nonsingular solution, over any ℚ-algebra. -/
def Sol (x : Fin n → A) (y : Fin m → A) : Prop :=
  (∀ i, aeval (Sum.elim x y) (p i) = 0) ∧ IsUnit (aeval (Sum.elim x y) p.J)

lemma sol_real (x : BoxSpace n) (y : BoxSpace m) :
    p.Sol x y ↔ Solution p x y := by
  rw [Sol, Solution, J, PolyImplicit.jac, AlgHom.map_det, isUnit_iff_ne_zero, ← Matrix.det_transpose]
  rfl

lemma Sol.map {p : Eqns n m} {x : Fin n → A} {y : Fin m → A}
    (h : p.Sol x y) (g : A →ₐ[ℚ] B) : p.Sol (g ∘ x) (g ∘ y) := by
  have e : Sum.elim (g ∘ x) (g ∘ y) = fun i => g (Sum.elim x y i) :=
    funext fun i => by cases i <;> rfl
  rw [Sol, e, ← comp_aeval]
  exact ⟨fun i => by rw [AlgHom.comp_apply, h.1, map_zero], h.2.map g⟩

def pull (f : PolyMap d n) : Eqns d m := f.ext ∘ p

lemma J_pull (f : PolyMap d n) : (p.pull f).J = f.ext p.J := by
  rw [J, J, AlgHom.map_det]
  congr 1
  ext i j : 1
  exact f.pderiv_ext (p j) i

lemma sol_pull (f : PolyMap d n) (x : Fin d → A) (y : Fin m → A) :
    (p.pull f).Sol x y ↔ p.Sol (f.atX x) y := by
  rw [Sol, J_pull, Sol]
  simp only [pull, Function.comp_apply, PolyMap.aeval_ext]

end Eqns

namespace Leaf

def pull (l : Leaf n) (f : PolyMap d n) : Leaf d :=
  ⟨l.m, l.p.pull f, l.y ∘ f.atX, l.row⟩

/-- Also work with leaves just over the simplex in time coordinates. -/
def Good (l : Leaf n) : Prop :=
  ContinuousOn l.y (ordered n) ∧ ∀ x ∈ ordered n, l.p.Sol x (l.y x)

lemma valid.good {l : Leaf n} (h : l.valid) : l.Good :=
  ⟨h.1.mono ordered_tile, fun x hx => (l.p.sol_real ..).mpr (h.2 x (ordered_tile hx))⟩

lemma valid.pull {l : Leaf n} (h : l.valid)
    (f : PolyMap d n) (hf : MapsTo f.atX tile tile) : (l.pull f).valid := by
  refine ⟨h.1.comp (f.smooth (r := 0)).continuous.continuousOn hf, fun x hx => ?_⟩
  exact ((l.p.pull f).sol_real ..).mp ((l.p.sol_pull ..).mpr
    ((l.p.sol_real ..).mpr (h.2 _ (hf hx))))

lemma Good.pull {l : Leaf n} (h : l.Good)
    (f : PolyMap d n) (hf : MapsTo f.atX (ordered d) (ordered n)) :
    (l.pull f).Good :=
  ⟨h.1.comp (f.smooth (r := 0)).continuous.continuousOn hf,
    fun _ hx => (l.p.sol_pull ..).mpr (h.2 _ (hf hx))⟩

def permute (l : Leaf n) (e : Equiv.Perm (Fin n)) : Leaf n :=
  l.pull (fun i => X (e.symm i))

lemma valid.permute {l : Leaf n} (h : l.valid) (e : Equiv.Perm (Fin n)) :
    (l.permute e).valid := by
  refine h.pull _ ?_
  intro x hx
  exact mem_tile.mpr fun i => by
    rw [PolyMap.atX, aeval_X]
    exact mem_tile.mp hx _

def simplexIntegral (l : Leaf n) : ℝ := ∫ x in ordered n, l.val x

lemma integral_eq_sum_simplex {l : Leaf n} (h : l.valid) :
    l.integral = ∑ e : Equiv.Perm (Fin n), (l.permute e).simplexIntegral := by
  rw [integral, setIntegral_congr_set box_ae_tile,
    Staircase.integral_tile ((cont h).integrableOn_compact compact_tile)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [simplexIntegral]
  have : (l.permute e).val = fun x => l.val (x ∘ e.symm) := by
    funext x
    change l.val _ = _
    congr 1; funext i; rw [PolyMap.atX, aeval_X]; rfl
  rw [this]

end Leaf

/-! ## Simplex operators in time coordinates, as polynomial maps -/

namespace PolyMap

lemma ext_times {f g : PolyMap d n} (h : ∀ x, f.atX (times x) = g.atX (times x)) : f = g := by
  funext i
  by_contra hne
  have hd : Dense {x : BoxSpace d | aeval x (f i - g i) ≠ 0} :=
    Measure.dense_of_ae (Geo.SA.ae_eval₂_ne_zero ((algebraMap ℚ ℝ).injective) (sub_ne_zero.mpr hne))
  obtain ⟨x, hx, hbad⟩ := hd.inter_open_nonempty _ isOpen_interior (interior_ordered_nonempty d)
  obtain ⟨t, rfl⟩ : x ∈ range times := range_times.symm ▸ interior_subset hx
  exact hbad (by rw [map_sub]; exact sub_eq_zero.mpr (congrFun (h t) i))

def comp (f : PolyMap d n) (g : PolyMap k d) : PolyMap k n :=
  fun i => aeval g (f i)

lemma atX_comp (f : PolyMap d n) (g : PolyMap k d) (x : Fin k → A) :
    (f.comp g).atX x = f.atX (g.atX x) :=
  funext fun i => DFunLike.congr_fun (comp_aeval g (aeval x)) (f i)

/-- Barycentric coordinate. -/
def baryP (i : Fin (d+1)) : MvPolynomial (Fin d) ℚ :=
  (Fin.cons 1 X - Fin.snoc X 0 : Fin (d+1) → MvPolynomial (Fin d) ℚ) i

lemma aeval_baryP (t : BoxSpace d) (i : Fin (d+1)) :
    aeval t (baryP i) = bary t i := by
  rw [baryP, Pi.sub_apply, map_sub, bary, Pi.sub_apply]
  congr 1
  · cases i using Fin.cases <;> simp
  · cases i using Fin.lastCases <;> simp

/-- Polynomial extension of `simplexMap` in time coordinates. -/
def face (α : Fin (d+1) → Fin (n+1)) : PolyMap d n :=
  fun i => ∑ j, if i.castSucc < α j then baryP j else 0

lemma face_times (α : Fin (d+1) → Fin (n+1)) (x : simplex d) :
    (face α).atX (times x) = times (simplexMap α x) := by
  rw [simplexMap_eq_blend, times_blend]
  funext i
  simp [atX, face, blendTM, Finset.sum_apply, apply_ite (aeval _), aeval_baryP]

lemma face_maps (α : Fin (d+1) → Fin (n+1)) : MapsTo (face α).atX (ordered d) (ordered n) := by
  rw [← range_times]
  rintro _ ⟨x, rfl⟩
  rw [face_times]
  exact times_mem _

lemma face_comp (α : Fin (d+1) → Fin (n+1)) (β : Fin (k+1) → Fin (d+1)) :
    face (α ∘ β) = (face α).comp (face β) := by
  apply ext_times
  intro x
  rw [atX_comp, face_times, face_times, face_times, simplexMap_comp]
  rfl

end PolyMap
end OAI.NumberTheory.Transcendence.Rect
