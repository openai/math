module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio.Stack
public import OAI.NumberTheory.Langlands.LFieldLocal
public import OAI.NumberTheory.Langlands.Cyclo
public import OAI.NumberTheory.Langlands.FinPlace.Indices
public import OAI.NumberTheory.Langlands.Place.Prolongation

/-!
# Fix the local square and padding
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio

set_option autoImplicit false

open WeilDegree _root_.NumberField

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {v : FinPlace F}

structure Aerial (A : Station v E) where
  ι : ClosureHom ℚ F
  surj : Wide A.w → Function.Surjective ι.galMap
  α : ClosureHom ℚ ℚ_[v.p.val]
  b : ClosureHom ℚ_[v.p.val] v.Comp
  sq : ι.LocalSquare v.loc α b
  J : GField
  cyclo : GField.cyclo 168 ≤ J
  detect (y) : J.proj (ι.galMap (v.loc.galMap y)) = 1 → y ∈ A.H
  avoid : Finset Nat.Primes
  samples (u : FinPlace F) : u.p ∉ avoid → u.q = u.p.val →
    ∀ g, ∃ t, A.tick (g * u.aFrob * g⁻¹) t ∧ house (t : E) ≤ A.C * (u.q : ℝ)^A.β

theorem aerial (A : Station v E) : Nonempty (Aerial A) := by
  obtain ⟨ι,hi⟩ : ∃ ι : ClosureHom ℚ F, Wide A.w → Function.Surjective ι.galMap := by
    by_cases h : Wide A.w
    · obtain ⟨ι,hi⟩ := h.1; exact ⟨ι,fun _ ↦ hi⟩
    exact ⟨.of (algebraMap ℚ F),fun hw ↦ (h hw).elim⟩
  let b := ClosureHom.of (algebraMap ℚ_[v.p.val] v.Comp)
  obtain ⟨α,sq⟩ := ι.exists_localSquare v.loc b (continuous_algebraMap ..)
  obtain ⟨J,cyc,det⟩ := GField.exists_detect (GField.cyclo 168)
    (ι.galMap ∘ v.loc.galMap)
    (ι.galMap.continuous.comp v.loc.galMap.continuous)
    ((ι.injective_galMap ι.finite).comp (v.loc.galMap_injective_of_denseRange v.toPlace.denseRange_loc))
    (by simp) (A.H.isOpen.mem_nhds (A.H.one_mem))
  obtain ⟨s,hs⟩ := exclude (eventually_degreeOne_iff.mp A.samples)
  exact ⟨⟨ι,hi,α,b,sq,J,cyc,det,s,hs⟩⟩

namespace Station

variable (A : Station v E)

def rate : ℝ := (v.p.val : ℝ) ^ A.β

def jump : ℤ := deg A.w * v.resDeg

theorem rate_one : 1 ≤ A.rate :=
  Real.one_le_rpow (by exact_mod_cast v.p.property.one_lt.le) A.nonneg

theorem jump_pos (h : Wide A.w) : 0 < A.jump :=
  mul_pos h.2 (by exact_mod_cast v.resDeg_pos)

theorem speed_rate : A.script.speed = A.rate ^ A.jump := by
  have hp : 0 ≤ (v.p.val : ℝ) := Nat.cast_nonneg _
  change (v.q : ℝ) ^ ((deg A.w : ℝ)*A.β) = _
  rw [v.q_eq, Nat.cast_pow, ← Real.rpow_natCast_mul hp, rate, ← Real.rpow_mul_intCast hp, jump]
  push_cast
  ring_nf

end Station

namespace Aerial

variable {A : Station v E} (X : Aerial A)

def send (K : GField) : AbsGal F →* K.G := K.proj.comp X.ι.galMap.toMonoidHom

theorem res_send {K L : GField} (le : K ≤ L) (x) : GField.res le (X.send L x) = X.send K x :=
  GField.res_proj le _

theorem shifts (K : GField) (z : ℤ) :
    X.send K (A.script.w^z) * (((K.visible X.α).arFrob ℚ)^(A.jump*z))⁻¹ ∈
      (K.visible X.α).inertia ℚ := by
  have hs : AbsGal.degree v.Comp (LocalWeil.toGalois _ (A.w^z)) =
      .ofAdd (deg (A.w^z)) := Multiplicative.toAdd.injective (LocalWeil.degree_toGalois _)
  have fr := X.sq.isFrobPow K hs
  have step : deg (A.w^z) * (v.resDeg : ℤ) = A.jump*z := by
    rw [Station.jump,deg_zpow]; ring
  have pow : v.loc.galMap (LocalWeil.toGalois _ (A.w^z)) = A.script.w^z := by
    rw [map_zpow,map_zpow]; rfl
  rw [v.resDegree_padic_comp, step, pow, FinPlace.isFrobPow_iff,zpow_neg] at fr
  exact fr

theorem tiny_mem (K : GField) {i} (hi : i ∈ A.script.I) :
    X.send K i ∈ (K.visible X.α).inertia ℚ := by
  obtain ⟨y,hy,rfl⟩ := hi
  exact X.sq.inertia K hy.2

variable {K L : GField}

theorem lift (h : LField.of X.ι ≤ K.toLField) (le : K ≤ L) (σ)
    (hu : GField.res le σ ∈ Set.range (X.send K)) : σ ∈ Set.range (X.send L) := by
  obtain ⟨_,hh⟩ := hu
  exact LField.exists_of_res_eq h le hh.symm

theorem contains (pad : X.J ≤ K) (h : LField.of X.ι ≤ K.toLField) (le : K ≤ L)
    {σ} (hi : σ ∈ (L.visible X.α).inertia ℚ) (triv : GField.res le σ = 1) :
    σ ∈ A.script.I.map (X.send L) := by
  have ran := X.lift h le σ ⟨1,by rw [map_one,triv]⟩
  obtain ⟨y,yi,ey⟩ := X.sq.inertia_lift v.toPlace.denseRange_loc (h.trans le) ran hi
  change X.send L (v.loc.galMap y) = σ at ey
  have yh : y ∈ A.H := X.detect y (by
    change X.send X.J (v.loc.galMap y) = 1
    rw [← X.res_send pad, ← X.res_send le,ey,triv,map_one])
  exact ⟨_,⟨_,⟨yh,yi⟩,rfl⟩,ey⟩

theorem charge (h : LField.of X.ι ≤ K.toLField)
    {s : Finset Nat.Primes} (avoids : X.avoid ⊆ s) (unram : UnramifiedOutside K s)
    {b j : ℕ} (w : FinPlace K) (good : w.p ∉ s) (small : w.p.val ≤ b * v.p.val ^ j)
    (ran : w.arFrob ℚ ∈ Set.range (X.send K)) :
    ∃ x, X.send K x = w.arFrob ℚ ∧ ∃ y, A.script.tick x y ∧
      house (y : E) ≤ A.C * (b : ℝ)^A.β * A.rate^j := by
  have ur := unram (w.restrict (algebraMap ℚ K))
    (by rwa [FinPlace.p_restrict]) w rfl
  let u := w.restrict (LField.map h).base
  have p : u.p = w.p := FinPlace.p_restrict ..
  obtain ⟨q,g,e⟩ := w.frobenius_label h ur ran u rfl
  obtain ⟨t,tick,bnd⟩ := X.samples u
    (fun hu ↦ good (p ▸ avoids hu)) (by rwa [p]) g
  refine ⟨_,e,t,tick,bnd.trans ?_⟩
  rw [q,mul_assoc, Station.rate, ← Real.rpow_mul_natCast (by positivity), mul_comm A.β]
  apply mul_le_mul_of_nonneg_left _ A.nn
  rw [Real.rpow_natCast_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast small) A.nonneg

end Aerial
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio
