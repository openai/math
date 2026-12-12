module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Realizes
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lattice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Heights

open CategoryTheory AlgebraicGeometry AGp Matrix

inductive Recipe
  | base (φ : Module.Dual ℚ ℝ) (h : φ 1 = 0)
  | step (s : Recipe) (φ : Module.Dual ℚ ℝ)

namespace Recipe

variable {n : Type*} [Fintype n]

def eval : Recipe → (n → ℝ) → Matrix n n ℝ → (n → ℚ)
  | .base φ _, v, _ => fun i => φ (v i)
  | .step s φ, v, J => fun i => φ ((J *ᵥ (fun j => (s.eval v J j : ℝ))) i)

variable [ExpTheory] {A B : AGp (Sp qbar)}
variable (hA : A.AbVar) (hB : B.AbVar) (φ : Module.Dual ℚ ℝ)

/-- Apply a rational-linear functional in period coordinates. -/
def lower : A.Lie qbarPt →ₗ[ℚ] A.latticeQ qbarPt :=
  let m := (hA.exists_mark qbarPt).choose
  m.rat.toLinearMap ∘ₗ (LinearMap.piMap (fun _ => φ)) ∘ₗ
    (m.real.symm.toLinearMap.restrictScalars ℚ)

lemma lower_smul (r : ℝ) (x : A.latticeQ qbarPt) :
    lower hA φ (r • x.val) = φ r • x := by
  let m := (hA.exists_mark qbarPt).choose
  apply m.rat.symm.injective
  change m.rat.symm (m.rat (fun i => φ (m.real.symm _ i))) = _
  rw [LinearEquiv.symm_apply_apply, map_smul]
  ext i
  rw [map_smul, Pi.smul_apply, smul_eq_mul, ← Mark.rat_symm_apply,
    mul_comm, ← Rat.smul_def, map_smul]
  exact mul_comm ..

lemma lower_apply (m : A.Mark qbarPt n) (v : A.Lie qbarPt) :
    lower hA φ v = m.rat (fun i => φ (m.real.symm v i)) := by
  obtain ⟨x,rfl⟩ := m.real.surjective v
  rw [LinearEquiv.symm_apply_apply, m.rat_sum, m.real_sum, map_sum]
  simp only [← m.coe_basisRat, lower_smul]

lemma lower_coe (x : A.latticeQ qbarPt) :
    lower hA φ x = φ 1 • x := by
  simpa using lower_smul hA φ 1 x

lemma lower_d (f : A ⟶ B) (v : A.Lie qbarPt) :
    lower hB φ (f.d _ v) = f.dQ _ (lower hA φ v) := by
  have aux (r : ℝ) (x : A.latticeQ qbarPt) :
      lower hB φ (f.d _ (r • x.val)) = φ r • f.dQ _ x := by
    rw [LinearMap.map_smul_of_tower]
    exact lower_smul hB φ r (f.dQ _ x)
  obtain ⟨m,_⟩ := hA.exists_mark qbarPt
  obtain ⟨x,rfl⟩ := m.real.surjective v
  rw [m.real_sum]
  simp only [map_sum, ← m.coe_basisRat, aux, lower_smul, map_smul]

lemma mem_of_lower_mem {W : Submodule ℝ (A.Lie qbarPt)} {v}
    (hv : ∀ φ, (lower hA φ v).val ∈ W) : v ∈ W := by
  classical
  obtain ⟨m,_⟩ := hA.exists_mark qbarPt
  let b := Module.Free.chooseBasis ℚ ℝ
  let s := Finset.univ.biUnion fun i => (b.repr (m.real.symm v i)).support
  have e : v = ∑ j ∈ s, b j • (lower hA (b.coord j) v).val := by
    apply m.real.symm.injective
    simp only [map_sum, map_smul, lower_apply _ _ m, Mark.rat_apply, LinearEquiv.symm_apply_apply]
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, Module.Basis.coord_apply, smul_eq_mul,
      mul_comm _ (Rat.cast _), ← Rat.smul_def]
    rw [← Finsupp.linearCombination_apply_of_mem_supported, b.linearCombination_repr]
    exact fun _ hj => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hj⟩
  rw [e]
  exact W.sum_mem fun j _ => W.smul_mem _ (hv _)

lemma rational_of_lower {v} (hv : ∀ φ, φ 1 = 0 → lower hA φ v = 0) :
    v ∈ A.latticeQ qbarPt := by
  obtain ⟨m,_⟩ := hA.exists_mark qbarPt
  obtain ⟨x,rfl⟩ := m.real.surjective v
  rw [m.mem]
  have hi (i) : x i ∈ Submodule.span ℚ {(1 : ℝ)} := by
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq
      (W := Submodule.span ℚ {(1 : ℝ)}), Submodule.mem_dualCoannihilator]
    intro φ hφ
    have h := hv φ ((Submodule.mem_dualAnnihilator _).mp hφ 1
      (Submodule.mem_span_singleton_self _))
    rw [lower_apply _ _ m, map_eq_zero_iff _ m.rat.injective,
      LinearEquiv.symm_apply_apply] at h
    exact congrFun h i
  choose q hq using fun i => Submodule.mem_span_singleton.mp (hi i)
  exact ⟨q, funext fun i => by simpa [Rat.smul_def] using hq i⟩

variable (s : Recipe)

/-- Rational period attached to a recipe, abelian variety and point. -/
def period : Recipe → A.AbVar → A.ratPt → A.latticeQ qbarPt
  | .base φ _, h, a => lower h φ ((h.exp_surjective _ (A.ratMap qbarPt a)).choose)
  | .step s φ, h, a => lower h φ (Complex.I • (period s h a).val)

variable (a : A.ratPt)

lemma period_base (h : φ 1 = 0) (u : A.Lie qbarPt) (e : A.exp _ u = A.ratMap _ a) :
    (base φ h).period hA a = lower hA φ u := by
  let v := (hA.exp_surjective _ (A.ratMap qbarPt a)).choose
  have ev : A.exp _ v = A.ratMap _ a := (hA.exp_surjective _ _).choose_spec
  have hq : v - u ∈ A.latticeQ qbarPt :=
    lattice_le_latticeQ (mem_lattice.mpr (by rw [map_sub, ev, e, sub_self]))
  rw [period, ← sub_eq_zero, ← map_sub]
  exact (lower_coe _ _ ⟨_,hq⟩).trans (by rw [h, zero_smul])

lemma period_step :
    (step s φ).period hA a = lower hA φ (Complex.I • (s.period hA a).val) := by
  rw [period]

lemma period_eq (u : A.Lie qbarPt) (e : A.exp _ u = A.ratMap _ a) (m : A.Mark qbarPt n) :
    s.period hA a = m.rat (s.eval (m.real.symm u) m.J) := by
  induction s with
  | base => rw [period_base _ _ _ _ u e, lower_apply _ _ m, eval]
  | step _ _ ih =>
    rw [period_step, ih, lower_apply _ _ m, m.i_symm, Mark.rat_apply,
      LinearEquiv.symm_apply_apply, eval]

lemma period_map (f : A ⟶ B) :
    s.period hB (f.pt _ a) = f.dQ _ (s.period hA a) := by
  induction s with
  | base =>
    obtain ⟨u,e⟩ := hA.exp_surjective qbarPt (A.ratMap _ a)
    rw [period_base _ _ _ _ u e, period_base _ _ _ _ (f.d _ u) (by
      rw [← pt_exp, e, pt_ratMap]), lower_d hA]
  | step _ _ ih =>
    rw [period_step, period_step, ih, dQ_val, ← map_smul, lower_d hA]

end Recipe

/-- End-independent across varieties. -/
def Independent {ι : Type*} (A : ι → AGp (Sp qbar)) (a : ∀ i, (A i).ratPt) : Prop :=
  ∀ t (s : Finset ι) (f : ∀ i, A i ⟶ A t),
    ∑ i ∈ s, (f i).pt _ (a i) = 0 → ∀ i ∈ s, f i = 0

variable {ι κ : Type*} {A : ι → AGp (Sp qbar)} {a : ∀ i, (A i).ratPt}

private lemma extend_dep (g : κ → ι) (hg : Function.Injective g)
    (Y : ι → Type*) (d : ∀ j, Y j) (f : ∀ i, Y (g i)) :
    ∃ F : ∀ j, Y j, ∀ i, F (g i) = f i := by
  have this (j) : ∃ y : Y j, ∀ i (e : g i = j), y = e ▸ f i := by
    by_cases h : ∃ i, g i = j
    · obtain ⟨i,rfl⟩ := h
      refine ⟨f i, fun k e => ?_⟩
      obtain rfl := hg e
      rfl
    · exact ⟨d j, fun i e => (h ⟨i,e⟩).elim⟩
  choose F hF using this
  exact ⟨F, fun i => hF _ i rfl⟩

lemma Independent.comp (ha : Independent A a) (g : κ → ι) (hg : Function.Injective g) :
    Independent (fun i => A (g i)) (fun i => a (g i)) := by
  classical
  intro t s f h i hi
  obtain ⟨F,hF⟩ := extend_dep g hg (fun j => A j ⟶ A (g t)) (fun _ => 0) f
  rw [← hF]
  apply ha _ (s.image g) F _ _ (Finset.mem_image_of_mem _ hi)
  rw [Finset.sum_image hg.injOn]
  simp only [hF]
  exact h

def PointShift : Prop :=
  ∀ [ExpTheory] {ι : Type} [Finite ι] {A : ι → AGp (Sp qbar)} (h : ∀ i, (A i).AbVar)
    {a : ∀ i, (A i).ratPt},
    Independent A a →
      Submodule.span ℚ (Set.range fun s : Recipe => fun i => s.period (h i) (a i)) = ⊤

end OAI.NumberTheory.Transcendence.Exponential.Heights
