module

public import OAI.NumberTheory.Transcendence.Exponential.Peak.Basic
public import OAI.NumberTheory.Transcendence.Exponential.Peak.Facts

/-! # Constructing the action and letter of a peak -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential
open AlgebraicGeometry Matrix Module Drive
open Filter Topology

namespace Peak

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {ι : Type} [Fintype ι]
  (P : Peak K ι)

/-- Galois action in grid coordinates. -/
def act (σ : GK K) {n : ℕ} (x : ι → ZMod n) : ι → ZMod n :=
  P.coord n (P.G.galPt σ (P.grid x)) (P.tag x)

variable [PeakGeometry] {n : ℕ} [NeZero n]

lemma rep_act_grid (σ : GK K) (x : ι → ZMod n) :
    P.Rep (P.act σ x) (P.G.galPt σ (P.grid x)) (P.tag x) :=
  rep_coord (by rw [← map_nsmul, grid_division, galPt_jBar])

@[simp] lemma grid_act (σ : GK K) (x : ι → ZMod n) :
    P.grid (P.act σ x) = P.G.galPt σ (P.grid x) :=
  (P.rep_act_grid σ x).grid (P.smallTag_tag x)

lemma Rep.act {P : Peak K ι} {x : ι → ZMod n} {a u} (hx : P.Rep x a u) (σ : GK K) :
    P.Rep (P.act σ x) (P.G.galPt σ a) u := by
  obtain ⟨w, rfl, rfl⟩ := ((P.rep_grid x).eq_iff hx).mp rfl
  rw [map_add, galPt_jBar]
  exact (P.rep_act_grid σ x).shift w

lemma act_add (σ : GK K) (x y : ι → ZMod n) :
    P.act σ (x + y) = P.act σ x + P.act σ y :=
  (((P.rep_grid x).add (P.rep_grid y)).act σ).unique
    (by rw [map_add]; exact (P.rep_act_grid σ x).add (P.rep_act_grid σ y))

lemma act_cast (σ : GK K) (x : ι → ZMod n) {m : ℕ} [NeZero m] (d : m ∣ n) :
    P.act σ (ZMod.castHom d (ZMod m) ∘ x) = ZMod.castHom d (ZMod m) ∘ P.act σ x :=
  (((P.rep_grid x).cast d).act σ).unique
    (by rw [map_nsmul]; exact (P.rep_act_grid σ x).cast d)

lemma act_mul (σ τ : GK K) (x : ι → ZMod n) :
    P.act (σ * τ) x = P.act σ (P.act τ x) :=
  P.grid_injective (by rw [grid_act, grid_act, grid_act, AGp.galPt_mul])

@[simp] lemma act_one (x : ι → ZMod n) : P.act 1 x = x :=
  P.grid_injective (by rw [grid_act, AGp.galPt_one])


variable [DecidableEq ι]

lemma act_single_cast (σ : GK K) (i j : ι) {m : ℕ} [NeZero m] (d : m ∣ n) :
    (P.act σ (Pi.single j (1 : ZMod n)) i).cast = P.act σ (Pi.single j (1 : ZMod m)) i := by
  have e : Pi.single (M := fun _ : ι => ZMod m) j 1 =
      ZMod.castHom d (ZMod m) ∘ Pi.single j (1 : ZMod n) := by
    ext i
    by_cases h : i = j
    · subst i; rw [Pi.single_eq_same, Function.comp_apply, Pi.single_eq_same, map_one]
    · simp [h]
  rw [e, act_cast]
  rfl

def mat (σ : GK K) : Matrix ι ι ZHat :=
  .of fun i j => ZHat.lift (fun n => P.act σ (Pi.single j (1 : ZMod n)) i)
    (fun _ _ d => P.act_single_cast σ i j d)

lemma mod_mat (σ : GK K) (i j : ι) :
    ZHat.mod n (P.mat σ i j) = P.act σ (Pi.single j (1 : ZMod n)) i :=
  ZHat.mod_lift _ (fun _ _ d => P.act_single_cast σ i j d) ⟨n, NeZero.pos n⟩

lemma mat_mulVec (σ : GK K) (x : ι → ZMod n) :
    (P.mat σ).map (ZHat.mod n) *ᵥ x = P.act σ x := by
  let f := (AddMonoidHom.mk' _ (P.act_add σ (n := n))).toZModLinearMap n
  have e : (P.mat σ).map (ZHat.mod n) = LinearMap.toMatrix' f := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    exact P.mod_mat σ i j
  rw [e, LinearMap.toMatrix'_mulVec]
  rfl

omit [PeakGeometry] in
lemma extMat {M N : Matrix ι ι ZHat} (h : ∀ (n : ℕ) [NeZero n] (x : ι → ZMod n),
    M.map (ZHat.mod n) *ᵥ x = N.map (ZHat.mod n) *ᵥ x) : M = N := by
  refine Matrix.ext fun i j => ?_
  refine ZHat.eq_of_mod fun n _ => ?_
  exact congrArg (fun A : Matrix ι ι (ZMod n) => A i j) (Matrix.ext_of_mulVec_single fun _ => h n _)

def vector : Vertex K ι where
  P := P.Ω
  gal := MonoidHom.toHomUnits {
    toFun := P.mat
    map_one' := extMat fun n _ x => by
      rw [mat_mulVec, act_one, Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _),
        one_mulVec]
    map_mul' := fun _ _ => extMat fun n _ x => by
      rw [mat_mulVec, Matrix.map_mul, ← mulVec_mulVec, mat_mulVec, mat_mulVec, act_mul]
  }

lemma isLambda_vector : P.IsLambda P.vector where
  period := rfl
  gal {n} _ σ {x _ _} hx := by
    change P.Rep ((P.mat σ).map (ZHat.mod _) *ᵥ x) _ _
    rw [mat_mulVec]
    exact hx.act σ

lemma IsLambda.eq_vector {P : Peak K ι} {V} (h : P.IsLambda V) : V = P.vector := by
  refine Vertex.ext h.period (MonoidHom.ext fun σ => Units.ext ?_)
  refine extMat fun n _ x => ?_
  exact (h.gal σ (P.rep_grid x)).unique (P.isLambda_vector.gal σ (P.rep_grid x))

omit [DecidableEq ι] in
lemma eventually_act (σ : GK K) (x : ι → ZMod n) :
    ∀ᶠ τ in 𝓝 σ, P.act τ x = P.act σ x := by
  have aux (y : ι → ZMod n) (h : ∃ᶠ τ in 𝓝 σ, P.act τ x = y) : y = P.act σ x := by
    apply P.grid_injective
    apply AGp.pt.ext
    apply Scheme.pt.eq_of_eval
    · obtain ⟨τ,hτ⟩ := h.exists
      simp only [← hτ, grid_act, AGp.val_galPt, Scheme.pt.support_map]
    intro f
    obtain ⟨τ,hτ,he⟩ := (h.and_eventually ((continuous_subtype_val.tendsto σ).eventually
      (eventually_krull_apply_eq
        (Algebra.IsAlgebraic.isAlgebraic ((P.grid x).val.eval f)) σ.val))).exists
    simp only [← hτ, grid_act, AGp.val_galPt, Scheme.pt.eval_map]
    exact he
  have aux' : ∀ᶠ τ in 𝓝 σ, ∀ y, P.act τ x = y → y = P.act σ x := by
    refine eventually_all.mpr fun y => ?_
    by_cases hy : ∃ᶠ τ in 𝓝 σ, P.act τ x = y
    · exact Eventually.of_forall fun _ _ => aux y hy
    · exact (not_frequently.mp hy).mono fun _ h h' => (h h').elim
  exact aux'.mono fun τ h => h _ rfl

omit [PeakGeometry] [NumberField K] in
lemma continuous_gal {V : Vertex K ι}
    (hc : Continuous (Units.val ∘ V.gal)) : Continuous V.gal := by
  refine Units.continuous_iff.mpr ⟨hc, ?_⟩
  simp_rw [← map_inv]
  exact hc.comp continuous_inv

lemma IsLambda.continuous {P : Peak K ι} {V} (h : P.IsLambda V) :
    Continuous V.gal := by
  rw [h.eq_vector]
  apply continuous_gal
  change Continuous P.mat
  refine continuous_matrix fun i j => ZHat.continuous_iff.mpr fun n => ?_
  rw [continuous_iff_continuousAt]
  intro σ
  apply continuousAt_const.congr_of_eventuallyEq
  simp only [Function.comp_def, mod_mat]
  filter_upwards [P.eventually_act σ (Pi.single j (1 : ZMod n))] with τ hτ
  rw [hτ]

def letter : Vertex K ι := P.vector.dualTate

lemma isLetter_letter : P.IsLetter P.letter := ⟨_, P.isLambda_vector, rfl⟩

lemma IsLetter.eq_letter {P : Peak K ι} {W} (h : P.IsLetter W) : W = P.letter := by
  obtain ⟨V, hV, rfl⟩ := h
  rw [hV.eq_vector]
  rfl

lemma IsLetter.continuous {P : Peak K ι} {W} (h : P.IsLetter W) :
    Continuous W.gal := by
  obtain ⟨V, hV, rfl⟩ := h
  apply continuous_gal
  change Continuous (fun σ : GK K =>
    (cycHat σ : ZHat) • ((V.gal σ)⁻¹).valᵀ)
  exact (Units.continuous_iff.mp (continuous_cycHat.comp continuous_subtype_val)).1.smul
    (Units.continuous_iff.mp hV.continuous).2.matrix_transpose

end Peak

open Peak

theorem PeakFacts.assemblyStep [PeakGeometry] : PeakFacts := by
  intro K _ ι _ _
  constructor
  · intro G hg r j
    have h := PeakGeometry.of_good hg
    have := h.free
    have := h.finite
    let s := fiber K
    have hfree := AGp.Lambda.free G j s h.exp_surj
    refine ⟨h.isExp, hfree, AGp.Lambda.finite _ _ _ h.exp_surj, fun bij d => ?_⟩
    let b₀ := Module.Free.chooseBasis ℤ (G.Lambda j s)
    let e := (AGp.Lambda.logBasis _ _ _ bij b₀).indexEquiv (AGp.extendBasis s d)
    exact (Peak.mk G hg r j bij (b₀.reindex e) d).exists_adapted
  intro P
  refine ⟨⟨_, P.isLambda_vector, fun _ h => h.eq_vector⟩,
    ⟨_, P.isLetter_letter, fun _ h => h.eq_letter⟩,
    fun _ h => h.continuous, fun _ h => h.continuous, fun n _ => ?_⟩
  refine ⟨fun x => ⟨P.rep_grid x, P.smallTag_tag x⟩, fun a u => ?_,
    fun _ _ _ _ _ _ hx hy => hx.eq_iff hy⟩
  exact ⟨fun h => ⟨_, rep_coord h⟩, by rintro ⟨_, h⟩; exact h.equation⟩

end OAI.NumberTheory.Transcendence.Exponential
