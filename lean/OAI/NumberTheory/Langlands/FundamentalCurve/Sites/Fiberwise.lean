module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Product

/-!
# Checking continuity on a fiber
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open TopologicalSpace

variable {G H K L : Type} [Group G] [Group H] [Group K] [Group L]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace L]
variable {S : Type} {σ : Sheeting G S} {τ : Sheeting K S}
variable {i : H →ₜ* G} {j : L →ₜ* K} {s : S}
variable {ι : Type} [Fintype ι] [DecidableEq ι]



namespace SheetRep

/-- Continuity of sheet coefficients after pulling along a homomorphism
(not assumed continuous) can be checked on one sheet, i.e. the fiber
representation, when sheet action is transitive continuous after this same pull. -/
theorem continuous_mat_iff [IsTopologicalGroup K] (V : SheetRep σ ι)
    (f : K →* G) (act : ∀ k, τ k = σ (f k)) (tr : SheetTransitive τ)
    (p : IsSheetStab σ s i) (q : IsSheetStab τ s j)
    (f' : L →* H) (square : ∀ x, i (f' x) = f (j x)) :
    Continuous (fun k => V.mat (f k)) ↔ Continuous (fun x => V.fiber p (f' x)) := by
  constructor
  · intro h
    change Continuous (fun x => V.mat (i (f' x)) s)
    simp only [square]
    exact (continuous_apply s).comp (h.comp j.continuous)

  intro h
  let c : CrossSection τ s := tr.cross s
  let A t := V.mat (f (c.rep t)) s
  refine continuous_pi fun t => ?_
  have e k : V.mat (f k) t =
      A (τ k t) * V.fiber p (f' (c.back q k t)) * (A t)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    have a := congrArg (fun y => V.mat (f y) s) (c.square q k t)
    simp only [map_mul, mat_mul, ← act, q.fixes, c.send] at a
    change _ = _ * V.mat (i _) s
    rw [square]
    exact a
  simp only [e]
  have ac : Continuous (fun k => A (τ k t)) :=
    (continuous_of_discreteTopology (f := fun u : Shuffle S => A (u t))).comp τ.continuous
  exact (ac.mul (h.comp (c.continuous_back q t))).mul continuous_const

variable [Fintype S] [DecidableEq S]

theorem continuous_flat_iff [IsTopologicalGroup K] [IsTopologicalGroup L]
    (V : SheetRep σ ι)
    (f : K →* G) (act : ∀ k, τ k = σ (f k)) (tr : SheetTransitive τ)
    (p : IsSheetStab σ s i) (q : IsSheetStab τ s j)
    (f' : L →* H) (square : ∀ x, i (f' x) = f (j x)) :
    Continuous (fun k => V.flat (f k)) ↔ Continuous (fun x => V.fiber p (f' x)) := by
  constructor
  · intro h
    have e x : (V.fiber p (f' x)).val =
        (V.flat (f (j x))).val.submatrix (s, ·) (s, ·) := by
      ext a b
      rw [← square, Matrix.submatrix_apply, flat_apply, ite_eq_left (p.fixes _)]
      rfl
    have hv : Continuous (fun x => (V.fiber p (f' x)).val) := by
      simp only [e]
      exact (Units.continuous_val.comp (h.comp j.continuous)).matrix_submatrix ..
    exact Units.continuous_iff.mpr ⟨hv, by simpa [Function.comp_def] using hv.comp continuous_inv⟩

  intro h
  let W : SheetRep τ ι := {
    mat := ⟨_, (V.continuous_mat_iff f act tr p q f' square).mpr h⟩
    mat_one := by simp
    mat_mul := by simp [act] }
  have e k : V.flat (f k) = W.flat k := by
    apply Units.ext
    ext ⟨t,a⟩ ⟨u,b⟩
    rw [flat_apply, flat_apply, act]
    rfl
  simp only [e]
  exact W.flat.continuous

end SheetRep


namespace FrameRep

/-- Continuity along a homomorphism is stable even under retracts, in particular
under representation isomorphism. -/
theorem continuous_retract (f : K →* G)
    {ι' : Type} [Fintype ι'] [DecidableEq ι']
    (ρ : FrameRep G ι) (ρ' : FrameRep G ι')
    {m} (h : ρ.Intertwines ρ' m) {n : Matrix ι ι' ℂ} (e : n * m = 1)
    (c : Continuous (fun k => ρ' (f k))) :
    Continuous (fun k => ρ (f k)) := by
  have r g : (ρ g).val = n * (ρ' g).val * m := by
    rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, e, Matrix.one_mul]
  have ri g : ((ρ g)⁻¹).val = n * ((ρ' g)⁻¹).val * m := by
    simpa using r (g⁻¹)
  rw [Units.continuous_iff]
  constructor
  · simp only [Function.comp_def, r]
    exact (continuous_const.matrix_mul (Units.continuous_val.comp c)).matrix_mul continuous_const
  · simp only [ri]
    exact (continuous_const.matrix_mul
      (Units.continuous_val.comp c.inv)).matrix_mul continuous_const

theorem continuous_prod_iff (ρ : FrameRep (G × H) ι) (f : K →* G) (g : L →* H) :
    Continuous (fun p : K × L => ρ (f p.1, g p.2)) ↔
      Continuous (fun k => ρ (f k, 1)) ∧ Continuous (fun x => ρ (1, g x)) := by
  constructor
  · intro h
    constructor
    · simpa [Function.comp_def] using h.comp (continuous_id.prodMk (continuous_const (y := 1)))
    · simpa [Function.comp_def] using h.comp
        ((continuous_const (y := 1)).prodMk continuous_id)
  · rintro ⟨a,b⟩
    have c : Continuous (fun p : K × L => ρ (f p.1,1) * ρ (1,g p.2)) :=
      (a.comp continuous_fst).mul (b.comp continuous_snd)
    simpa [← map_mul] using c

/-- Descent for linearized representations depends just on descent of the
unlinearized representation. This applies both with discrete and with
continuous time as second factor. -/
theorem descends_prod {f : G →ₜ* H} (s : Function.Surjective f)
    (ρ : FrameRep (G × K) ι) :
    (∃ ρ' : FrameRep (H × K) ι, ρ = ρ'.comp (f.prodMap (.id K))) ↔
      ∃ a : FrameRep H ι, ρ.comp (.inl _ _) = a.comp f := by
  constructor
  · rintro ⟨ρ',rfl⟩; exact ⟨ρ'.comp (.inl _ _), rfl⟩
  rintro ⟨a,e⟩
  let b := ρ.comp (.inr _ _)
  have c : a.Commutes b := by
    have c := ρ.inl_commutes
    rw [e] at c
    intro h x
    obtain ⟨y,rfl⟩ := s h
    exact c y x
  refine ⟨a.extend b c, DFunLike.ext _ _ fun p => ?_⟩
  have e' : ρ (p.1,1) = a (f p.1) := DFunLike.congr_fun e p.1
  change ρ p = a (f p.1) * ρ (1,p.2)
  rw [← e', ← map_mul]; simp

end FrameRep

/-- Strict descent is stable under isomorphism also for sheets. -/
theorem Sheeting.descends_equiv {S T : Type} (φ : G →ₜ* H)
    (σ : Sheeting G S) (τ : Sheeting H T)
    (e : S ≃ T) (a : SheetEquivariance σ (τ.comp φ) e) :
    ∃ υ : Sheeting H S, σ = υ.comp φ := by
  let b (t : Shuffle T) := Shuffle.ofPerm ((e.trans t.toPerm).trans e.symm)
  let υ : Sheeting H S := {
    toFun h := b (τ h)
    continuous_toFun := (continuous_of_discreteTopology (f := b)).comp τ.continuous
    map_one' := by ext; simp [b]
    map_mul' _ _ := by ext; simp [b] }
  refine ⟨υ, ?_⟩
  ext g s
  exact e.eq_symm_apply.mpr (a g s)

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites

