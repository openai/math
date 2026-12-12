module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.LocalPeriodPresentation
import OAI.NumberTheory.Transcendence.Groups.RSys.Block
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Continuity of locally presented period systems

Continuity for the comparison matrices and Hodge actions passes through the
operations of a local period presentation. For subquotients, a section or
retraction expresses the desired matrix as a product of continuous matrices.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Groups Matrix Function Filter Topology

variable {K : IntermediateField ℚ ℂ}
variable {A : Type} [CommRing A] [Algebra K A]
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

variable {T : Type} [TopologicalSpace T]
variable {x : T → A →ₐ[K] ℂ}
variable {X : T → RSys ⊤ HT n} {Y : T → RSys ⊤ HT m}

def TendstoAlongCoordinates (x : T → A →ₐ[K] ℂ) (X : T → RSys ⊤ HT n) : Prop :=
  ∀ (t : T) {ι : Type} {u : ι → T} {l : Filter ι}, Tendsto u l (𝓝 t) →
    (∀ a, Tendsto (fun i => x (u i) a) l (𝓝 (x t a))) →
    Tendsto (fun i => (X (u i)).P) l (𝓝 (X t).P) ∧
    ∀ r, Tendsto (fun i => (X (u i)).T r) l (𝓝 ((X t).T r))

open scoped Matrix.Norms.Operator in
lemma isInducing_glVal : IsInducing (Units.val : GL n ℂ → _) :=
  Units.isOpenEmbedding_val.isInducing

section

variable {ι : Type} {u : ι → T} {l : Filter ι} {t : T} {b : Matrix m n ℂ} {d : Matrix m n A}

omit [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] [TopologicalSpace T] in
lemma tendsto_matrix_eval (hc : ∀ a, Tendsto (fun i => x (u i) a) l (𝓝 (x t a))) (d : Matrix m n A) :
    Tendsto (fun i => d.map (x (u i))) l (𝓝 (d.map (x t))) := by
  exact tendsto_pi_nhds.mpr (fun _ => tendsto_pi_nhds.mpr (fun _ => hc _))

lemma TendstoAlongCoordinates.sub (hy : TendstoAlongCoordinates x Y) (h : RespectsPeriodRealizations x X Y b d)
    (hi : Injective b.mulVec) (hl : ∃ e : Matrix n m A, e * d = 1) :
    TendstoAlongCoordinates x X := by
  obtain ⟨c, hc⟩ := minj_iff_leftInverse.mp hi
  obtain ⟨e, he⟩ := hl
  have p s : (X s).P.val = e.map (x s) * (Y s).P.val * b := by
    rw [Matrix.mul_assoc, ← RSys.dR_comm, (h s).2,
      ← Matrix.mul_assoc, ← Matrix.map_mul, he, Matrix.map_one, one_mul]
    · exact map_zero _
    · exact map_one _
  have q r s : ((X s).T r).val = c * ((Y s).T r).val * b := by
    rw [Matrix.mul_assoc, ← (h s).1.comm, ← Matrix.mul_assoc, hc, one_mul]
  intro t ι u l hu hx
  obtain ⟨hp,hq⟩ := hy t hu hx
  constructor
  · apply isInducing_glVal.tendsto_nhds_iff.mpr
    simp_rw [Function.comp_def, p]
    let φ (z : Matrix n m ℂ × GL m ℂ) := z.1 * z.2.val * b
    have hφ : Continuous φ := by unfold φ; fun_prop
    have h₀ := (hφ.tendsto (e.map (x t), (Y t).P)).comp ((tendsto_matrix_eval hx e).prodMk_nhds hp)
    exact h₀
  · intro r
    apply isInducing_glVal.tendsto_nhds_iff.mpr
    simp_rw [Function.comp_def, q]
    have hh : Continuous (fun z : GL m ℂ => c * z.val * b) := by fun_prop
    have h₀ := (hh.tendsto ((Y t).T r)).comp (hq r)
    exact h₀

lemma TendstoAlongCoordinates.quot (hx : TendstoAlongCoordinates x X) (h : RespectsPeriodRealizations x X Y b d)
    (hs : Surjective b.mulVec) :
    TendstoAlongCoordinates x Y := by
  obtain ⟨c, hc⟩ := mulVec_surjective_iff_exists_right_inverse.mp hs
  have p s : (Y s).P.val = d.map (x s) * (X s).P.val * c := by
    rw [← (h s).2, RSys.dR_comm, Matrix.mul_assoc, hc, mul_one]
  have q r s : ((Y s).T r).val = b * ((X s).T r).val * c := by
    rw [(h s).1.comm, Matrix.mul_assoc, hc, mul_one]
  intro t ι u l hu hxc
  obtain ⟨hp,hq⟩ := hx t hu hxc
  constructor
  · apply isInducing_glVal.tendsto_nhds_iff.mpr
    simp_rw [Function.comp_def, p]
    let φ (z : Matrix m n ℂ × GL n ℂ) := z.1 * z.2.val * c
    have hφ : Continuous φ := by unfold φ; fun_prop
    have h₀ := (hφ.tendsto _).comp ((tendsto_matrix_eval hxc d).prodMk_nhds hp)
    exact h₀
  · intro r
    apply isInducing_glVal.tendsto_nhds_iff.mpr
    simp_rw [Function.comp_def, q]
    have hh : Continuous (fun z : GL n ℂ => b * z.val * c) := by fun_prop
    have h₀ := (hh.tendsto _).comp (hq r)
    exact h₀

end


lemma TendstoAlongCoordinates.branch (hx : TendstoAlongCoordinates x X)
    {S : Type} [TopologicalSpace S] {y : S → A →ₐ[K] ℂ} {Z : S → RSys ⊤ HT n}
    (loc : ∀ s, ∃ (f : S → T) (b : GL n ℂ), ContinuousAt f s ∧ IsRationalPoint ℚ b ∧
      ∀ᶠ r in 𝓝 s, x (f r) = y r ∧ Z r = (X (f r)).changeFrames b 1) :
    TendstoAlongCoordinates y Z := by
  intro s ι u l hu hy
  obtain ⟨f,b,hf,_,hl⟩ := loc s
  have xlim a :
      Tendsto (fun i => x (f (u i)) a) l (𝓝 (x (f s) a)) := by
    rw [hl.self_of_nhds.1]
    exact (hy a).congr' ((hu.eventually hl).mono fun _ h => by rw [← h.1])
  obtain ⟨hp,hq⟩ := hx (f s) (hf.tendsto.comp hu) xlim
  rw [hl.self_of_nhds.2]
  constructor
  · have h₀ := ((tendsto_const_nhds (x := (1 : GL n ℂ))).mul hp).mul
      (tendsto_const_nhds (x := b⁻¹))
    refine h₀.congr' ((hu.eventually hl).mono fun i h => ?_)
    change _ = (Z (u i)).P
    rw [h.2]; rfl
  · intro r
    have h₀ := ((tendsto_const_nhds (x := b)).mul (hq r)).mul
      (tendsto_const_nhds (x := b⁻¹))
    refine h₀.congr' ((hu.eventually hl).mono fun i h => ?_)
    change _ = (Z (u i)).T r
    rw [h.2]; rfl

lemma TendstoAlongCoordinates.glue (s : Set A) (cover : Ideal.span s = ⊤)
    (h : ∀ f ∈ s, TendstoAlongCoordinates (localizePoint x f) (fun t => X t)) :
    TendstoAlongCoordinates x X := by
  intro t ι u l hu hx
  obtain ⟨f, hf, ht⟩ : ∃ f ∈ s, x t f ≠ 0 := by
    by_contra! h'
    have : Ideal.span s ≤ RingHom.ker (x t) := Ideal.span_le.mpr h'
    rw [cover] at this
    have : x t 1 = 0 := this Submodule.mem_top
    simp at this
  let v (i : ι) : {s // x s f ≠ 0} :=
    if hi : x (u i) f ≠ 0 then ⟨_,hi⟩ else ⟨_,ht⟩
  have ve : (fun i => (v i).1) =ᶠ[l] u :=
    ((hx f).eventually_ne ht).mono fun _ hi => by simp [v,hi]
  have vc : Tendsto v l (𝓝 ⟨_,ht⟩) := tendsto_subtype_rng.mpr (hu.congr' ve.symm)
  have xvc a : Tendsto (fun i => x (v i) a) l (𝓝 (x t a)) :=
    (hx a).congr' (ve.mono fun i hi => by rw [← hi])
  have xL (b : Localization.Away f) :
      Tendsto (fun i => localizePoint x f (v i) b) l (𝓝 (localizePoint x f ⟨_,ht⟩ b)) := by
    obtain ⟨k,a,ha⟩ := IsLocalization.Away.surj f b
    have eqn r : localizePoint x f r b = x r a / x r f ^ k := by
      rw [eq_div_iff (pow_ne_zero _ r.property), ← localizePoint_algebraMap, ← localizePoint_algebraMap,
        ← map_pow, ← map_mul, ha]
    simp_rw [eqn]
    exact (xvc a).div ((xvc f).pow k) (pow_ne_zero _ ht)
  obtain ⟨hp,hq⟩ := h f hf _ vc xL
  exact ⟨hp.congr' (ve.fun_comp (fun r => (X r).P)),
    fun a => (hq a).congr' (ve.fun_comp (fun r => (X r).T a))⟩

@[expose] public def PrimitivePeriodFamilies.AcceptsOnlyContinuous (P : PrimitivePeriodFamilies K) : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra K A] {T : Type} [TopologicalSpace T]
      {n : Type} [DecidableEq n] [Fintype n]
      {x : T → A →ₐ[K] ℂ} {X : T → RSys ⊤ HT n},
    P.accepts x X →
    Continuous (fun t => (X t).P.val) ∧ ∀ a, Continuous (fun t => ((X t).T a).val)

private lemma LocalPeriodPresentation.tendstoAlongCoordinates {P : PrimitivePeriodFamilies K} (h : LocalPeriodPresentation P x X) (k : P.AcceptsOnlyContinuous) :
    TendstoAlongCoordinates x X := by
  induction h with
  | basic hv =>
    intro t ι u l hu _
    exact ⟨isInducing_glVal.tendsto_nhds_iff.mpr (((k hv).1.tendsto t).comp hu),
      fun a => isInducing_glVal.tendsto_nhds_iff.mpr ((((k hv).2 a).tendsto t).comp hu)⟩
  | tate | unit =>
    intro _ _ _ _ _ _
    exact ⟨tendsto_const_nhds, fun _ => tendsto_const_nhds⟩
  | sum _ _ i j =>
    intro t ι u l hu hx
    obtain ⟨ip,it⟩ := i t hu hx
    obtain ⟨jp,jt⟩ := j t hu hx
    exact ⟨(continuous_glSum.tendsto _).comp (ip.prodMk_nhds jp),
      fun a => (continuous_glSum.tendsto _).comp ((it a).prodMk_nhds (jt a))⟩
  | tens _ _ i j =>
    intro t ι u l hu hx
    obtain ⟨ip,it⟩ := i t hu hx
    obtain ⟨jp,jt⟩ := j t hu hx
    exact ⟨(continuous_glTens.tendsto _).comp (ip.prodMk_nhds jp),
      fun a => (continuous_glTens.tendsto _).comp ((it a).prodMk_nhds (jt a))⟩
  | dual _ i =>
    intro t ι u l hu hx
    obtain ⟨ip,it⟩ := i t hu hx
    exact ⟨(continuous_glDual.tendsto _).comp ip,
      fun a => (continuous_glDual.tendsto _).comp (it a)⟩
  | sub _ hh hi hl i => exact i.sub hh hi hl
  | quot _ hh hs _ i => exact i.quot hh hs
  | pull _ g hc he i =>
    intro s ι u l hu hy
    refine i _ ((hc.tendsto s).comp hu) ?_
    intro a
    simp_rw [he]
    exact hy _
  | branch _ hl i => exact i.branch hl
  | glue _ hc _ i => exact .glue _ hc i

public lemma LocalPeriodPresentation.continuous_gl {P : PrimitivePeriodFamilies K} (h : LocalPeriodPresentation P x X)
    (k : P.AcceptsOnlyContinuous) (hc : ∀ a, Continuous (fun t => x t a)) :
    Continuous (fun t => (X t).P) ∧ ∀ a, Continuous (fun t => (X t).T a) := by
  have both t := h.tendstoAlongCoordinates k t tendsto_id (fun a => (hc a).tendsto t)
  exact ⟨continuous_iff_continuousAt.mpr (fun t => (both t).1),
    fun a => continuous_iff_continuousAt.mpr (fun t => (both t).2 a)⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods
