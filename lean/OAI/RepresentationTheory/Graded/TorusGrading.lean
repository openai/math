import OAI.Algebra.BigradedComplex.Grading
import OAI.RepresentationTheory.Algebraic.TorusWeights

/-!
A two-dimensional torus encodes the bigrading and the sign automorphism of a complex.
-/

/-! A bigrading is the same as an algebraic action of the grading torus. -/

namespace OAI

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic

abbrev RepresentationTheory.Graded.GradingTorus := ℂˣ × ℂˣ

abbrev RepresentationTheory.Graded.torusCoords : CoordinateRing GradingTorus :=
  puncturedLine.prod puncturedLine

def RepresentationTheory.Graded.ofDiagonal (d q : ℤ) : Degree := (d-q, q)

@[simp] theorem RepresentationTheory.Graded.dq_snd (d q : ℤ) :
    (RepresentationTheory.Graded.ofDiagonal d q).2 = q := rfl

@[simp] theorem RepresentationTheory.Graded.diagonal_ofDiagonal (d q : ℤ) :
    totalDegree (RepresentationTheory.Graded.ofDiagonal d q) = d :=
  sub_add_cancel ..

@[simp] theorem RepresentationTheory.Graded.ofDiagonal_snd (i : Degree) :
    RepresentationTheory.Graded.ofDiagonal (totalDegree i) i.2 = i := by
  simp [RepresentationTheory.Graded.ofDiagonal, totalDegree]

theorem RepresentationTheory.Graded.ofDiagonal_ext {i j : Degree}
    (h : totalDegree i = totalDegree j) (h' : i.2 = j.2) :
    i = j := by
  simpa using congrArg₂ RepresentationTheory.Graded.ofDiagonal h h'

theorem RepresentationTheory.Graded.ofDiagonal_add (d q d' q' : ℤ) :
    RepresentationTheory.Graded.ofDiagonal d q + RepresentationTheory.Graded.ofDiagonal d' q' =
      RepresentationTheory.Graded.ofDiagonal (d+d') (q+q') :=
  RepresentationTheory.Graded.ofDiagonal_ext (by rw [totalDegree_add]; simp) rfl

/-- Bidegree for loop weight w, in cohomological grade zero. -/
def RepresentationTheory.Graded.loopDegree (w : ℤ) : Degree :=
  RepresentationTheory.Graded.ofDiagonal 0 (2*w)

@[simp] theorem RepresentationTheory.Graded.delta_loop (w : ℤ) :
    totalDegree (RepresentationTheory.Graded.loopDegree w) = 0 :=
  RepresentationTheory.Graded.diagonal_ofDiagonal ..

@[simp] theorem RepresentationTheory.Graded.loop_Q (w : ℤ) :
    (RepresentationTheory.Graded.loopDegree w).2 = 2*w := rfl

@[simp] theorem RepresentationTheory.Graded.loop_zero :
    RepresentationTheory.Graded.loopDegree 0 = 0 := rfl

theorem RepresentationTheory.Graded.loop_add (u v : ℤ) :
    RepresentationTheory.Graded.loopDegree (u+v) = RepresentationTheory.Graded.loopDegree u +
      RepresentationTheory.Graded.loopDegree v := by
  simp [RepresentationTheory.Graded.loopDegree, RepresentationTheory.Graded.ofDiagonal_add, mul_add]

@[simp] theorem RepresentationTheory.Graded.loop_eps (w : ℤ) :
    sign ℂ (RepresentationTheory.Graded.loopDegree w) = 1 := by
  norm_num [RepresentationTheory.Graded.loopDegree, RepresentationTheory.Graded.ofDiagonal, sign, zpow_mul]

/-- Weight character of bidegree i. -/
def RepresentationTheory.Graded.character (z : RepresentationTheory.Graded.GradingTorus)
    (i : Degree) :
    ℂ :=
  z.1.val ^ totalDegree i * z.2.val ^ i.2

@[simp] theorem RepresentationTheory.Graded.character_zero
    (z : RepresentationTheory.Graded.GradingTorus) :
    RepresentationTheory.Graded.character z 0 = 1 := by
  simp [RepresentationTheory.Graded.character, totalDegree]

@[simp] theorem RepresentationTheory.Graded.character_step
    (z : RepresentationTheory.Graded.GradingTorus) :
    RepresentationTheory.Graded.character z step = z.1.val := by
  simp [RepresentationTheory.Graded.character, totalDegree]

theorem RepresentationTheory.Graded.character_add (z : RepresentationTheory.Graded.GradingTorus)
    (i j : Degree) :
    RepresentationTheory.Graded.character z (i+j) = RepresentationTheory.Graded.character z i *
      RepresentationTheory.Graded.character z j := by
  unfold RepresentationTheory.Graded.character
  rw [totalDegree_add, zpow_add₀ z.1.ne_zero, Prod.snd_add, zpow_add₀ z.2.ne_zero]
  ring

@[simp] theorem RepresentationTheory.Graded.character_one (i : Degree) :
    RepresentationTheory.Graded.character 1 i = 1 := by
  simp [RepresentationTheory.Graded.character]

theorem RepresentationTheory.Graded.character_mul (z w : RepresentationTheory.Graded.GradingTorus)
    (i : Degree) :
    RepresentationTheory.Graded.character (z*w) i = RepresentationTheory.Graded.character z i *
      RepresentationTheory.Graded.character w i := by
  simp only [RepresentationTheory.Graded.character, Prod.fst_mul, Prod.snd_mul, Units.val_mul,
      mul_zpow]
  ring

theorem RepresentationTheory.Graded.character_poly (i : Degree) :
    IsPolynomial RepresentationTheory.Graded.torusCoords
      (fun z => RepresentationTheory.Graded.character z i) :=
  ((puncturedLine_zpow _).comp IsRegular.fst).mul ((puncturedLine_zpow _).comp IsRegular.snd)

@[simp] theorem RepresentationTheory.Graded.character_left (t : ℂˣ) (i : Degree) :
    RepresentationTheory.Graded.character (t, 1) i = t.val ^ totalDegree i := by
  simp [RepresentationTheory.Graded.character]

@[simp] theorem RepresentationTheory.Graded.character_right (t : ℂˣ) (i : Degree) :
    RepresentationTheory.Graded.character (1, t) i = t.val ^ i.2 := by
  simp [RepresentationTheory.Graded.character]

theorem RepresentationTheory.Graded.character_ext {i j : Degree}
    (h : ∀ z, RepresentationTheory.Graded.character z i = RepresentationTheory.Graded.character z
      j) :
    i = j :=
  RepresentationTheory.Graded.ofDiagonal_ext (zpow_distinct fun t => by simpa using h (t, 1))
    (zpow_distinct fun t => by simpa using h (1, t))

def RepresentationTheory.Graded.minus : GradingTorus := (-1, -1)

@[simp] theorem RepresentationTheory.Graded.character_minus (i : Degree) :
    RepresentationTheory.Graded.character RepresentationTheory.Graded.minus i = sign ℂ i := by
  simp only [RepresentationTheory.Graded.character, RepresentationTheory.Graded.minus,
      Units.val_neg, Units.val_one, totalDegree, sign]
  rw [zpow_add₀ (by norm_num), mul_assoc, show (-1 : ℂ)^i.2 * (-1)^i.2 = 1 by
    rw [← mul_zpow]; simp]
  rw [mul_one]

variable {U V W : Type}
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {i j : Degree} {L : Grading ℂ U} {M : Grading ℂ V} {N : Grading ℂ W}

private def RepresentationTheory.Graded.scaleMap (L : Grading ℂ U)
    (z : RepresentationTheory.Graded.GradingTorus) :=
  L.sumMaps (fun i => RepresentationTheory.Graded.character z i • (LinearMap.id : U →ₗ[ℂ] U))

private theorem RepresentationTheory.Graded.scaleMap_on {x : U} (hx : x ∈ L.component i)
    (z : RepresentationTheory.Graded.GradingTorus) :
    RepresentationTheory.Graded.scaleMap L z x = RepresentationTheory.Graded.character z i • x :=
      L.sumMaps_apply hx _

/-- Action of the grading torus. -/
def RepresentationTheory.Graded.scale (L : Grading ℂ U) :
    RationalRep RepresentationTheory.Graded.torusCoords U where
  act := RepresentationTheory.Graded.scaleMap L
  one x := by
    induction x using L.induction with
    | A => simp [*]
    | H i x hx => rw [RepresentationTheory.Graded.scaleMap_on hx, RepresentationTheory.Graded.character_one, one_smul]
  mul z w x := by
    induction x using L.induction with
    | A => simp [*]
    | H i x hx =>
      rw [RepresentationTheory.Graded.scaleMap_on hx, RepresentationTheory.Graded.scaleMap_on hx w,
          map_smul, RepresentationTheory.Graded.scaleMap_on hx,
        RepresentationTheory.Graded.character_mul, mul_comm, smul_smul]
  poly x := by
    induction x using L.induction with
    | A _ _ ih ih' =>
      simp only [map_add]
      exact ih.add ih'
    | H i x hx =>
      simp only [RepresentationTheory.Graded.scaleMap_on hx]
      exact (RepresentationTheory.Graded.character_poly i).smul (IsPolynomial.const x)

theorem RepresentationTheory.Graded.scale_on {x : U} (hx : x ∈ L.component i)
    (z : RepresentationTheory.Graded.GradingTorus) :
    RepresentationTheory.Graded.scale L z x = RepresentationTheory.Graded.character z i • x :=
      RepresentationTheory.Graded.scaleMap_on hx z

theorem RepresentationTheory.Graded.proj_scale (L : Grading ℂ U)
    (z : RepresentationTheory.Graded.GradingTorus) (i : Degree) (x : U) :
    L.proj i (RepresentationTheory.Graded.scale L z x) = RepresentationTheory.Graded.character z i •
      L.proj i x := by
  induction x using L.induction with
  | A => simp [*, smul_add]
  | H j x hx =>
    rw [RepresentationTheory.Graded.scale_on hx, map_smul]
    by_cases h : i = j
    · rw [h]
    · rw [L.proj_eq_zero_of_ne h hx]; simp

section Install
variable (ρ : RationalRep RepresentationTheory.Graded.torusCoords U)

private def RepresentationTheory.Graded.horizontalAction : RationalRep puncturedLine U :=
  ρ.along (MonoidHom.inl ..) (IsRegular.id.pair (IsRegular.const _))

private def RepresentationTheory.Graded.verticalAction : RationalRep puncturedLine U :=
  ρ.along (MonoidHom.inr ..) ((IsRegular.const _).pair IsRegular.id)

private def CategoryTheory.DG.Truncation.zeroCohomologyDiagram (i : Degree) : U →ₗ[ℂ] U :=
  (RepresentationTheory.Graded.horizontalAction ρ).weightProj (totalDegree i) ∘ₗ
    (RepresentationTheory.Graded.verticalAction ρ).weightProj i.2

private theorem RepresentationTheory.Graded.weightProjection_hits (i : Degree) (x : U)
    (z : RepresentationTheory.Graded.GradingTorus) :
    ρ z (CategoryTheory.DG.Truncation.zeroCohomologyDiagram ρ i x) =
      RepresentationTheory.Graded.character z i • CategoryTheory.DG.Truncation.zeroCohomologyDiagram
      ρ i x := by
  obtain ⟨s, t⟩ := z
  have hc :
      (RepresentationTheory.Graded.horizontalAction ρ).Intertwines
        (RepresentationTheory.Graded.horizontalAction ρ) (ρ (1, t)) := by
    intro g x
    change ρ _ (ρ (g, 1) x) = ρ (g, 1) _
    rw [← ρ.mul, mul_comm, ρ.mul]
  have h' :
      ρ (1, t) (CategoryTheory.DG.Truncation.zeroCohomologyDiagram ρ i x) =
        t.val ^ i.2 • CategoryTheory.DG.Truncation.zeroCohomologyDiagram ρ i x :=
    (hc.project (laurent (totalDegree i)) _).trans (by
      have e : ρ (1, t) ((RepresentationTheory.Graded.verticalAction ρ).weightProj i.2 x) = _ :=
        (RepresentationTheory.Graded.verticalAction ρ).weightProj_mem i.2 x t
      rw [e, map_smul]; rfl)
  have h :
      ρ (s, 1) (CategoryTheory.DG.Truncation.zeroCohomologyDiagram ρ i x) =
        s.val ^ totalDegree i • CategoryTheory.DG.Truncation.zeroCohomologyDiagram ρ i x :=
    (RepresentationTheory.Graded.horizontalAction ρ).weightProj_mem (totalDegree i) _ s
  change _ = (s.val ^ totalDegree i * t.val ^ i.2) • _
  rw [show ((s,t) : RepresentationTheory.Graded.GradingTorus) = (1,t) * (s,1) by ext <;> simp,
    ρ.mul, h, map_smul, h', smul_smul]

private theorem RepresentationTheory.Graded.weightProjection_on {x : U}
    (hx : ∀ z, ρ z x = RepresentationTheory.Graded.character z i • x) (j : Degree) :
    CategoryTheory.DG.Truncation.zeroCohomologyDiagram ρ j x = if i = j then x else 0 := by
  have hl : x ∈ (RepresentationTheory.Graded.horizontalAction ρ).weightSpace (totalDegree i) := by
    intro t
    exact (hx (t, 1)).trans (by rw [RepresentationTheory.Graded.character_left])
  have hr : x ∈ (RepresentationTheory.Graded.verticalAction ρ).weightSpace i.2 := by
    intro t
    exact (hx (1, t)).trans (by rw [RepresentationTheory.Graded.character_right])
  rw [CategoryTheory.DG.Truncation.zeroCohomologyDiagram, LinearMap.comp_apply,
      RationalRep.weightProj_wt _ _ hr]
  by_cases h : i = j
  · subst j
    simp only [↓reduceIte]
    rw [RationalRep.weightProj_wt _ _ hl, ite_eq_left rfl]
  rw [ite_eq_right h]
  split
  next e => rw [RationalRep.weightProj_wt _ _ hl, ite_eq_right (fun e' => h (RepresentationTheory.Graded.ofDiagonal_ext e' e))]
  exact map_zero _

def RepresentationTheory.Graded.install : Grading ℂ U where
  proj := CategoryTheory.DG.Truncation.zeroCohomologyDiagram ρ
  proj_idempotent i x := (RepresentationTheory.Graded.weightProjection_on ρ (RepresentationTheory.Graded.weightProjection_hits ρ i x) i).trans (ite_eq_left rfl)
  proj_orthogonal i j x h := (RepresentationTheory.Graded.weightProjection_on ρ (RepresentationTheory.Graded.weightProjection_hits ρ j x) i).trans (ite_eq_right h.symm)
  spans p a s x := by
    have z : p 0 := s 0 0 (map_zero _)
    obtain ⟨t, e⟩ := (RepresentationTheory.Graded.verticalAction ρ).sum_weightProj x
    rw [← e]
    refine Finset.sum_induction _ _ (@a) z (fun q _ => ?_)
    obtain ⟨u, e'⟩ :=
      (RepresentationTheory.Graded.horizontalAction ρ).sum_weightProj
        ((RepresentationTheory.Graded.verticalAction ρ).weightProj q x)
    rw [← e']
    refine Finset.sum_induction _ _ (@a) z (fun d _ => ?_)
    have h :=
      RepresentationTheory.Graded.weightProjection_on ρ
        (RepresentationTheory.Graded.weightProjection_hits ρ
          (RepresentationTheory.Graded.ofDiagonal d q) x)
        (RepresentationTheory.Graded.ofDiagonal d q)
    simp only [↓reduceIte] at h
    apply s (RepresentationTheory.Graded.ofDiagonal d q)
    simpa only [CategoryTheory.DG.Truncation.zeroCohomologyDiagram,
        RepresentationTheory.Graded.diagonal_ofDiagonal, RepresentationTheory.Graded.dq_snd,
        LinearMap.comp_apply] using h

@[simp] theorem RepresentationTheory.Graded.scale_install :
    RepresentationTheory.Graded.scale (RepresentationTheory.Graded.install ρ) = ρ := by
  ext z x
  induction x using (RepresentationTheory.Graded.install ρ).induction with
  | A => simp [*]
  | H i x hx =>
    rw [RepresentationTheory.Graded.scale_on hx,
        ← (RepresentationTheory.Graded.install ρ).mem_component.mp hx]
    exact (RepresentationTheory.Graded.weightProjection_hits ρ i x z).symm

theorem RepresentationTheory.Graded.mem_install {x : U} :
    x ∈ (RepresentationTheory.Graded.install ρ).component i ↔ ∀ z, ρ z x =
      RepresentationTheory.Graded.character z i • x :=
  ⟨fun h z => by simpa using RepresentationTheory.Graded.scale_on h z,
   fun h => (RepresentationTheory.Graded.install ρ).mem_component.mpr ((RepresentationTheory.Graded.weightProjection_on ρ h i).trans (ite_eq_left rfl))⟩

end Install

theorem RepresentationTheory.Graded.levels_ext {L' : Grading ℂ U}
    (h : ∀ i, L.component i ≤ L'.component i) :
    L = L' := by
  have e : L.proj = L'.proj := by
    funext i
    apply L.hom_ext
    intro j x hx
    by_cases he : i = j
    · subst j
      rw [L.mem_component.mp hx, L'.mem_component.mp (h i hx)]
    rw [L.proj_eq_zero_of_ne he hx, L'.proj_eq_zero_of_ne he (h j hx)]
  cases L; cases L'; congr

@[simp] theorem RepresentationTheory.Graded.install_scale (L : Grading ℂ U) :
    RepresentationTheory.Graded.install (RepresentationTheory.Graded.scale L) = L :=
  (RepresentationTheory.Graded.levels_ext fun _ _ hx => (RepresentationTheory.Graded.mem_install
        _).mpr (RepresentationTheory.Graded.scale_on hx)).symm

theorem RepresentationTheory.Graded.mem_degree {x : U} :
    x ∈ L.component i ↔ ∀ z, RepresentationTheory.Graded.scale L z x =
      RepresentationTheory.Graded.character z i • x := by
  simpa using (RepresentationTheory.Graded.mem_install (i := i)
      (RepresentationTheory.Graded.scale L) (x := x))

def RepresentationTheory.Graded.PreservesDegree (L : Grading ℂ U) (M : Grading ℂ V) (f : U →ₗ[ℂ] V) : Prop :=
  ∀ ⦃i x⦄, x ∈ L.component i → f x ∈ M.component i

theorem RepresentationTheory.Graded.graded_iff {f : U →ₗ[ℂ] V} :
    RepresentationTheory.Graded.PreservesDegree L M f ↔ (RepresentationTheory.Graded.scale L).Intertwines
      (RepresentationTheory.Graded.scale M) f := by
  constructor
  · intro h z x
    induction x using L.induction with
    | A => simp [*]
    | H i x hx => rw [RepresentationTheory.Graded.scale_on hx, map_smul, RepresentationTheory.Graded.scale_on (h hx)]
  · intro h i x hx
    exact RepresentationTheory.Graded.mem_degree.mpr fun z => by rw [← h, RepresentationTheory.Graded.scale_on hx, map_smul]

theorem RepresentationTheory.Graded.PreservesDegree.scale {f : U →ₗ[ℂ] V}
    (h : RepresentationTheory.Graded.PreservesDegree L M f) (z : RepresentationTheory.Graded.GradingTorus)
    (x : U) :
    f (RepresentationTheory.Graded.scale L z x) = RepresentationTheory.Graded.scale M z (f x) :=
      RepresentationTheory.Graded.graded_iff.mp h z x

theorem RepresentationTheory.Graded.PreservesDegree.proj {f : U →ₗ[ℂ] V}
    (h : RepresentationTheory.Graded.PreservesDegree L M f) (i : Degree) (x : U) :
    f (L.proj i x) = M.proj i (f x) := by
  induction x using L.induction with
  | A => simp [*]
  | H j x hx =>
    by_cases e : i = j
    · subst j; rw [L.mem_component.mp hx, M.mem_component.mp (h hx)]
    rw [L.proj_eq_zero_of_ne e hx, map_zero, M.proj_eq_zero_of_ne e (h hx)]

theorem RepresentationTheory.Graded.PreservesDegree.comp {f : U →ₗ[ℂ] V} {g : V →ₗ[ℂ] W}
    (hg : RepresentationTheory.Graded.PreservesDegree M N g)
    (hf : RepresentationTheory.Graded.PreservesDegree L M f) :
    RepresentationTheory.Graded.PreservesDegree L N (g ∘ₗ f) := fun _ _ h => hg (hf h)

theorem RepresentationTheory.Graded.PreservesDegree.reflect {f : U →ₗ[ℂ] V}
    (h : RepresentationTheory.Graded.PreservesDegree L M f)
    (inj : Function.Injective f) {x : U} (hx : f x ∈ M.component i) : x ∈ L.component i :=
  L.mem_component.mpr (inj ((h.proj i x).trans (M.mem_component.mp hx)))

theorem RepresentationTheory.Graded.PreservesDegree.lift {f : U →ₗ[ℂ] V}
    (h : RepresentationTheory.Graded.PreservesDegree L M f) {y : V}
    (hr : y ∈ f.range) (hy : y ∈ M.component i) :
    ∃ x ∈ L.component i, f x = y := by
  obtain ⟨x, rfl⟩ := hr
  exact ⟨_, L.mem_component.mpr (L.proj_idempotent i x), (h.proj i x).trans (M.mem_component.mp hy)⟩

def RepresentationTheory.Graded.Graded₂ (L : Grading ℂ U) (M : Grading ℂ V) (N : Grading ℂ W)
    (b : U →ₗ[ℂ] V →ₗ[ℂ] W) : Prop :=
  ∀ ⦃i j x y⦄, x ∈ L.component i → y ∈ M.component j → b x y ∈ N.component (i+j)

theorem RepresentationTheory.Graded.graded₂_iff {b : U →ₗ[ℂ] V →ₗ[ℂ] W} :
    RepresentationTheory.Graded.Graded₂ L M N b ↔ ∀ z x y, RepresentationTheory.Graded.scale N z
      (b x y) = b (RepresentationTheory.Graded.scale L z x)
      (RepresentationTheory.Graded.scale M z y) := by
  constructor
  · intro h z x y
    induction x using L.induction with
    | A => simp [*]
    | H i x hx =>
      induction y using M.induction with
      | A => simp [*]
      | H j y hy =>
        rw [RepresentationTheory.Graded.scale_on (h hx hy), RepresentationTheory.Graded.scale_on hx,
            RepresentationTheory.Graded.scale_on hy, RepresentationTheory.Graded.character_add,
            map_smul b,
          LinearMap.smul_apply, map_smul, smul_smul]
  · intro h i j x y hx hy
    exact RepresentationTheory.Graded.mem_degree.mpr fun z => by
      rw [h, RepresentationTheory.Graded.scale_on hx, RepresentationTheory.Graded.scale_on hy,
          RepresentationTheory.Graded.character_add, map_smul b,
        LinearMap.smul_apply, map_smul, smul_smul]

/-- Linear map of a given degree. -/
def RepresentationTheory.Graded.Shift (L : Grading ℂ U) (M : Grading ℂ V) (k : Degree)
    (f : U →ₗ[ℂ] V) :
    Prop :=
  ∀ ⦃i x⦄, x ∈ L.component i → f x ∈ M.component (i+k)

theorem RepresentationTheory.Graded.shift_iff {k : Degree} {f : U →ₗ[ℂ] V} :
    RepresentationTheory.Graded.Shift L M k f ↔ ∀ z x, RepresentationTheory.Graded.scale M z (f x) =
      RepresentationTheory.Graded.character z k • f (RepresentationTheory.Graded.scale L z x) := by
  constructor
  · intro h z x
    induction x using L.induction with
    | A => simp [*, smul_add]
    | H i x hx => rw [RepresentationTheory.Graded.scale_on (h hx), RepresentationTheory.Graded.scale_on hx, RepresentationTheory.Graded.character_add, mul_comm, map_smul, smul_smul]
  · intro h i x hx
    exact RepresentationTheory.Graded.mem_degree.mpr fun z => by
      rw [h, RepresentationTheory.Graded.scale_on hx, map_smul, smul_smul, mul_comm,
          RepresentationTheory.Graded.character_add]

theorem RepresentationTheory.Graded.scale_d (C : Complex ℂ U)
    (z : RepresentationTheory.Graded.GradingTorus) (x : U) :
    RepresentationTheory.Graded.scale C.toGrading z (C.d x) = z.1.val • C.d
      (RepresentationTheory.Graded.scale C.toGrading z x) := by
  have h : RepresentationTheory.Graded.Shift C.toGrading C.toGrading step C.d := C.d_mem
  rw [RepresentationTheory.Graded.shift_iff.mp h, RepresentationTheory.Graded.character_step]

abbrev RepresentationTheory.Graded.flipSign (L : Grading ℂ U) :=
  RepresentationTheory.Graded.scale L RepresentationTheory.Graded.minus

theorem RepresentationTheory.Graded.flipSign_on {x : U} (hx : x ∈ L.component i) :
    RepresentationTheory.Graded.flipSign L x = sign ℂ i • x := by simpa [RepresentationTheory.Graded.flipSign] using RepresentationTheory.Graded.scale_on hx RepresentationTheory.Graded.minus

theorem RepresentationTheory.Graded.scale_comm (L : Grading ℂ U)
    (z w : RepresentationTheory.Graded.GradingTorus) (x : U) :
    RepresentationTheory.Graded.scale L z (RepresentationTheory.Graded.scale L w x) =
      RepresentationTheory.Graded.scale L w (RepresentationTheory.Graded.scale L z x) := by
  rw [← (RepresentationTheory.Graded.scale L).mul, ← (RepresentationTheory.Graded.scale L).mul,
      mul_comm]

theorem RepresentationTheory.Graded.scale_graded (L : Grading ℂ U)
    (z : RepresentationTheory.Graded.GradingTorus) :
    RepresentationTheory.Graded.PreservesDegree L L (RepresentationTheory.Graded.scale L z) :=
      RepresentationTheory.Graded.graded_iff.mpr (RepresentationTheory.Graded.scale_comm L z)

@[simp] theorem RepresentationTheory.Graded.flipSign_flipSign (L : Grading ℂ U) (x : U) :
    RepresentationTheory.Graded.flipSign L (RepresentationTheory.Graded.flipSign L x) = x := by
  rw [RepresentationTheory.Graded.flipSign, ← RationalRep.mul, show RepresentationTheory.Graded.minus * RepresentationTheory.Graded.minus = 1 by ext <;> simp [RepresentationTheory.Graded.minus], RationalRep.one]

theorem RepresentationTheory.Graded.flipSign_d (C : Complex ℂ U) (x : U) :
    RepresentationTheory.Graded.flipSign C.toGrading (C.d x) = -
      C.d (RepresentationTheory.Graded.flipSign C.toGrading x) := by
  rw [RepresentationTheory.Graded.flipSign, RepresentationTheory.Graded.scale_d]
  simp [RepresentationTheory.Graded.minus]

end

end OAI
