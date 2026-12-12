import OAI.RepresentationTheory.Algebraic.Coaction
import OAI.RepresentationTheory.Graded.AlgebraGenerators

/-!
Regular group actions equipped with dilations compatible with a bigrading.
-/

/-! Coordinate groups with a regular grading action of the line. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

structure DilationGroup (N : Type) [Group N] where
  O : CoordinateRing N
  regular : RegularGroup O
  dilate : ℂ → (N →* N)
  dilate_one : ∀ x, dilate 1 x = x
  dilate_mul : ∀ s t x, dilate (s*t) x = dilate s (dilate t x)
  reg_dilate : IsRegular (line.prod O) O (fun p => dilate p.1 p.2)

variable {N M : Type} [Group N] [Group M]

theorem acts_pull {O : CoordinateRing N} {Y : Type} {P : CoordinateRing Y}
    (a : N → Y → Y) (r : IsRegular (O.prod P) P (fun p => a p.1 p.2)) (one mul) :
    MultiplicativeAction (RationalRep.pull a r one mul) where
  one g := map_one (RationalRep.pullMap a r g)
  mul g := map_mul (RationalRep.pullMap a r g)

namespace DilationGroup
variable (R : DilationGroup N)

attribute [simp] dilate_one

def Positive : Prop := ∀ x, R.dilate 0 x = 1

def ν (z : GradingTorus) : N →* N := R.dilate (z.2.val ^ 2)

@[simp] theorem ν_one (x : N) : R.ν 1 x = x := by simp [ν]

theorem ν_mul (z w : GradingTorus) (x : N) : R.ν (z*w) x = R.ν z (R.ν w x) := by
  simp [ν, mul_pow, dilate_mul]

@[simp] theorem ν_inv' (z : GradingTorus) (x : N) : R.ν z (R.ν z⁻¹ x) = x := by
  rw [← ν_mul, mul_inv_cancel, ν_one]

@[simp] theorem ν_minus (x : N) : R.ν minus x = x := by simp [ν, minus]

theorem reg_ν : IsRegular (torusCoords.prod R.O) R.O (fun p => R.ν p.1 p.2) :=
  R.reg_dilate.comp (((reg_line.mpr ((puncturedLine_val.comp IsRegular.snd).pow 2)).comp
    IsRegular.fst).pair IsRegular.snd)

theorem ν_reg (z : GradingTorus) : IsRegular R.O R.O (R.ν z) := by
  have h :=
    R.reg_ν.comp ((IsRegular.const (O := R.O) (P := torusCoords) z).pair (IsRegular.id (O := R.O)))
  exact h

private def act : RationalRep torusCoords R.O :=
  RationalRep.pull (fun z x => R.ν z x) R.reg_ν R.ν_one (fun z w x => by rw [mul_comm, ν_mul])

/-- Coordinate grading. -/
def gra : AlgebraGrading R.O :=
  .ofAct R.act (acts_pull ..)

abbrev levels : Grading ℂ R.O := R.gra.toGrading

@[simp] theorem ev_scale (z : GradingTorus) (f : R.O) (x : N) :
    ev x (scale R.levels z f) = ev (R.ν z x) f := by
  change ev x (scale (install R.act) z f) = _
  rw [scale_install]; rfl

@[simp] theorem flip (f : R.O) : flipSign R.levels f = f :=
  ev_ext fun x => by rw [flipSign,ev_scale,ν_minus]

theorem dilate_reg (t : ℂ) : IsRegular R.O R.O (R.dilate t) := by
  have h :=
    R.reg_dilate.comp ((IsRegular.const (O := R.O) (P := line) t).pair (IsRegular.id (O := R.O)))
  exact h

theorem poly_dilate (f : R.O) : IsPolynomial line (fun t => (R.dilate_reg t).pull f) := by
  apply IsPolynomial.comap R.O.val.toLinearMap Subtype.val_injective
  exact CoordinateRing.curry (R.reg_dilate f.property)

def dilation : RationalRep puncturedLine R.O where
  act t := (R.dilate_reg t.val).pull.toLinearMap
  one f := ev_ext fun x => congrArg (fun y => ev y f) (R.dilate_one x)
  mul s t f := ev_ext fun x => congrArg (fun y => ev y f)
    (show R.dilate (s.val*t.val) x = _ by rw [mul_comm, dilate_mul])
  poly f := (R.poly_dilate f).comp (reg_line.mpr puncturedLine_val)

private theorem of_wt {w : ℤ} {f : R.O} (hf : f ∈ R.dilation.weightSpace w) :
    f ∈ R.levels.component (loopDegree w) := by
  refine mem_degree.mpr fun z => ev_ext fun x => ?_
  rw [ev_scale]
  simp [character, zpow_mul]
  have h := congrArg (ev x) (hf (z.2 ^ 2))
  simpa [ν] using! h

theorem proj_loop (w : ℤ) :
    R.levels.proj (loopDegree w) = R.dilation.weightProj w := by
  apply LinearMap.ext
  intro f
  induction f using R.dilation.induction_wt with
  | add => simp [*]
  | wt v f hf =>
    rw [RationalRep.weightProj_wt _ _ hf]
    by_cases h : v = w
    · subst v; rw [ite_eq_left rfl, R.levels.mem_component.mp (R.of_wt hf)]
    · rw [ite_eq_right h]
      apply R.levels.proj_eq_zero_of_ne _ (R.of_wt hf)
      intro e
      apply h
      simpa using congrArg Prod.snd e.symm

theorem mem_loop (w : ℤ) (f : R.O) :
    f ∈ R.levels.component (loopDegree w) ↔
      ∀ t : ℂˣ, ∀ x : N, ev (R.dilate t.val x) f = t.val ^ w * ev x f := by
  constructor
  · intro hf
    have hw : f ∈ R.dilation.weightSpace w := by
      have := R.dilation.weightProj_mem w f
      rwa [← R.proj_loop, R.levels.mem_component.mp hf] at this
    intro t x
    simpa [dilation] using congrArg (ev x) (hw t)
  · intro h
    exact R.of_wt (fun t => ev_ext fun x => by simp [dilation, h t x])

theorem proj_zero (f : R.O) :
    R.levels.proj 0 f = (R.dilate_reg 0).pull f := by
  rw [← loop_zero, R.proj_loop]
  exact line_eval_zero (R.poly_dilate f)

theorem positive_proj (h : R.Positive) (f : R.O) :
    R.levels.proj 0 f = ev 1 f • (1 : R.O) :=
  ev_ext fun x => by simp [proj_zero, h x]

theorem positive_scalar (h : R.Positive) {f : R.O} (hf : f ∈ R.levels.component 0) :
    ev 1 f • (1 : R.O) = f := by rw [← R.positive_proj h, R.levels.mem_component.mp hf]

theorem ev_unit_proj (f : R.O) : ev 1 (R.levels.proj 0 f) = ev 1 f := by
  simp [proj_zero]

theorem ev_unit_eq_zero {i : Degree} {f : R.O} (hf : f ∈ R.levels.component i) (hi : i ≠ 0) :
    ev 1 f = 0 := by rw [← R.ev_unit_proj, R.levels.proj_eq_zero_of_ne hi.symm hf, map_zero]

theorem within : SupportedIn R.levels (fun i => ∃ n : ℕ, i = loopDegree n) := by
  intro i f hf hn
  by_contra bad
  apply hn
  rw [← R.levels.mem_component.mp hf]
  clear hn hf
  induction f using R.dilation.induction_wt with
  | add => simp [*]
  | wt w f hw =>
    by_cases h : i = loopDegree w
    · subst i
      have neg : w < 0 := by
        by_contra hh
        exact bad ⟨w.toNat, by rw [Int.toNat_of_nonneg (by omega)]⟩
      rw [R.proj_loop]
      exact line_no_pole (R.poly_dilate f) w neg
    · exact R.levels.proj_eq_zero_of_ne h (R.of_wt hw)

theorem induction {P : R.O → Prop} (f : R.O)
    (add : ∀ f g, P f → P g → P (f+g))
    (loop : ∀ (n : ℕ) f, f ∈ R.levels.component (loopDegree n) → P f) : P f := by
  induction f using R.levels.induction with
  | A => exact add _ _ ‹_› ‹_›
  | H i f hf =>
    by_cases h : f = 0
    · rw [h]; exact loop 0 _ (Submodule.zero_mem _)
    · obtain ⟨n, rfl⟩ := R.within hf h
      exact loop n f hf

end DilationGroup

@[simp] theorem signElement_loop (w : ℤ) : signElement (loopDegree w) = 1 := by
  simp [loopDegree, ofDiagonal, signElement, zpow_mul, show minus ^ (2 : ℤ) = 1 by ext <;> norm_num [minus]]

theorem DilationGroup.super (R : DilationGroup N) : R.gra.Supercommutative := by
  intro i j f g hf hg
  by_cases h : f = 0
  · simp [h]
  obtain ⟨n, rfl⟩ := R.within hf h
  have e := scale_signElement hg (loopDegree n)
  rw [signElement_loop, RationalRep.one] at e
  rw [← smul_mul_assoc, ← e, mul_comm]

namespace DilationGroup
variable (R : DilationGroup N)

/-- Compatibility of grading and action. -/
def Compat {V : Type} [AddCommGroup V] [Module ℂ V]
    (L : Grading ℂ V) (ρ : RationalRep R.O V) : Prop :=
  ∀ z x v, scale L z (ρ (R.ν z x) v) = ρ x (scale L z v)

theorem compat_right : R.Compat R.levels R.regular.right :=
  fun z x v => ev_ext fun y => by
    rw [ev_scale]
    change ev (R.ν z y * R.ν z x) v = ev (y * x) (scale R.levels z v)
    rw [ev_scale, map_mul]

variable {U V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {L : Grading ℂ V} {M' : Grading ℂ W} {ρ : RationalRep R.O V} {σ : RationalRep R.O W}

theorem readAt_scale (z : GradingTorus) (t : R.O ⊗[ℂ] V) (x : N) :
    evalTensor x (scale (tensorL R.levels L) z t) =
      scale L z (evalTensor (R.ν z x) t) := by
  induction t with
  | tmul => simp [scale_tmul]
  | add => simp [*]

theorem compat_iff :
    R.Compat L ρ ↔ Graded.PreservesDegree L (tensorL R.levels L) ρ.coact := by
  rw [graded_iff]
  constructor
  · exact fun h z v => evalTensor_ext fun x => by rw [readAt_scale]; simp [h z x v]
  · intro h z x v
    have := congrArg (evalTensor x) (h z v).symm
    rw [R.readAt_scale, ρ.evalTensor_coact, ρ.evalTensor_coact] at this
    exact this

variable {R}

namespace Compat

theorem coact (h : R.Compat L ρ) :
    Graded.PreservesDegree L (tensorL R.levels L) ρ.coact := (R.compat_iff).mp h

theorem tensor (h : R.Compat L ρ) (h' : R.Compat M' σ) :
    R.Compat (tensorL L M') (ρ.tensor σ) := by
  intro z x t
  induction t with
  | tmul => simp [scale_tmul, h z x, h' z x]
  | add => simp only [map_add, *]

theorem flipSign (h : R.Compat L ρ) (x : N) (v : V) :
    Graded.flipSign L (ρ x v) = ρ x (Graded.flipSign L v) := by
  simpa using h minus x v

theorem gr_inv (h : R.Compat L ρ) : GradedSubspace L ρ.invariants :=
  fun z _ hv x => by rw [← h, hv]

theorem descend (h : R.Compat L ρ) {l : V →ₗ[ℂ] W}
    (hg : Graded.PreservesDegree L M' l) (hl : ρ.Intertwines σ l) (hs : Function.Surjective l) :
    R.Compat M' σ := by
  intro z x w
  obtain ⟨v, rfl⟩ := hs w
  rw [← hl, ← hg.scale, ← hg.scale, h, hl]

theorem reflect (h : R.Compat M' σ) {l : V →ₗ[ℂ] W}
    (hg : Graded.PreservesDegree L M' l) (hl : ρ.Intertwines σ l) (hi : Function.Injective l) :
    R.Compat L ρ :=
  fun z x v => hi (by rw [hg.scale, hl, h, hl, hg.scale])

end Compat

/-- Homogeneous Sweedler expansion. -/
theorem Compat.homogeneous_coaction (h : R.Compat L ρ) {k : Degree} {v : V}
    (hv : v ∈ L.component k) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → R.O) (w : ι → V),
      ρ.OrbitExpansion v c w ∧ ∀ i, ∃ n : ℕ, c i ∈ R.levels.component (loopDegree n) ∧
        w i ∈ L.component (k - loopDegree n) ∧ c i ≠ 0 ∧ w i ≠ 0 := by
  simp only [ρ.orbitExpansion_iff]
  have ht := h.coact hv
  generalize ρ.coact v = t at *
  have z : ∃ (ι : Type) (_ : Fintype ι) (c : ι → R.O) (w : ι → V),
      0 = ∑ i, c i ⊗ₜ[ℂ] w i ∧ ∀ i, ∃ n : ℕ, c i ∈ R.levels.component (loopDegree n) ∧
        w i ∈ L.component (k - loopDegree n) ∧ c i ≠ 0 ∧ w i ≠ 0 :=
    ⟨Empty, inferInstance, Empty.elim, Empty.elim, by simp⟩
  refine on_tmul ht z ?_ ?_
  · rintro _ _ ⟨ι, _, c, w, rfl, h⟩ ⟨κ, _, c', w', rfl, h'⟩
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim c c', Sum.elim w w',
      by simp [Fintype.sum_sum_type], ?_⟩
    rintro (i|i); exact h i; exact h' i
  · intro i j e f hf u hu
    by_cases hn : f = 0
    · rw [hn, TensorProduct.zero_tmul]; exact z
    by_cases hm : u = 0
    · rw [hm, TensorProduct.tmul_zero]; exact z
    obtain ⟨n, rfl⟩ := R.within hf hn
    rw [show j = k - loopDegree n by rw [e]; abel] at hu
    exact ⟨Unit, inferInstance, fun _ => f, fun _ => u,
      by simp,fun _ => ⟨n,hf,hu,hn,hm⟩⟩

theorem cop (R : DilationGroup N) {k : ℕ} {f : R.O} (hf : f ∈ R.levels.component (loopDegree k)) :
    ∃ (ι : Type) (_ : Fintype ι) (c d : ι → R.O),
      CoproductExpansion f c d ∧ ∀ i, ∃ a b : ℕ, k = a+b ∧ c i ∈ R.levels.component (loopDegree a) ∧
        d i ∈ R.levels.component (loopDegree b) ∧ c i ≠ 0 ∧ d i ≠ 0 := by
  obtain ⟨ι, _, c, d, h, hd⟩ := R.compat_right.homogeneous_coaction hf
  refine ⟨_, _, _, _, (coproductExpansion_iff R.regular).mpr h, fun i => ?_⟩
  obtain ⟨a, hi, hj, ni, nj⟩ := hd i
  obtain ⟨b, e⟩ := R.within hj nj
  rw [e] at hj
  refine ⟨a, b, ?_, hi, hj, ni, nj⟩
  have := congrArg Prod.snd e
  simp only [Prod.snd_sub, loop_Q] at this
  omega

/-- Grading-preserving map of coordinate groups. -/
structure DilationMap (R : DilationGroup N) (S : DilationGroup M) (p : N →* M) : Prop where
  reg : IsRegular R.O S.O p
  dilate (t : ℂ) (x : N) : p (R.dilate t x) = S.dilate t (p x)

namespace DilationMap
variable {S : DilationGroup M} {p : N →* M}

theorem id (R : DilationGroup N) : R.DilationMap R (.id _) :=
  ⟨IsRegular.id, fun _ _ => rfl⟩

theorem comp {K : Type} [Group K] {T : DilationGroup K} {q : M →* K}
    (h' : S.DilationMap T q) (h : R.DilationMap S p) : R.DilationMap T (q.comp p) :=
  ⟨h'.reg.comp h.reg, fun t x => by simp [h.dilate, h'.dilate]⟩

theorem ν (h : R.DilationMap S p) (z : GradingTorus) (x : N) :
    p (R.ν z x) = S.ν z (p x) := h.dilate ..

theorem pull (h : R.DilationMap S p) :
    S.gra.PreservesGrading R.gra h.reg.pull := by
  apply graded_iff.mpr
  intro z f
  change h.reg.pull (scale S.levels z f) = scale R.levels z (h.reg.pull f)
  exact ev_ext fun x => by simp [h.ν]

theorem compat (h : R.DilationMap S p) {ρ : RationalRep S.O V} (hc : S.Compat L ρ) :
    R.Compat L (ρ.along p h.reg) := by
  intro z x v
  simp [RationalRep.along, h.ν, hc z]

end DilationMap

def constantDilation {O : CoordinateRing N} (r : RegularGroup O) : DilationGroup N where
  O := O
  regular := r
  dilate _ := .id _
  dilate_one _ := rfl
  dilate_mul _ _ _ := rfl
  reg_dilate := IsRegular.snd

theorem compat_constantDilation {O : CoordinateRing N} (r : RegularGroup O) (ρ : RationalRep O V) :
    (constantDilation r).Compat L ρ ↔ ∀ x, Graded.PreservesDegree L L (ρ x) :=
  ⟨fun h x => graded_iff.mpr fun z v => (h z x v).symm,
   fun h z x v => ((h x).scale z v).symm⟩

end DilationGroup

end

end OAI.RepresentationTheory.Graded
