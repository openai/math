module

public import OAI.NumberTheory.Langlands.LMS.RevalueAPI
public import OAI.NumberTheory.Langlands.LMS.DichotomyAPI
import OAI.NumberTheory.Langlands.BTMetric
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Pure evaluation principle

Given a system S of bounded points, consider revaluations given by a
homomorphism into a complete system T. The set of new rank labels
is compact, using revaluation (RevalueAPI) to realize limiting labels.
A cost continuous in ranks and affine for system splits is maximized
at some extreme label by Krein–Milman. Taking T with dense hom image,
it must be pure: else by dichotomy there is a nontrivial system split.

Used for tensor law inequalities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.KM

open Filter Set Topology MeasureTheory

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {b : Bool} {A : Row C}

structure Eval (S : LMS C b) where
  T : LMS C
  f : S.Hom T

variable {S : LMS C b}

def Eval.val (e : Eval S) (x : S A) : ℝ := rk (e.f x)

def Eval.thenHom (e : Eval S) {T : LMS C} (g : e.T.Hom T) : Eval S where
  T := T
  f := {
    toFun x := g (e.f x)
    map_zero _ := by rw [e.f.map_zero, g.map_zero]
    map_shift _ _ := by rw [e.f.map_shift, g.map_shift]
    map_act _ _ := by rw [e.f.map_act, g.map_act]
    map_sum _ _ _ := by rw [e.f.map_sum, g.map_sum]
    map_mul _ _ := by rw [e.f.map_mul, g.map_mul]
    map_sup _ _ := by rw [e.f.map_sup, g.map_sup]
    map_inf _ _ := by rw [e.f.map_inf, g.map_inf]
  }


/-- Continuous in rank labels and affine for system splits. -/
structure IsCost (c : Eval S → ℝ) : Prop where
  tendsto {ι : Type u} (l : Filter ι) (E : ι → Eval S) (e : Eval S)
      (h : ∀ {A} (x : S A), Tendsto (fun i => (E i).val x) l (𝓝 (e.val x))) :
    Tendsto (fun i => c (E i)) l (𝓝 (c e))
  split (e : Eval S) (s : HalfSplit e.T) :
    c e = (c (e.thenHom s.f) + c (e.thenHom s.g)) / 2

def Eval.Total (e : Eval S) : Prop :=
  ∀ A, DenseRange (e.f.toFun : S A → e.T A)

/-! ### Realizing pointwise limits of rank labels -/

private theorem val_shift (e : Eval S) (x : S A) (t : ℝ) :
    e.val (shift x t) = e.val x + t := by
  unfold Eval.val
  rw [e.f.map_shift, rk_shift, e.T.mass, one_mul]

private theorem val_zero (e : Eval S) : e.val (0 : S A) = 0 := by
  rw [Eval.val, e.f.map_zero, e.T.rk_zero]

private theorem val_mono (e : Eval S) {x y : S A} (h : x ≤ y) :
    e.val x ≤ e.val y := rk_mono (e.f.monotone _ h)

private theorem int (v : S A → ℝ) (m : Monotone v) (x y : S A) (b : IsScalarBound x y) :
    IntegrableOn (fun r => v y - v (y ⊓ shift x r)) (Ici 0) := by
  obtain ⟨r, hr⟩ := b.upper
  rw [← Icc_union_Ici_eq_Ici (le_max_left 0 r)]
  apply IntegrableOn.union
  · apply AntitoneOn.integrableOn_isCompact isCompact_Icc
    exact fun _ _ _ _ h => sub_le_sub le_rfl (m (inf_le_inf le_rfl (shift_mono_right _ h)))
  · refine integrableOn_zero.congr_fun (fun t ht => ?_) measurableSet_Ici
    have h := hr.trans (shift_mono_right _ ((le_max_right ..).trans ht))
    change 0 = v y - v (y ⊓ shift x t)
    rw [inf_eq_left.mpr h, sub_self]

variable (hb : ∀ {A} (x y : S A), IsScalarBound x y)
include hb

private theorem exists_eval [RevalueAPI.{u}] {ι : Type*} (l : Filter ι) [l.NeBot]
    (E : ι → Eval S) (v : ∀ {A}, S A → ℝ)
    (h : ∀ {A} (x : S A), Tendsto (fun i => (E i).val x) l (𝓝 (v x))) :
    ∃ e : Eval S, (∀ {A} (x : S A), e.val x = v x) ∧ e.Total := by
  have m {A} {x y : S A} (hx : x ≤ y) : v x ≤ v y :=
    le_of_tendsto_of_tendsto' (h x) (h y) fun i => val_mono (E i) hx
  refine (RevalueAPI.exists_hom S v m ?_ ?_ ?_ ?_ ?_ ?_ ?_).elim fun T hT =>
    hT.elim fun f hf => ⟨⟨T, f⟩, hf⟩
  · intro A x y
    refine tendsto_nhds_unique_of_eventuallyEq ((h _).add (h _)) ((h x).add (h y))
      (Eventually.of_forall fun i => ?_)
    simp only [Eval.val, Hom.map_sup, Hom.map_inf, rk_sup_add_rk_inf]
  · intro A
    exact tendsto_nhds_unique_of_eventuallyEq (h _) tendsto_const_nhds
      (Eventually.of_forall fun i => val_zero (E i))
  · intro A x t
    exact tendsto_nhds_unique_of_eventuallyEq (h _) ((h x).add_const t)
      (Eventually.of_forall fun i => val_shift (E i) x t)
  · intro A B e x
    refine tendsto_nhds_unique_of_eventuallyEq (h _) (h x) (Eventually.of_forall fun i => ?_)
    simp only [Eval.val, Hom.map_act, LMS.rk_act]
  · intro A B hh x y
    refine tendsto_nhds_unique_of_eventuallyEq ((h _).const_mul _)
      (((h x).const_mul _).add ((h y).const_mul _)) (Eventually.of_forall fun i => ?_)
    simp only [Eval.val, Hom.map_sum, LMS.rk_sum]
  · intro A B x y
    refine tendsto_nhds_unique_of_eventuallyEq (h _) ((h x).add (h y))
      (Eventually.of_forall fun i => ?_)
    simp only [Eval.val, Hom.map_mul, LMS.rk_mul]
  · intro A x y
    exact int _ (fun _ _ => m) x y (hb x y)

private theorem exists_eval_ultra [RevalueAPI.{u}] {ι : Type*} (l : Ultrafilter ι)
    (E : ι → Eval S) :
    ∃ e : Eval S,
      (∀ {A} (x : S A), Tendsto (fun i => (E i).val x) (l : Filter _) (𝓝 (e.val x))) ∧
      e.Total := by
  have ex (A) (x : S A) :
      ∃ a, Tendsto (fun i => (E i).val x) (l : Filter _) (𝓝 a) := by
    obtain ⟨t, lo, hi⟩ := hb 0 x
    let l' := l.map (fun i => (E i).val x)
    have hm : (l' : Filter _) ≤ 𝓟 (Icc (-t) t) := by
      apply le_principal_iff.mpr
      refine (mem_map (m := fun i => (E i).val x)).mpr (Eventually.of_forall fun i => ?_)
      have ha := val_mono (E i) lo
      have hb := val_mono (E i) hi
      rw [val_shift, val_zero, zero_add] at ha hb
      exact ⟨ha, hb⟩
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds l' hm
    exact ⟨a, ha⟩
  choose v hv using ex
  obtain ⟨e, he, hd⟩ := exists_eval hb l E (fun {A} => v A) (fun x => hv _ x)
  exact ⟨e, fun x => by rw [he]; exact hv _ x, hd⟩

omit hb

/-! ### Compactness and optimization -/

private theorem optimum {α : Type*} {ι : Type u} (f : α → ℝ × (ι → ℝ))
    (P : α → Prop) (init : α)
    (h : ∀ {β : Type u} (l : Ultrafilter β) (a : β → α), ∃ x, P x ∧
      Tendsto (f ∘ a) (l : Filter _) (𝓝 (f x))) :
    ∃ x, P x ∧ f x ∈ (range f).extremePoints ℝ ∧ ∀ y, (f y).1 ≤ (f x).1 := by
  have k : IsCompact (range f) := by
    rw [isCompact_iff_ultrafilter_le_nhds]
    intro l hl
    have : Nonempty α := ⟨init⟩
    obtain ⟨x, -, hx⟩ := h l (Function.invFun f)
    have hx' : Tendsto id (l : Filter _) (𝓝 (f x)) :=
      hx.congr' ((show ∀ᶠ y in l, y ∈ range f from le_principal_iff.mp hl).mono
        fun _ hy => Function.invFun_eq hy)
    exact ⟨f x, mem_range_self x, tendsto_id'.mp hx'⟩
  let face := {z ∈ range f | ∀ y ∈ range f, y.1 ≤ z.1}
  have he : IsExposed ℝ (range f) face :=
    fun _ => ⟨ContinuousLinearMap.fst ℝ ℝ (ι → ℝ), rfl⟩
  have ne : face.Nonempty := by
    obtain ⟨z, hz, hm⟩ := k.exists_isMaxOn ⟨_, mem_range_self init⟩
      continuous_fst.continuousOn
    exact ⟨z, hz, fun _ hy => hm hy⟩
  obtain ⟨z, hz⟩ := (he.isCompact k).extremePoints_nonempty ne
  obtain ⟨a, ha⟩ := hz.1.1
  obtain ⟨x, hp, hx⟩ := h (pure z) (fun _ => a)
  have ex : f x = z := (tendsto_nhds_unique hx tendsto_const_nhds).trans ha
  rw [← ex] at hz
  exact ⟨x, hp, he.isExtreme.extremePoints_subset_extremePoints hz,
    fun y => hz.1.2 _ (mem_range_self y)⟩

include hb

theorem exists_pure_max [RevalueAPI.{u}] [DichotomyAPI.{u}]
    {c : Eval S → ℝ} (hc : IsCost c) (init : Eval S) :
    ∃ e : Eval S, e.T.Pure ∧ ∀ e', c e' ≤ c e := by
  let f (e : Eval S) := (c e, fun x : (Σ A, S A) => e.val x.2)
  have opt : ∃ e : Eval S, e.Total ∧ f e ∈ (range f).extremePoints ℝ ∧ ∀ d, c d ≤ c e := by
    refine optimum f Eval.Total init ?_
    intro β l E
    obtain ⟨e, he, hd⟩ := exists_eval_ultra hb l E
    have ht : Tendsto (fun i => (f (E i)).2) (l : Filter _) (𝓝 (f e).2) :=
      tendsto_pi_nhds.mpr fun x => he x.2
    exact ⟨e, hd, (hc.tendsto l E e he).prodMk_nhds ht⟩
  obtain ⟨e, hd, he, hm⟩ := opt
  refine ⟨e, ?_, hm⟩
  rcases DichotomyAPI.dichotomy e.T with hp|h
  · exact hp
  obtain ⟨s⟩ := h
  let a := e.thenHom s.f
  let b := e.thenHom s.g
  have mid : f e ∈ openSegment ℝ (f a) (f b) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    refine Prod.ext ?_ (funext fun x => ?_)
    · change 1 / 2 * c (e.thenHom s.f) + 1 / 2 * c (e.thenHom s.g) = c e
      conv => rhs; rw [hc.split e s]
      ring
    · change 1 / 2 * rk (s.f (e.f x.2)) + 1 / 2 * rk (s.g (e.f x.2)) = rk (e.f x.2)
      conv => rhs; rw [s.rk_eq]
      ring
  obtain ⟨ha, hb'⟩ := (mem_extremePoints.mp he).2 _ (mem_range_self a) _ (mem_range_self b) mid
  have eq := congrArg Prod.snd (ha.trans hb'.symm)
  obtain ⟨A, x, hne⟩ := s.nontrivial
  have hh : (fun y : e.T A => rk (s.f y)) = (fun y : e.T A => rk (s.g y)) :=
    (hd A).equalizer
      (BTMetric.continuous_rk.comp (s.continuous_f _))
      (BTMetric.continuous_rk.comp (s.continuous_g _))
      (funext fun z => congrFun eq ⟨A, z⟩)
  exact (hne (congrFun hh x)).elim

end OAI.NumberTheory.Langlands.LMS.KM
