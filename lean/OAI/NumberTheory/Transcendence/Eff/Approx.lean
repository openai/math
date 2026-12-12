module

public import OAI.NumberTheory.Transcendence.Eff.RealDefs
public import OAI.NumberTheory.Transcendence.Geo.SA.EffArithmetic
public import OAI.NumberTheory.Transcendence.Eff.MvPolynomial

/-!
# Approximation

For working with computable reals, etc., uniform in input data. We use
semialgebraic geometry extensively, reducing approximation results
to ordinary continuity lemmas—even just continuity at a point, say!
See `Eff.Core`, `Eff.Tactic`, `Geo.SA.EffBasic` for context.

`apx x` is a task on points in a topological space with the
semialgebraic description API (`SACode`). It asks for an algorithm
describing predicates Pₙ, all true at x, which pinpoint x in the sense
that eventually they are supported on any given neighborhood of x.

* For real and complex numbers, equivalent to providing
  rational approximations of arbitrarily small error (`approxR`, `approxC`).
* Effective transport along semialgebraic maps continuous at x;
  even via semialgebraic relations.
* Semidecision for membership in semialgebraic open sets.
* Finite products.
* Various arithmetic operations; rounding.

These lemmas are for working with effective approximations; the
numbers being approximated need not be algebraic. Also note that no
claim is made about an effective rate for the sequence of predicates:
the ability to recognize various containment relations makes it unnecessary.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Effective
open Filter Topology

def Pinpoints {X : Type*} [TopologicalSpace X] (x : X) (p : ℕ → X → Prop) : Prop :=
  (∀ n, p n x) ∧ ∀ s ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y, p n y → y ∈ s

noncomputable def apx {X : Type} [SACode X] [TopologicalSpace X] (x : X) :=
  SOME p, ensureE (Pinpoints x p) (INPUT n, esa (p n))

local macro "SP " xs:ident+ ", " t:term : term => do
  xs.foldrM (init := t) fun x t =>
    `(ECODE $x, ALL [TopologicalSpace $x], $t)

namespace apx

variable [ESABase]

/-- From an exact semialgebraic description. -/
@[effect low] theorem exactPt :
    Can (SP X, saEq X ⟶ₑ ALL x : X, esaC x ⟶ₑ apx x) := by
  eff_intro' X x
  eff_use fun _ y => y = x
  eff_split
  · esa_eff
  · exact ⟨fun _ => rfl, fun _ hs =>
      Eventually.of_forall fun _ => by rintro _ rfl; exact mem_of_mem_nhds hs⟩

/-- Semidecide any semialgebraic predicate that is open at x. -/
theorem semi_pred :
    Can (SP X, saQuant X ⟶ₑ ALL x : X, apx x ⟶ₑ
      SAINPUT P : X → Prop, ALL _ : (P x → ∀ᶠ y in 𝓝 x, P y), semi (P x)) := by
  eff_intro' X x +a P h
  eff_obtain p hp := a
  eff_semi_via ∃ n, ∀ y, p n y → P y
  · eff_apply can_semi_of_test
    eff_intro n
    eff_apply esa.decide
    esa_eff
  · exact ⟨fun ⟨n, hn⟩ => hn x (hp.1 n),
      fun hP => (hp.2 {y | P y} (h hP)).exists⟩

theorem via_rel :
    Can (SP X Y, saQuant X ⟶ₑ ALL (x : X) (y : Y),
      SAINPUT R : X × Y → Prop,
      ALL (_ : R (x,y)) (_ : ∀ s ∈ 𝓝 y, ∀ᶠ u in 𝓝 x, ∀ v, R (u,v) → v ∈ s),
        apx x ⟶ₑ apx y) := by
  eff_intro' X Y x y R h hR +a
  eff_obtain p hp := a
  eff_use fun n v => ∃ u, p n u ∧ R (u,v)
  eff_split
  · esa_eff
  refine ⟨fun n => ⟨x, hp.1 n, h⟩, fun s hs => ?_⟩
  filter_upwards [hp.2 {u | ∀ v, R (u,v) → v ∈ s} (hR s hs)]
    with n hn
  rintro v ⟨u, hu, huv⟩
  exact hn u hu v huv

/-- Transport along a semialgebraic map continuous at the point. -/
theorem map :
    Can (SP X Y, ALL (f : X → Y) (x : X) (_ : ContinuousAt f x),
      saQuant X ⟶ₑ saEq Y ⟶ₑ esa f ⟶ₑ apx x ⟶ₑ apx (f x)) := by
  eff_intro' X Y f x hf
  eff_apply via_rel X Y x (f x) (fun z => f z.1 = z.2) rfl _
  · intro s hs
    filter_upwards [hf hs] with u hu
    rintro _ rfl
    exact hu
  · eff
  · esa_eff
  · eff

end apx

/-- Apply `apx.map`, leaving goals: continuity at x; saQuant, saEq, esa, apx. -/
macro &"apx_map " f:term:max ppSpace x:term:max : tactic =>
  `(tactic| eff_apply apx.map _ _ ($f) ($x) _)

/-- To verify the shrinking condition, it suffices that every
sequence satisfying the predicates converges. -/
theorem pinpoints_of_seq {X : Type*} [TopologicalSpace X] {x : X}
    {p : ℕ → X → Prop} (h : ∀ n, p n x)
    (lim : ∀ f : ℕ → X, (∀ n, p n (f n)) → Tendsto f atTop (𝓝 x)) :
    Pinpoints x p := by
  refine ⟨h, fun s hs => ?_⟩
  have sel (n : ℕ) : ∃ z, p n z ∧ (z ∈ s → ∀ y, p n y → y ∈ s) := by
    by_cases good : ∀ y, p n y → y ∈ s
    · exact ⟨x,h n,fun _ => good⟩
    push Not at good
    obtain ⟨y,hy,hn⟩ := good
    exact ⟨y,hy,fun hy => (hn hy).elim⟩
  choose f hf hfs using sel
  filter_upwards [lim f hf hs] with n hn using hfs n hn

theorem Pinpoints.tendsto {X : Type*} [TopologicalSpace X] {x : X}
    {p : ℕ → X → Prop} (h : Pinpoints x p)
    {f : ℕ → X} (hf : ∀ n, p n (f n)) :
    Tendsto f atTop (𝓝 x) := by
  intro s hs
  change ∀ᶠ n in atTop, f n ∈ s
  filter_upwards [h.2 s hs] with n hn using hn _ (hf n)

namespace apx
variable [ESABase]

@[effect] theorem pair :
    Can (SP X Y, ALL (x : X) (y : Y),
      apx x ⟶ₑ apx y ⟶ₑ apx (x,y)) := by
  eff_intro' X Y x y +a +b
  eff_obtain p hp := a
  eff_obtain q hq := b
  eff_use fun n z => p n z.1 ∧ q n z.2
  eff_split
  · esa_eff
  refine pinpoints_of_seq (fun n => ⟨hp.1 n, hq.1 n⟩) fun f hf => ?_
  have hx : Tendsto (fun n => (f n).1) atTop (𝓝 x) := hp.tendsto (fun n => (hf n).1)
  have hy : Tendsto (fun n => (f n).2) atTop (𝓝 y) := hq.tendsto (fun n => (hf n).2)
  exact hx.prodMk_nhds hy

@[effect] theorem fst :
    Can (SP X Y, saEq X ⟶ₑ saQuant (X × Y) ⟶ₑ
      ALL z : X × Y, apx z ⟶ₑ apx z.1) := by
  eff_intro' X Y z
  apx_map Prod.fst z
  · fun_prop
  all_goals esa_eff

@[effect] theorem snd :
    Can (SP X Y, saEq Y ⟶ₑ saQuant (X × Y) ⟶ₑ
      ALL z : X × Y, apx z ⟶ₑ apx z.2) := by
  eff_intro' X Y z
  apx_map Prod.snd z
  · fun_prop
  all_goals esa_eff

@[effect 700] theorem pi :
    Can (ALL (ι : Type) [ERep ι] (X : ι → Type) [∀ i, SACode (X i)]
      [∀ i, TopologicalSpace (X i)], finData ι ⟶ₑ
      ALL f : ∀ i, X i, (INPUT i, apx (f i)) ⟶ₑ apx f) := by
  eff_intro' ι X f +a
  eff_obtain p hp := can_choose_spec ι (fun i => ℕ → X i → Prop)
    (fun i => Pinpoints (f i)) (fun _ q => INPUT n, esa (q n))
  · eff
  · eff_apply a
  eff_use fun n g => ∀ i, p i n (g i)
  eff_split
  · esa_eff
  refine pinpoints_of_seq (fun n i => (hp i).1 n) fun g hg => ?_
  exact tendsto_pi_nhds.mpr (fun i => (hp i).tendsto (fun n => hg n i))

theorem eval :
    Can (ALL (ι : Type) [ERep ι] (X : ι → Type) [∀ i, SACode (X i)]
      [∀ i, TopologicalSpace (X i)] (f : ∀ i, X i),
      saQuant (∀ i, X i) ⟶ₑ apx f ⟶ₑ INPUT i, saEq (X i) ⟶ₑ apx (f i)) := by
  eff_intro' ι X f i
  apx_map (fun g : ∀ i, X i => g i) f
  · exact (continuous_apply _).continuousAt
  all_goals esa_eff

@[effect] theorem subtype :
    Can (SP X, ALL (P : X → Prop) (x : X) (h : P x),
      apx x ⟶ₑ apx (⟨x,h⟩ : Subtype P)) := by
  eff_intro' X P x hx +a
  eff_obtain p hp := a
  eff_use fun n y => p n y.val
  eff_split
  · esa_eff
  refine pinpoints_of_seq hp.1 fun f hf => ?_
  exact tendsto_subtype_rng.mpr (hp.tendsto hf)

@[effect] theorem val :
    Can (SP X, ALL (P : X → Prop) (x : Subtype P),
      saEq X ⟶ₑ saQuant (Subtype P) ⟶ₑ apx x ⟶ₑ apx x.val) := by
  eff_intro' X P x
  apx_map Subtype.val x
  · fun_prop
  all_goals esa_eff

/-! ## Real/complex bridge -/

theorem of_approxR :
    Can (ALL x, approxR x ⟶ₑ apx x) := by
  eff_intro x a
  eff_obtain f hf := can_choose_find ℕ (fun _ => ℚ)
    (fun n q => |x - (q : ℝ)| < (2 ^ n)⁻¹)
  · eff
  · eff_apply a
  eff_use fun n y => |y - (f n : ℝ)| < (2 ^ n)⁻¹
  eff_split
  · esa_eff
  refine ⟨hf, fun s hs => ?_⟩
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hs
  have lim : Tendsto (fun n : ℕ => ((2 : ℝ)^n)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).inv_tendsto_atTop
  filter_upwards [lim.eventually (gt_mem_nhds (half_pos hr))] with n hn y hy
  apply h
  rw [Metric.mem_ball]
  calc
    dist y x ≤ dist y (f n) + dist x (f n) := dist_triangle_right _ _ _
    _ < r / 2 + r / 2 := by
      rw [Real.dist_eq, Real.dist_eq]
      exact add_lt_add (hy.trans hn) ((hf n).trans hn)
    _ = _ := add_halves r

theorem rat_approx :
    Can (ALL x : ℝ, apx x ⟶ₑ
      ALL (r : ℝ) (_ : 0 < r), esaC r ⟶ₑ FIND q : ℚ, |x - q| < r) := by
  eff_intro' x r hr
  eff_search
  · obtain ⟨q,hq,h⟩ := exists_rat_btwn (show x < x + r by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · eff
  · eff_intro q
    eff_apply semi_pred ℝ x (fun y => |y - q| < r) _
    · intro h
      exact (show Continuous (fun y : ℝ => |y - q|) by fun_prop).continuousAt.eventually
        (gt_mem_nhds h)
    all_goals esa_eff

@[effect] theorem to_approxR :
    Can (ALL x, apx x ⟶ₑ approxR x) := by
  eff_intro' x n
  eff_apply rat_approx x _ _
  · positivity
  all_goals esa_eff

@[effect] theorem mk_complex :
    Can (ALL x y, apx x ⟶ₑ apx y ⟶ₑ apx (⟨x,y⟩ : ℂ)) := by
  eff_intro' x y
  apx_map (fun z : ℝ × ℝ => (⟨z.1,z.2⟩ : ℂ)) (x,y)
  · simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  all_goals esa_eff

@[effect] theorem re :
    Can (ALL z : ℂ, apx z ⟶ₑ apx z.re) := by
  eff_intro' z
  apx_map Complex.re z
  · fun_prop
  all_goals esa_eff

@[effect] theorem im :
    Can (ALL z : ℂ, apx z ⟶ₑ apx z.im) := by
  eff_intro' z
  apx_map Complex.im z
  · fun_prop
  all_goals esa_eff

theorem of_approxC :
    Can (ALL z, approxC z ⟶ₑ apx z) := by
  eff_intro z h
  eff_apply mk_complex z.re z.im
  · eff_apply of_approxR; eff_apply h eff_fst
  · eff_apply of_approxR; eff_apply h eff_snd

@[effect] theorem to_approxC :
    Can (ALL z, apx z ⟶ₑ approxC z) := by
  eff_intro z _
  eff_split <;> eff

/-! ## Semidecision -/

theorem semi_ne :
    Can (SP X, ALL [T2Space X], saQuant X ⟶ₑ saEq X ⟶ₑ
      ALL x y : X, apx x ⟶ₑ apx y ⟶ₑ semi (x ≠ y)) := by
  eff_intro' X x y
  eff_apply semi_pred (X × X) (x,y) (fun z => z.1 ≠ z.2) _
  · exact fun h => isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds h
  all_goals esa_eff

@[effect] theorem semi_ne_real :
    Can (ALL x y : ℝ, apx x ⟶ₑ apx y ⟶ₑ semi (x ≠ y)) := by
  eff_apply semi_ne ℝ eff_arrow eff_arrow eff_stop
  all_goals eff

@[effect] theorem semi_ne_complex :
    Can (ALL x y : ℂ, apx x ⟶ₑ apx y ⟶ₑ semi (x ≠ y)) := by
  eff_apply semi_ne ℂ eff_arrow eff_arrow eff_stop
  all_goals eff

@[effect] theorem semi_lt_real :
    Can (ALL x y : ℝ, apx x ⟶ₑ apx y ⟶ₑ semi (x < y)) := by
  eff_intro' x y
  eff_apply semi_pred (ℝ × ℝ) (x,y) (fun z => z.1 < z.2) _
  · exact fun h => isOpen_lt continuous_fst continuous_snd |>.mem_nhds h
  all_goals esa_eff

/-! ## Arithmetic -/

@[effect] protected theorem add :
    Can (SP X, ALL [Zero X] [Add X] [ContinuousAdd X],
      saQuant X ⟶ₑ saEq X ⟶ₑ saAdd X ⟶ₑ
      ALL (x y : X), apx x ⟶ₑ apx y ⟶ₑ apx (x + y)) := by
  eff_intro' X x y
  apx_map (fun z : X × X => z.1 + z.2) (x,y)
  · fun_prop
  all_goals esa_eff

@[effect] protected theorem neg :
    Can (SP X, ALL [Neg X] [ContinuousNeg X],
      saQuant X ⟶ₑ saEq X ⟶ₑ saNeg X ⟶ₑ
      ALL (x : X), apx x ⟶ₑ apx (-x)) := by
  eff_intro' X x
  apx_map (fun x : X => -x) x
  · fun_prop
  all_goals esa_eff

@[effect] protected theorem sub :
    Can (SP X, ALL [SubNegMonoid X] [ContinuousSub X],
      saQuant X ⟶ₑ saEq X ⟶ₑ saAdd X ⟶ₑ saNeg X ⟶ₑ
      ALL (x y : X), apx x ⟶ₑ apx y ⟶ₑ apx (x - y)) := by
  eff_intro' X x y
  apx_map (fun z : X × X => z.1 - z.2) (x,y)
  · fun_prop
  all_goals esa_eff

@[effect] protected theorem mul :
    Can (SP X, ALL [One X] [Mul X] [ContinuousMul X],
      saQuant X ⟶ₑ saEq X ⟶ₑ saMul X ⟶ₑ
      ALL (x y : X), apx x ⟶ₑ apx y ⟶ₑ apx (x * y)) := by
  eff_intro' X x y
  apx_map (fun z : X × X => z.1 * z.2) (x,y)
  · fun_prop
  all_goals esa_eff

@[effect] protected theorem inv :
    Can (SP X, ALL [GroupWithZero X] [ContinuousInv₀ X],
      saQuant X ⟶ₑ saEq X ⟶ₑ saInv X ⟶ₑ
      ALL (x : X) (_ : x ≠ 0), apx x ⟶ₑ apx (x⁻¹)) := by
  eff_intro' X x h
  apx_map (fun x : X => x⁻¹) x
  · fun_prop
  all_goals esa_eff

@[effect] protected theorem div :
    Can (SP X, ALL [GroupWithZero X] [ContinuousInv₀ X] [ContinuousMul X],
      saQuant X ⟶ₑ saEq X ⟶ₑ saMul X ⟶ₑ saInv X ⟶ₑ
      ALL (x y : X) (_ : y ≠ 0), apx x ⟶ₑ apx y ⟶ₑ apx (x / y)) := by
  eff_intro' X x y h
  apx_map (fun z : X × X => z.1 / z.2) (x,y)
  · fun_prop
  all_goals esa_eff

@[effect] protected theorem pow :
    Can (SP X, ALL [Monoid X] [ContinuousMul X],
      saQuant X ⟶ₑ saEq X ⟶ₑ saMul X ⟶ₑ
      INPUT n : ℕ, ALL (x : X), apx x ⟶ₑ apx (x ^ n)) := by
  eff_intro' X n x
  apx_map (fun x : X => x ^ n) x
  · fun_prop
  all_goals esa_eff

@[effect] protected theorem smul :
    Can (SP X Y, ALL [SMul X Y] [ContinuousSMul X Y],
      saQuant X ⟶ₑ saQuant Y ⟶ₑ saEq Y ⟶ₑ saSMul X Y ⟶ₑ
      ALL (x : X) (y : Y), apx x ⟶ₑ apx y ⟶ₑ apx (x • y)) := by
  eff_intro' X Y x y
  apx_map (fun z : X × Y => z.1 • z.2) (x,y)
  · fun_prop
  all_goals esa_eff

@[effect] protected theorem dist :
    Can (ECODE X, ALL [PseudoMetricSpace X],
      saQuant X ⟶ₑ saDist X ⟶ₑ
      ALL (x y : X), apx x ⟶ₑ apx y ⟶ₑ apx (dist x y)) := by
  eff_intro' X x y
  apx_map (fun z : X × X => dist z.1 z.2) (x,y)
  · fun_prop
  all_goals esa_eff

@[effect] protected theorem norm :
    Can (ECODE X, ALL [SeminormedAddGroup X],
      saQuant X ⟶ₑ saAdd X ⟶ₑ saDist X ⟶ₑ
      ALL (x : X), apx x ⟶ₑ apx (‖x‖)) := by
  eff_intro' X x
  apx_map (fun x : X => ‖x‖) x
  · fun_prop
  all_goals esa_eff

@[effect] protected theorem abs :
    Can (ALL (x : ℝ), apx x ⟶ₑ apx (|x|)) := by
  eff_intro' x
  apx_map (fun x : ℝ => |x|) x
  · fun_prop
  all_goals esa_eff

@[effect] protected theorem sqrt :
    Can (ALL (x : ℝ), apx x ⟶ₑ apx (Real.sqrt x)) := by
  eff_intro' x
  apx_map (fun x : ℝ => Real.sqrt x) x
  · fun_prop
  all_goals esa_eff

@[effect] protected theorem ofReal :
    Can (ALL (x : ℝ), apx x ⟶ₑ apx ((x : ℂ))) := by
  eff_intro' x
  apx_map (fun x : ℝ => (x : ℂ)) x
  · fun_prop
  all_goals esa_eff

@[effect] protected theorem conj :
    Can (ALL (x : ℂ), apx x ⟶ₑ apx (starRingEnd ℂ x)) := by
  eff_intro' x
  apx_map (fun x : ℂ => starRingEnd ℂ x) x
  · fun_prop
  all_goals esa_eff

@[effect] theorem list_sum :
    Can (SP X, ALL [AddMonoid X] [ContinuousAdd X] (ι : Type*) [ERep ι],
      saQuant X ⟶ₑ saEq X ⟶ₑ saAdd X ⟶ₑ
      ALL f : ι → X, INPUT l : List ι,
      (INPUT i, ALL _ : i ∈ l, apx (f i)) ⟶ₑ
      apx ((l.map f).sum)) := by
  eff_intro' X ι f
  eff_list_induction i l ih
  · simp only [List.map_nil, List.sum_nil]
    esa_eff
  eff_intro a
  eff_have := a i (List.mem_cons_self ..)
  · eff
  eff_have := ih
  · eff_intro j hj
    eff_apply a j (List.mem_cons_of_mem _ hj)
    eff
  rw [List.map_cons, List.sum_cons]
  esa_eff

@[effect] theorem finset_sum :
    Can (SP X, ALL [AddCommMonoid X] [ContinuousAdd X] (ι : Type*) [ERep ι],
      saQuant X ⟶ₑ saEq X ⟶ₑ saAdd X ⟶ₑ
      ALL f : ι → X, INPUT s : Finset ι,
      (INPUT i, ALL _ : i ∈ s, apx (f i)) ⟶ₑ
      apx (∑ i ∈ s, f i)) := by
  eff_intro' X ι f (s,h) +a
  obtain ⟨m,nd⟩ := s
  eff_obtain l hl := h
  change (l : Multiset ι) = m at hl
  subst m
  eff_apply list_sum X ι f l
  all_goals first | eff_apply a eff_stop | eff

@[effect] theorem list_prod :
    Can (SP X, ALL [Monoid X] [ContinuousMul X] (ι : Type*) [ERep ι],
      saQuant X ⟶ₑ saEq X ⟶ₑ saMul X ⟶ₑ
      ALL f : ι → X, INPUT l : List ι,
      (INPUT i, ALL _ : i ∈ l, apx (f i)) ⟶ₑ
      apx ((l.map f).prod)) := by
  eff_intro' X ι f
  eff_list_induction i l ih
  · simp only [List.map_nil, List.prod_nil]
    esa_eff
  eff_intro a
  eff_have := a i (List.mem_cons_self ..)
  · eff
  eff_have := ih
  · eff_intro j hj
    eff_apply a j (List.mem_cons_of_mem _ hj)
    eff
  rw [List.map_cons, List.prod_cons]
  esa_eff

@[effect] theorem finset_prod :
    Can (SP X, ALL [CommMonoid X] [ContinuousMul X] (ι : Type*) [ERep ι],
      saQuant X ⟶ₑ saEq X ⟶ₑ saMul X ⟶ₑ
      ALL f : ι → X, INPUT s : Finset ι,
      (INPUT i, ALL _ : i ∈ s, apx (f i)) ⟶ₑ
      apx (∏ i ∈ s, f i)) := by
  eff_intro' X ι f (s,h) +a
  obtain ⟨m,nd⟩ := s
  eff_obtain l hl := h
  change (l : Multiset ι) = m at hl
  subst m
  eff_apply list_prod X ι f l
  all_goals first | eff_apply a eff_stop | eff

/-! ## Rounding -/

theorem recover_int :
    Can (ALL z : ℤ, apx (z : ℝ) ⟶ₑ getE z) := by
  eff_intro' z
  eff_obtain w hw : FIND w : ℤ, |(z : ℝ) - w| < 1
  · eff_search
    · exact ⟨z, by simp⟩
    · eff
    · esa_eff
  have : |z - w| < 1 := by exact_mod_cast hw
  have : z = w := by rw [abs_lt] at this; omega
  rw [this]
  eff

theorem recover_integer_complex :
    Can (ALL z : ℤ, apx (z : ℂ) ⟶ₑ getE z) := by
  eff_intro' z
  eff_apply recover_int
  rw [← Complex.intCast_re]
  eff

/-- Rounding with a known denominator. -/
theorem recover_rational_complex :
    Can (INPUT N : ℕ, ALL (_ : 0 < N) (x : ℂ) (_ : ∃ z : ℤ, (N : ℂ) * x = z),
      apx x ⟶ₑ FIND c : ℚ, x = c) := by
  eff_intro' N hN x h
  obtain ⟨z,hz⟩ := h
  eff_have := recover_integer_complex z
  · rw [← hz]
    esa_eff
  eff_use (z : ℚ) / N
  · eff
  · push_cast
    rw [eq_div_iff (show (N : ℂ) ≠ 0 by exact_mod_cast hN.ne'), mul_comm]
    exact hz

/-! ## Polynomials -/

local macro "SPALG " s:ident ", " t:term : term =>
  `(SP $s, ALL [Semiring $s] [ContinuousAdd $s] [ContinuousMul $s],
    saQuant $s ⟶ₑ saEq $s ⟶ₑ saAdd $s ⟶ₑ saMul $s ⟶ₑ $t)

section
open Polynomial

@[effect] theorem poly_eval₂ :
    Can (SPALG S, ALL (R : Type*) [Semiring R] [ERep R] (f : R →+* S),
      (INPUT r, apx (f r)) ⟶ₑ ALL x : S, apx x ⟶ₑ
      INPUT p, apx (eval₂ f x p)) := by
  eff_intro' S R f x
  eff_apply Poly.can_induction R _
  · rw [eval₂_zero]
    esa_eff
  · simp only [eval₂_monomial]
    esa_eff
  · simp only [eval₂_add]
    esa_eff

@[effect] theorem poly_aeval :
    Can (SPALG S, ALL (R : Type*) [CommSemiring R] [ERep R] [Algebra R S],
      (INPUT r, apx (algebraMap R S r)) ⟶ₑ ALL x : S, apx x ⟶ₑ
      INPUT p : R[X], apx (aeval x p)) := by
  simp only [aeval_def]
  esa_eff

end

section
open MvPolynomial

local macro "SPMV " s:ident r:ident i:ident ", " t:term : term =>
  `(SP $s, ALL [CommSemiring $s] [ContinuousAdd $s] [ContinuousMul $s]
      ($r:ident : Type*) [CommSemiring $r] [ERep $r] ($i:ident : Type*) [ERep $i],
    saQuant $s ⟶ₑ saEq $s ⟶ₑ saAdd $s ⟶ₑ saMul $s ⟶ₑ $t)

@[effect] theorem mv_eval₂ :
    Can (SPMV S R ι,
      ALL f : R →+* S, (INPUT r, apx (f r)) ⟶ₑ
      ALL x : ι → S, (INPUT i, apx (x i)) ⟶ₑ
      INPUT p, apx (eval₂ f x p)) := by
  eff_intro' S R ι f x
  eff_apply Mv.can_induction R ι _
  · rw [eval₂_zero]
    esa_eff
  · simp only [eval₂_C]
    esa_eff
  · simp only [eval₂_add]
    esa_eff
  · simp only [eval₂_mul, eval₂_X]
    esa_eff

@[effect] theorem mv_aeval :
    Can (SPMV S R ι, ALL [Algebra R S],
      (INPUT r, apx (algebraMap R S r)) ⟶ₑ
      ALL x : ι → S, (INPUT i, apx (x i)) ⟶ₑ
      INPUT p : MvPolynomial ι R, apx (aeval x p)) := by
  simp only [aeval_def]
  esa_eff

end

end apx
end OAI.NumberTheory.Transcendence.Effective
