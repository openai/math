module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamTame
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Morse
public import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Analytic pencils

At an algebraic Morse point the analytified pencil has a local normal
form as required for `IsPencil`. At a noncritical point there are local
moves. We formulate a criterion for `IsPencil` given these algebraic
conditions along with paths between critical points.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry Filter Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Pencil

open Betti

section morse

variable {T U : Type} [TopologicalSpace T] [TopologicalSpace U] {n : ℕ}

lemma MorseAt.of_homeomorph (e : T ≃ₜ U) {x : T} {f : T → ℂ} {g : U → ℂ}
    (h : MorseAt n g (e x)) (eq : ∀ t, g (e t) = f t) : MorseAt n f x := by
  obtain ⟨z, hx, hz, hd⟩ := h
  refine ⟨e.toOpenPartialHomeomorph.trans z, ⟨trivial, hx⟩, hz, fun y hy ↦ ?_⟩
  rw [← eq, ← eq]
  exact hd _ hy.2

private lemma sqrt_analyticAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {u : E → ℂ} (h : AnalyticAt ℂ u x) (hx : u x ≠ 0) :
    ∃ v : E → ℂ, AnalyticAt ℂ v x ∧ ∀ z, v z ^ 2 = u z := by
  let r := ((2 : ℕ) : ℂ)⁻¹
  have sq (z : ℂ) : (z ^ r)^2 = z := Complex.cpow_nat_inv_pow z (by decide)
  refine ⟨fun z ↦ (u z / u x)^r * u x^r, ?_, ?_⟩
  · exact (((h.div analyticAt_const hx).cpow analyticAt_const (by simp [hx])).mul
      analyticAt_const)
  · intro z
    rw [mul_pow, sq, sq, div_mul_cancel₀ _ hx]

private lemma chart_mul {ι : Type} [Fintype ι] {V : (ι → ℂ) → (ι → ℂ)}
    (h : AnalyticAt ℂ V 0) (hne : ∀ i, V 0 i ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ι → ℂ) (ι → ℂ),
      0 ∈ e.source ∧ ∀ z, e z = V z * z := by
  let u : (ι → ℂ)ˣ := Units.mkOfMulEqOne (V 0) (V 0)⁻¹
    (funext fun i ↦ mul_inv_cancel₀ (hne i))
  let e := (Units.mulLeftLinearEquiv ℂ _ u).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt (fun z ↦ V z * z) e.toContinuousLinearMap 0 := by
    have deriv := h.hasStrictFDerivAt.mul (hasStrictFDerivAt_id (𝕜 := ℂ) 0)
    rw [id_eq, zero_smul, add_zero] at deriv
    exact deriv
  exact ⟨hd.toOpenPartialHomeomorph _, hd.mem_toOpenPartialHomeomorph_source, fun _ ↦ rfl⟩

lemma MorseAt.of_diagonal (e : OpenPartialHomeomorph T (Fin n → ℂ))
    {x : T} {g : T → ℂ} (hx : x ∈ e.source) (he : e x = 0)
    (u : Fin n → (Fin n → ℂ) → ℂ)
    (hu : ∀ i, AnalyticAt ℂ (u i) 0) (hne : ∀ i, u i 0 ≠ 0)
    (eq : ∀ᶠ t in 𝓝 x, g t = g x + ∑ i, u i (e t) * (e t i)^2) :
    MorseAt n g x := by
  choose v hv vsq using fun i ↦ sqrt_analyticAt (hu i) (hne i)
  have vn (i) : v i 0 ≠ 0 := by
    intro h
    apply hne i
    rw [← vsq, h]
    simp
  obtain ⟨a, ha, av⟩ := chart_mul (AnalyticAt.pi hv) vn
  let z := (e.trans a).trans
    (EuclideanSpace.equiv _ ℂ).symm.toHomeomorph.toOpenPartialHomeomorph
  have z0 : z x = 0 := by
    change (EuclideanSpace.equiv _ ℂ).symm (a (e x)) = 0
    rw [he, av, mul_zero, map_zero]
  let s := {t | g t = g x + ∑ i, (z t i)^2}
  have hs : s ∈ 𝓝 x := eq.mono fun t ht ↦ ht.trans (congrArg (g x + ·)
    (Finset.sum_congr rfl fun i _ ↦ by
      change _ = a (e t) i ^ 2
      rw [av, Pi.mul_apply, mul_pow, vsq]))
  refine ⟨z.restr s, ?_, z0, ?_⟩
  · rw [OpenPartialHomeomorph.restr_source]
    exact ⟨⟨⟨hx, show e x ∈ a.source by rwa [he]⟩, trivial⟩, mem_interior_iff_mem_nhds.mpr hs⟩
  · intro t ht
    rw [OpenPartialHomeomorph.restr_source] at ht
    exact (interior_subset ht.2 : t ∈ s)

end morse

section algebraic

open Scheme.pt Scheme.Hom

variable {X S : Scheme.{0}} {n : ℕ}

private lemma morseAt_rat {f : X ⟶ Sp ℂ} (x : f.An (Sp.pt (RingHom.id ℂ)))
    (h : f.SmoothAt x.val.support) (hd : f.rdim x.val.support = n)
    {g : X.Raw} (hg : X.RegAt x.val.support g) (m : f.Morse x.val g) :
    MorseAt n (fun y ↦ y.val.eval g) x := by
  let r := Sp.raw (-(x.val.eval g))
  let g' := g + f.rawMap r
  have rg' : X.RegAt x.val.support g' := hg.add ((Sp.regAt_raw ..).map f _)
  have val (y : f.An (Sp.pt (RingHom.id ℂ))) :
      y.val.eval g' = y.val.eval g - x.val.eval g := by
    simp [g', ← eval_pt, y.property, r, sub_eq_add_neg]
  obtain ⟨u, z, hu, unit, hz, vz, c, eq⟩ :=
    ((morse_add_base r).mpr m).diagonalize x.val h x.property
      ((val x).trans (sub_self _)) (by norm_num) hd
  obtain ⟨e, hx, ez⟩ := c.exists_anChart (x := x) z hz
  have e0 : e x = 0 := by rw [ez]; exact funext vz
  have ei : e.symm 0 = x := by rw [← e0, e.left_inv hx]
  apply MorseAt.of_diagonal e.toOpenPartialHomeomorph hx e0
    (fun i w ↦ (e.symm w).val.eval (u i))
  · intro i
    have ui : X.RegAt (e.symm 0).val.support (u i) := ei.symm ▸ hu i
    exact (ui.holAt_eval.comp (x := 0) (f := fun w ↦ (e.symm w).val)
      (Analytic.regAt_subtype_val.comp (f := e.symm)
        (e.symm_regAt (e0 ▸ e.map_source hx)))).analyticAt
  · intro i
    rw [ei]
    exact ((unit i).map x.val.evalOs).ne_zero
  · have reg : X.RegAt x.val.support (∑ i, u i * z i ^ 2) :=
      (X.regAtSubring _).sum_mem fun i _ ↦ (hu i).mul ((X.regAtSubring _).pow_mem (hz i) _)
    filter_upwards [e.eventually_left_inv hx,
      ((continuous_support.comp continuous_subtype_val).tendsto x).eventually
        (rg'.eventuallyEq reg eq)] with y hy ey
    simp only [Analytic.RegChart.coe_toOpenPartialHomeomorph, hy]
    rw [ez]
    rw [← sub_eq_iff_eq_add', ← val, y.val.eval_congr ey, map_sum]
    simp

variable {f : X ⟶ S} {s : S.pt ℂ}

lemma morseAt (x : f.An s)
    (h : f.SmoothAt x.val.support) (hd : f.rdim x.val.support = n)
    {g : X.Raw} (hg : X.RegAt x.val.support g) (m : f.Morse x.val g) :
    MorseAt n (fun y ↦ y.val.eval g) x := by
  let a := pullback.fst f s.hom
  let f' := pullback.snd f s.hom
  have sq : IsPullback a f' f s.hom := .of_hasPullback ..
  let e := sq.anHomeomorph s.pt_hom_id
  have pt (y : f.An s) : a.pt (e.symm y).val = y.val :=
    congrArg Subtype.val (e.apply_symm_apply _)
  have ex : a (e.symm x).val.support = x.val.support := congrArg support (pt x)
  rw [← ex] at h hd hg
  refine MorseAt.of_homeomorph e.symm
    (morseAt_rat _ (h.baseChange sq) ((h.rdim_baseChange sq).trans hd) (hg.map a _)
      ((morse_baseChange_iff sq (pt x)).mpr m)) fun y ↦ ?_
  rw [← eval_pt, pt]

lemma move_of_not_critical (x : f.An s)
    (h : f.SmoothAt x.val.support) {g : X.Raw} (hg : X.RegAt x.val.support g)
    (hn : ¬ f.Critical x.val g) :
    CanMove (fun y ↦ y.val.eval g) ∅ x := by
  obtain ⟨_, e, hx, he⟩ := ((h.coord_unit_iff x.val g).mpr hn).exists_anChart
    (x := x) (fun _ ↦ g) (fun _ ↦ hg)
  let z := e.toOpenPartialHomeomorph.trans
    ((Homeomorph.funUnique Unit ℂ).prodCongr (Homeomorph.refl _)).toOpenPartialHomeomorph
  exact CanMove.of_prod_left z ⟨hx, trivial⟩ ∅
    (Eventually.of_forall fun y ↦ ⟨he y (), Iff.rfl⟩)

end algebraic

/-! ## Paths of simple roots

For a polynomial vanishing on the bad locus be careful that repeated
components are allowed. We only need an auxiliary polynomial vanishing
there with generically simple roots.
-/

section squarefree

open Polynomial

/-- Given a nonzero polynomial over a characteristic-zero domain, one
can choose an element of the radical of its ideal which becomes separable
in every fiber over some nonempty open. -/
lemma separable_fibers {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {p : R[X]} (hp : p ≠ 0) :
    ∃ q ∈ (Ideal.span {p}).radical, ∃ d : R, d ≠ 0 ∧
      C d ∈ Ideal.span {q, derivative q} := by
  let K := FractionRing R
  let := Polynomial.algebra (R := R) (A := K)
  let M := (nonZeroDivisors R).map C
  have : IsLocalization M K[X] := Polynomial.isLocalization ..
  let φ := algebraMap R[X] K[X]
  have map (s : R[X]) : φ s = s.map (algebraMap R K) := rfl
  let I := Ideal.span {p}
  let J := I.radical.map φ
  have radical : J.radical = J := by
    unfold J φ
    rw [IsLocalization.map_radical M]
    simp
  obtain ⟨⟨⟨q, hq⟩, r⟩, eq⟩ := (IsLocalization.mem_map_algebraMap_iff M K[X]).mp
    (Submodule.IsPrincipal.generator_mem J)
  have span : Ideal.span {φ q} = J := by
    change _ * φ r = φ q at eq
    rw [← eq, Ideal.span_singleton_mul_right_unit (IsLocalization.map_units K[X] r),
      Ideal.span_singleton_generator]
  have dvd : φ q ∣ φ p := by
    rw [← Ideal.mem_span_singleton, span]
    exact Ideal.mem_map_of_mem φ (Ideal.le_radical (Ideal.subset_span rfl))
  have pne : φ p ≠ 0 := by
    rw [map]
    exact (Polynomial.map_injective _ (IsFractionRing.injective R K)).ne hp |>.trans_eq
      (Polynomial.map_zero _)
  have sep : (φ q).Separable := by
    refine PerfectField.separable_iff_squarefree.mpr
      (IsRadical.squarefree (ne_zero_of_dvd_ne_zero pne dvd) ?_)
    intro n x hx
    rw [← Ideal.mem_span_singleton, span] at hx ⊢
    rw [← radical]
    exact ⟨_, hx⟩
  have mem : φ 1 ∈ (Ideal.span {q, derivative q}).map φ := by
    obtain ⟨u, v, huv⟩ := sep
    rw [map_one, ← huv, show derivative (φ q) = φ (derivative q) by
      rw [map, derivative_map, ← map]]
    exact add_mem
      (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem φ (Ideal.subset_span (by simp))))
      (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem φ (Ideal.subset_span (by simp))))
  obtain ⟨_, ⟨d, hd, rfl⟩, eq⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff M K[X] _ _).mp mem
  exact ⟨q, hq, d, nonZeroDivisors.ne_zero hd, by simpa using eq⟩

private lemma cont_divided {R T : Type*} [CommRing R] [TopologicalSpace T]
    (φ : T → R →+* ℂ) (hφ : ∀ r, Continuous (fun t ↦ φ t r))
    (z : T → ℂ) (hz : Continuous z)
    (q : R[X]) :
    Continuous (fun t ↦ q.eval₂ (φ t) (z t)) ∧
    ∃ D : T × ℂ → ℂ, Continuous D ∧
      (∀ t, D (t, 0) = (derivative q).eval₂ (φ t) (z t)) ∧
      (∀ t w, q.eval₂ (φ t) (z t + w) = q.eval₂ (φ t) (z t) + w * D (t, w)) := by
  induction q using Polynomial.induction_on with
  | C a => exact ⟨by simpa using hφ a, fun _ ↦ 0, continuous_const, by simp⟩
  | add q r ih jh =>
    obtain ⟨cq, D, cd, d, de⟩ := ih
    obtain ⟨cr, E, ce, e, ee⟩ := jh
    simp only [map_add, eval₂_add]
    exact ⟨cq.add cr, D + E, cd.add ce, fun t ↦ congrArg₂ (· + ·) (d t) (e t),
      fun t w ↦ by rw [de, ee, Pi.add_apply]; ring⟩
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    generalize C a * X ^ n = p at ih ⊢
    obtain ⟨cp, D, cd, d, de⟩ := ih
    simp only [derivative_mul, derivative_X, mul_one, eval₂_add, eval₂_mul, eval₂_X]
    refine ⟨cp.mul hz, fun s ↦ D s * (z s.1 + s.2) + p.eval₂ (φ s.1) (z s.1),
      (cd.mul ((hz.comp continuous_fst).add continuous_snd)).add (cp.comp continuous_fst),
      by simp [d], fun t w ↦ ?_⟩
    rw [de]
    ring

private lemma tube {R T : Type*} [CommRing R] [TopologicalSpace T] [CompactSpace T]
    (φ : T → R →+* ℂ) (hφ : ∀ r, Continuous (fun t ↦ φ t r))
    (z : T → ℂ) (hz : Continuous z)
    (q : R[X]) (hq : ∀ t, q.eval₂ (φ t) (z t) = 0)
    (hd : ∀ t, (derivative q).eval₂ (φ t) (z t) ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      ∀ t w, w ≠ 0 → ‖w‖ < r → q.eval₂ (φ t) (z t + w) ≠ 0 := by
  obtain ⟨D, cd, dz, de⟩ := (cont_divided φ hφ z hz q).2
  obtain ⟨u, v, _, ov, hu, hv, h⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : ℂ))) (isOpen_ne_fun cd continuous_const) (by
      rintro ⟨t, w⟩ ⟨_, hw⟩
      obtain rfl : w = 0 := hw
      exact (dz t).trans_ne (hd t))
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp ov 0 (hv rfl)
  refine ⟨r, hr, fun t w hw hn ↦ ?_⟩
  rw [de, hq, zero_add]
  exact mul_ne_zero hw (h (a := (t,w)) ⟨hu trivial, sub (by simpa using hn)⟩)

end squarefree

variable {E : Type} [TopologicalSpace E]

structure Tube (good : Set (E × ℂ)) (U : Set E) : Prop where
  cofinite (s : E) : s ∈ U → ((line s ⁻¹' good)ᶜ).Finite
  along {x y : E × ℂ} (p : Path x y) (hu : ∀ t, (p t).1 ∈ U)
      (hb : ∀ t, p t ∉ good) :
    ∃ r : ℝ, 0 < r ∧ ∀ t w, w ≠ 0 → ‖w‖ < r → ((p t).1, (p t).2 + w) ∈ good

open Polynomial in
lemma tube_of_polynomial (good : Set (E × ℂ))
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (φ : E → R →+* ℂ) (hφ : ∀ r, Continuous (fun s ↦ φ s r))
    (p : R[X]) (hp : p ≠ 0)
    (bad : ∀ s z, (s,z) ∉ good → p.eval₂ (φ s) z = 0) :
    ∃ d : R, d ≠ 0 ∧ Tube good {s | φ s d ≠ 0} := by
  obtain ⟨q, ⟨n, hq⟩, d, hd, bez⟩ := separable_fibers hp
  have qb (s z) (hb : (s,z) ∉ good) : q.eval₂ (φ s) z = 0 := by
    obtain ⟨a, eq⟩ := Ideal.mem_span_singleton.mp hq
    by_contra h
    apply pow_ne_zero n h
    rw [← eval₂_pow, eq, eval₂_mul, bad _ _ hb, zero_mul]
  have der (s z) (hs : φ s d ≠ 0) (hz : q.eval₂ (φ s) z = 0) :
      (derivative q).eval₂ (φ s) z ≠ 0 := by
    intro h
    have le : Ideal.span {q, derivative q} ≤ RingHom.ker (eval₂RingHom (φ s) z) :=
      Ideal.span_le.mpr (Set.insert_subset hz (Set.singleton_subset_iff.mpr h))
    apply hs
    simpa using RingHom.mem_ker.mp (le bez)
  refine ⟨d, hd, ?_, ?_⟩
  · intro s hs
    have ne : q.map (φ s) ≠ 0 := by
      intro eq
      specialize der s 0 hs
      rw [eval₂_eq_eval_map, eval₂_eq_eval_map, ← derivative_map, eq] at der
      simp at der
    exact (finite_setOfPred_isRoot ne).subset
      (fun z hz ↦ (eval_map ..).trans (qb s z hz))
  · intro x y γ hu hb
    obtain ⟨r, hr, h⟩ := tube (fun t ↦ φ (γ t).1) (fun a ↦ (hφ a).comp γ.continuous.fst)
      (fun t ↦ (γ t).2) γ.continuous.snd q (fun t ↦ qb _ _ (hb t))
      (fun t ↦ der _ _ (hu t) (qb _ _ (hb t)))
    exact ⟨r, hr, fun t w hw hn ↦ by_contra fun h' ↦ h t w hw hn (qb _ _ h')⟩

/-! ## Criterion -/

variable {T : Type} [TopologicalSpace T] {X V : Scheme.{0}}
  {π : X ⟶ V}

private lemma pb_homeo {F : T → E × ℂ} (c : Continuous F) (e : T ≃ₜ X.pt ℂ)
    (v : V.pt ℂ → E) (inj : Function.Injective v)
    (w : ∀ t, (F t).1 = v (π.pt (e t))) (s : V.pt ℂ) :
    ∃ r : PB F (v s) ≃ₜ π.An s, ∀ p, (r p).val = e p.val.1 := by
  let r : PB F (v s) ≃ₜ π.An s := {
    toFun p := ⟨e p.val.1, inj (by rw [← w, p.property]; rfl)⟩
    invFun x := ⟨(e.symm x.val, (F (e.symm x.val)).2),
      Prod.ext (by rw [w, e.apply_symm_apply, x.property]; rfl) rfl⟩
    left_inv p := Subtype.ext (by dsimp only; rw [e.symm_apply_apply, p.property]; rfl)
    right_inv x := Subtype.ext (e.apply_symm_apply _)
    continuous_toFun := (e.continuous.comp continuous_subtype_val.fst).subtype_mk _
    continuous_invFun :=
      ((continuous_id.prodMk c.snd).comp
        (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _
  }
  exact ⟨r, fun _ ↦ rfl⟩

lemma criterion {F : T → E × ℂ} {n : ℕ}
    (c : Continuous F) (e : T ≃ₜ X.pt ℂ) (v : V.pt ℂ → E) (vinj : Function.Injective v)
    (g : X.Raw) (w : ∀ t, F t = (v (π.pt (e t)), (e t).eval g))
    (sm : Smooth π) (hd : ∀ x, π.rdim x = n) (reg : X.RegOn Set.univ g)
    {good : Set (E × ℂ)} {U : Set E} (tube : Tube good U) (s : V.pt ℂ) (su : v s ∈ U)
    (bad : ∀ x : X.pt ℂ, π.Critical x g → (v (π.pt x), x.eval g) ∉ good)
    (morse : ∀ x, π.pt x = s → π.Critical x g → π.Morse x g)
    (inj : ∀ x y, π.pt x = s → π.pt y = s → π.Critical x g → π.Critical y g →
      x.eval g = y.eval g → x = y)
    (links : ∀ x y, π.pt x = s → π.pt y = s → π.Critical x g → π.Critical y g →
      JoinedIn {z | π.Critical z g ∧ v (π.pt z) ∈ U} x y) :
    ∃ nodes, IsPencil n F good (v s) nodes := by
  obtain ⟨r, hr⟩ := pb_homeo (π := π) c e v vinj (fun t ↦ congrArg Prod.fst (w t)) s
  have ev (p) : (r p).val.eval g = proj F (v s) p := by
    rw [hr]
    exact congrArg Prod.snd ((w _).symm.trans p.property)
  refine ⟨{p | π.Critical (r p).val g}, tube.cofinite _ su, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact CanMove.of_chart r.toOpenPartialHomeomorph trivial
      (move_of_not_critical (r p) (π.smoothAt _) (reg _ trivial) hp)
      (Eventually.of_forall fun q ↦ ⟨ev q, Iff.rfl⟩)
  · intro p hp
    exact MorseAt.of_homeomorph r
      (morseAt (r p) (π.smoothAt _) (hd _) (reg _ trivial)
        (morse _ (r p).property hp)) ev
  · intro p hp
    have := bad _ hp
    rwa [(r p).property, ev] at this
  · intro p hp q hq eq
    exact r.injective (Subtype.ext
      (inj _ _ (r p).property (r q).property hp hq (by rw [ev, ev, eq])))
  · intro p q hp hq
    obtain ⟨γ, hγ⟩ := links _ _ (r p).property (r q).property hp hq
    have cont : Continuous (fun x : X.pt ℂ ↦ (v (π.pt x), x.eval g)) :=
      (c.comp e.symm.continuous).congr fun x ↦ by rw [Function.comp_apply, w, e.apply_symm_apply]
    have eq (t) : line (v s) (proj F (v s) t) =
        (v (π.pt (r t).val), (r t).val.eval g) := by rw [(r t).property, ev]; rfl
    exact ⟨(γ.map cont).cast (eq p) (eq q),
      tube.along _ (fun t ↦ (hγ t).2) (fun t ↦ bad _ (hγ t).1)⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M.Pencil
