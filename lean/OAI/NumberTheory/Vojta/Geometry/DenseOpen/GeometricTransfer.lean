module

import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionFieldExtension
public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.Positivity
public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.ArcTransfer
public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TransferCriterion
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalGenerator
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Monomial
import OAI.NumberTheory.Vojta.Geometry.DenseOpen.BigLineBundles

/-!
# Uniform open: the geometric transfer step

Given the algebraic (Witt) tensor transfer statement and the arc
criterion for determinant positivity, we deduce the geometric dense
open theorem on log pairs.
-/

open AlgebraicGeometry CategoryTheory Filter Topology

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen

open WittTransfer

namespace ChartTransfer

variable {k : Type} [Field k]
  {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  {π : X ⟶ Sp k} {D : Set X}
  {n : ℕ}

/-! ## Local-to-global tools -/

/-- Function-field coordinates realized as a log chart at x. -/
def Coords (π : X ⟶ Sp k) (D : Set X) (x : X) (z : Fin n → X.Fn) : Prop :=
  ∃ t, IsLogChart π D x t ∧ ∀ i, X.toFn x (t i) = z i

variable {x : X} {z : Fin n → X.Fn}

lemma Coords.raw (h : Coords π D x z) :
    ∃ s : Fin n → X.Raw, (∀ i, X.RegAt x (s i)) ∧
      IsLogChart π D x (fun i => s i x) ∧ ∀ i, X.atGen (s i) = z i := by
  obtain ⟨t, ht, he⟩ := h
  choose s hs e using fun i => X.exists_regAt (t i)
  exact ⟨s, hs, by rwa [funext e], fun i => by rw [← (hs i).toFn, e, he]⟩

lemma Coords.ne (h : Coords π D x z) (i : Fin n) : z i ≠ 0 := by
  obtain ⟨t, ht, he⟩ := h
  rw [← he]
  exact ht.toFn_ne_zero i

lemma Coords.eventually (h : Coords π D x z) (hsnc : SNC π D) :
    ∀ᶠ y in 𝓝 x, Coords π D y z := by
  obtain ⟨s, hs, hc, he⟩ := h.raw
  filter_upwards [hc.eventually s hs hsnc.isCartier,
    eventually_all.mpr (fun i => (hs i).eventually)] with y hy hr
  exact ⟨_, hy, fun i => (hr i).toFn.trans (he i)⟩

lemma finite_cover {T : Type} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    {A : Type*} (P : T → A → Prop) (h : ∀ x : T, ∃ a, ∀ᶠ y in 𝓝 x, P y a) :
    ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (z : B → A),
      (∀ b, ∃ x, P x (z b)) ∧ ∀ x, ∃ b, P x (z b) := by
  choose a ha using h
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover
    (fun x => {y | P y (a x)}) (fun x _ => ha x)
  have cover (y : T) : ∃ b : s, P y (a b) := by
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
    exact ⟨⟨x, hx⟩, hy⟩
  exact ⟨s, inferInstance, ⟨(cover (Classical.ofNonempty)).choose⟩, fun b => a b,
    fun b => ⟨b, (ha b).self_of_nhds⟩, cover⟩

/-! ## Target data -/

open Module

private lemma det_formula {F : Type} [Field F] [Algebra k F]
    (b : Basis (Fin n) F Ω[F⁄k]) (z : Fin n → F) :
    (Matrix.of fun i j => b.coord j (KaehlerDifferential.D k F (z i)) / z i).det =
      b.det (fun i => (z i)⁻¹ • KaehlerDifferential.D k F (z i)) := by
  rw [Basis.det_apply, ← Matrix.det_transpose]
  congr 1
  ext i j
  change _ / z j = b.coord i (_ • _)
  rw [map_smul, smul_eq_mul, ← div_eq_inv_mul]

lemma Coords.dlog_basis (h : Coords π D x z) :
    letI := π.spFn.toAlgebra
    ∃ e : Basis (Fin n) X.Fn Ω[X.Fn⁄k],
      ∀ i, e i = (z i)⁻¹ • KaehlerDifferential.D k X.Fn (z i) := by
  obtain ⟨t, ht, he⟩ := h
  rw [← funext he]
  exact ht.dlog_basis

/-- A finite log atlas on the target, with étale coordinates, a pilot
basis of differentials, and log Jacobian representing each chart's local
generator in that basis (up to one fixed global rational scaling). -/
lemma target (gen : ChartGeneratorThm) [CompactSpace X] (h : SNC π D) :
    letI := π.spFn.toAlgebra
    ∃ (n : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (Z : TargetData k X.Fn (Fin n) A) (c : X.Fn),
      c ≠ 0 ∧ ∀ x, ∃ a, Coords π D x (Z.f a) ∧
        IsFrame (logCanonical π D) x (c * Z.jac a) := by
  let := π.spFn.toAlgebra
  obtain ⟨n, b₀, c, hn, hc, hframe⟩ := gen h
  obtain ⟨t, ht⟩ := h.exists_logChart (genericPoint X) (hn _)
  have hb : (algebraMap k X.Fn).FormalChart (X.toFn _ ∘ t) :=
    chart_formal_atGen ht.chart
  let b := hb.basis

  have hcov (x : X) : ∃ z : Fin n → X.Fn, ∀ᶠ y in 𝓝 x, Coords π D y z := by
    obtain ⟨t, ht⟩ := h.exists_logChart x (hn x)
    exact ⟨_, Coords.eventually ⟨t, ht, fun _ => rfl⟩ h⟩
  obtain ⟨A, _, _, z, hz, hcover⟩ := finite_cover (Coords π D) hcov
  let Z : TargetData k X.Fn (Fin n) A := {
    t := X.toFn _ ∘ t
    b := b
    hb := hb.basis_apply
    f := z
    hf := fun a => (hz a).choose_spec.ne
    hne := fun a => by
      obtain ⟨e, he⟩ := (hz a).choose_spec.dlog_basis
      rw [det_formula, ← funext he]
      exact (b.isUnit_det e).ne_zero }
  refine ⟨n, A, ‹_›, ‹_›, Z, c * b₀.det b,
    mul_ne_zero hc (b₀.isUnit_det b).ne_zero, fun x => ?_⟩
  obtain ⟨a, ha⟩ := hcover x
  refine ⟨a, ha, ?_⟩
  change Coords π D x (Z.f a) at ha
  obtain ⟨w, hw, he⟩ := ha
  obtain ⟨e, he'⟩ := hw.dlog_basis
  rw [mul_assoc, TargetData.jac, det_formula, ← funext he, ← funext he',
    show Z.b = b from rfl, Basis.det_mul_det, funext he']
  exact hframe x w hw

/-! ## Source criterion -/

/-- Abstract source step. It suffices to make a paid mark locally on the source,
persisting on a neighborhood, given supply for any finite family of marks. -/
lemma source (gen : ChartGeneratorThm) (arc : ArcGoal)
    [CharZero k] (ρ : Y ⟶ Sp k) [IsProjective ρ] {E : Set Y}
    (h : SNC ρ E) {H : Y.Line} (hH : Big H) {q : Y.Fn} (hq : q ≠ 0)
    {F A : Type} [Field F] [Algebra k F]
    (Z : TargetData k F (Fin n) A) (S : Finset F) (L N : ℕ) :
    letI := ρ.spFn.toAlgebra
    ∀ v : Eval k F Y.Fn,
      (∀ (d : ℕ) {B : Type} [Fintype B] [Nonempty B]
          (b : Basis (Fin d) Y.Fn Ω[Y.Fn⁄k])
          (c : B → Chart k Y.Fn (Fin d)) (m : ∀ i, Mark Z S v (c i)),
          Supply L N b c m) →
      (∀ (d : ℕ) (y : Y) (z : Fin d → Y.Fn), Coords ρ E y z →
        ∃ (c : Chart k Y.Fn (Fin d)) (m : Mark Z S v c), c.x = z ∧
          ∀ᶠ y' in 𝓝 y, Paid H L q y' c m) →
      QEff (logCanonical ρ E ^ (N + 1) / H) := by
  let := ρ.spFn.toAlgebra
  intro v hsup hlocal
  have := h.smooth
  have := IsProjective.isProper ρ
  have := QuasiCompact.compactSpace_of_compactSpace ρ
  have := quasiSeparatedSpace_of_quasiSeparated ρ
  obtain ⟨d, b, r, hd, hr, hf⟩ := gen h
  let P (y : Y) (p : Σ c : Chart k Y.Fn (Fin d), Mark Z S v c) :=
    Coords ρ E y p.1.x ∧ Paid H L q y p.1 p.2
  have hp (y : Y) : ∃ p, ∀ᶠ y' in 𝓝 y, P y' p := by
    obtain ⟨t, ht⟩ := h.exists_logChart y (hd y)
    have hz : Coords ρ E y _ := ⟨t, ht, fun i => rfl⟩
    obtain ⟨c, m, he, hmk⟩ := hlocal d y _ hz
    rw [← he] at hz
    exact ⟨⟨c, m⟩, (hz.eventually h).and hmk⟩
  obtain ⟨B, _, _, p, -, hcov⟩ := finite_cover P hp
  obtain ⟨T, Slots, _, R, hne, hdeg, hcoeff⟩ :=
    supply_padding (hsup d b (fun i => (p i).1) (fun i => (p i).2)) hH hq
  refine arc ρ _ _ _ _ (cuts_boundary h.isCartier).reg hH d b r hr R T _ hne hdeg ?_
  intro y
  obtain ⟨i, ⟨t, ht, he⟩, hpaid⟩ := hcov y
  have hb (j) : (p i).1.b j = dlog k (Y.toFn y (t j)) := by
    rw [he]
    exact (p i).1.hb _
  refine ⟨t, _, ht.formallyEtale, ht.ne_zero, ht.associated h.isCartier, hb, ?_,
    hcoeff y i hpaid⟩
  obtain ⟨u, hu, e⟩ := hf y t ht
  rw [funext hb]
  exact ⟨(u : Y.Raw), hu, Pi.isUnit_iff.mp u.isUnit _, e⟩

/-! ## Local payoff -/

variable {f : Y ⟶ X}

lemma monomial {g : X.Fn → Y.Fn} (hg : IsEval f g)
    (h : SNC π D) (hY : SNC (f ≫ π) (f ⁻¹' D))
    {d : ℕ} (y : Y) (w : Fin d → Y.Fn)
    (hw : Coords (f ≫ π) (f ⁻¹' D) y w)
    (hz : Coords π D (f y) z) (i : Fin n) :
    Monomial y w (g (z i)) := by
  obtain ⟨s, hs, hc, he⟩ := hz.raw
  obtain ⟨t, ht, e⟩ := hw
  have hr : Y.RegAt y (f.rawMap (s i)) := (hs i).map f y
  have hu : ∀ᶠ y' in 𝓝 y, y' ∉ f ⁻¹' D → IsUnit (f.rawMap (s i) y') := by
    filter_upwards [f.continuous.continuousAt.eventually (hc.eventually s hs h.isCartier)]
      with y' hc' hy'
    exact (hc'.isUnit_off h.isClosed hy' i).map (f.mapOs _)
  obtain ⟨m, hm⟩ := ht.monomial hY.nc hr hu
  obtain ⟨u, eu⟩ := hm.symm
  refine ⟨Y.toFn y u, (u.isUnit.map _).ne_zero,
    ⟨Y.toFn_mem .., Y.toFn_inv_mem u.isUnit⟩, m, ?_⟩
  rw [← he, hg.raw y (hs i), ← hr.toFn, ← eu, map_mul, mul_comm, map_prod]
  simp only [map_pow, e]

end ChartTransfer

/-! ## Assembly -/

open ChartTransfer

/-- Geometric transfer, deduced from chart-compatibility,
the Witt theorem, and the arc criterion. -/
public theorem denseOpen_step
    (gen : ChartGeneratorThm) (wt : WittTransfer.TransferTheorem) (arc : ArcGoal) :
    DenseOpenTheorem := by
  intro k _ _ _ X π _ _ D h hK H
  -- Fix atlas and Witt denominators on target
  let := π.spFn.toAlgebra
  have := h.smooth
  have := π.essFiniteType_spFn
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨n, A, _, _, Z, c, hc, hcover⟩ := target gen h
  have ht : Transfer Z := by
    cases isEmpty_or_nonempty (Fin n)
    · exact transfer_empty Z
    · exact wt Z
  obtain ⟨S, hS⟩ := ht
  -- Freeze the exponent; this puts a bound on the cost of the future supplies.
  let M := (H ^ 2)⁻¹
  obtain ⟨L, hL, p, hpad⟩ := exists_padding hK M S hc
  obtain ⟨E, N, hwt⟩ := hS L hL
  -- Conditions cutting out the open
  obtain ⟨U, hU, ho, hn⟩ := mem_nhds_iff.mp ((eventually_both_finset S).and
    ((eventually_both_finset E).and ((eventually_both_line M p).and
      (eventually_all.mpr (fun a => eventually_both (Z.jac a))))))
  refine ⟨U, ho, ⟨_, hn⟩, N + 1, Nat.succ_pos _, ?_⟩
  -- Source Y and partial specialization v
  rintro Y f _ _ _ hY hH ⟨y₀, hy₀⟩
  let := (f ≫ π).spFn.toAlgebra
  have := hY.smooth
  have := (f ≫ π).essFiniteType_spFn
  let x := f (genericPoint Y)
  have hx : x ∈ U := at_image_generic f y₀ (ho.eventually_mem hy₀)
  obtain ⟨hs, he, hp, hj⟩ := hU hx
  obtain ⟨v, hdom, hg⟩ := exists_eval π f
  have good {T : Finset X.Fn} (hT : ∀ d ∈ T, Both x d) : v.Good T := by
    intro d hd
    change d ∈ v.R.toSubring ∧ d⁻¹ ∈ v.R.toSubring
    rw [hdom]
    exact hT d hd
  -- Source criterion reduces to producing a paid mark locally
  refine source gen arc _ hY hH (hg.ne_zero_line hp hpad.ne) Z S L N v
    (fun _ _ _ _ => hwt v (good hs) (good he)) ?_
  intro d y w hw
  obtain ⟨a, ha, hf⟩ := hcover (f y)
  obtain ⟨r, hr, hrmem, hclr, hreg⟩ :=
    hpad.budget hg y hs hp (hj a) (Z.hne a) hf
  rw [show f.lineMap M = ((f.lineMap H)^2)⁻¹ by unfold M; rw [map_inv, map_pow]]
    at hreg
  obtain ⟨b, hb⟩ := hw.dlog_basis
  obtain ⟨t, ht, ht'⟩ := hw
  exact exists_paid _ ht.chart ht' (Coords.ne ⟨_, ht, ht'⟩) b hb v a
    (hg.ne_zero (hj a).1 (hj a).2 (Z.hne a))
    (monomial hg h hY y w ⟨_, ht, ht'⟩ ha) r hr hrmem hclr hreg

end OAI.NumberTheory.Vojta.Geometry.DenseOpen
