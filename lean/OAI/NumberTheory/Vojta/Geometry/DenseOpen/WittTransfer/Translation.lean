module

public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.NegativeTwists
public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.JetPullback
import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.GrowthRing
import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.GrowthBounds
import OAI.NumberTheory.Transcendence.Fields.Kaehler
import OAI.NumberTheory.ABC.Witt.Expand

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer

open Filter MvPolynomial Module KaehlerDifferential OAI.NumberTheory.ABC.Witt Jets Translation
open scoped Disk

variable {k F G I A J B : Type} [Field k] [Field F] [Algebra k F]
  [Field G] [Algebra k G] [Fintype I] [DecidableEq I] [Fintype J]
  {X : TargetData k F I A} {S : Finset F} {v : Eval k F G}
  {U : UltraDatum k} {E : ExtensionDatum U G}
  {chart : B → Chart k G J} {L m q : ℕ}
  {κ : k →+* Ultrafield U.u (fun i => W (U.p i) (m+1) (U.k' i))}

/-! ## Shifting integrally -/

private abbrev spend (m : ℕ) := (m+1) * 2

private lemma inside {T : QuantitativeShift.Test k X.t S} : (S : Set F) ⊆ T.R := by
  rw [← T.generates]
  exact Set.Subset.trans T.covers Algebra.subset_adjoin

/-- Lift the scaled shift, controlling integrality.
`y` records evaluations on the shifted jet (on T.R given by `ψ`).
`u` is to compensate for the change in Jacobian. -/
private lemma shift (T : QuantitativeShift.Test k X.t S) (hs : Covers X S) (hv : v.Good T.D)
    (H : Lifts E chart κ) (b : B) (M : Mark X T.D v (chart b))
    (δ : I → Ambient E J m) (hδ : ∀ i, δ i ∈ growth (chart b).R) :
    let r := jet H b M.r
    let before := jet H b ∘ v.g
    let integral := growth (chart b).R (E := E) (J := J) (m := m)
    ∃ (ψ : T.R →+* Ambient E J m) (y : F → Ambient E J m) (u : Ambient E J m),
      (∀ c, ψ (algebraMap k T.R c) =
        Ultrafield.map (fun i => W.map (algebraMap (U.k' i) (D E J m i))) (κ c)) ∧
      (∀ x : T.R, y x = ψ x) ∧
      (∀ i, y (X.t i) = before (X.t i) + τ * tb r ^ spend m * δ i) ∧
      u * y (X.jac M.a) = before (X.jac M.a) ∧
      u ∈ integral ∧
      (∀ x ∈ S, r * y x ∈ integral) ∧
      (∀ i, tb (y ((X.f M.a i)⁻¹)) * y (X.f M.a i) ∈ integral) := by
  classical
  intro r before A'
  have le : T.R ≤ v.R :=
    T.generates ▸ Algebra.adjoin_le_iff.mpr (fun x h => (hv x h).1)
  let ev := v.p.comp (Subalgebra.inclusion le)
  have agree (x : T.R) : v.g x = ev x := v.agree (Subalgebra.inclusion le x)
  let φ := (jet H b).comp ev.toRingHom
  have agree' (x : T.R) : before x = φ x := congrArg (jet H b) (agree x)
  have hr : r ∈ A' := jet_mem H b M.r_mem
  have clears (x : F) (hx : x ∈ T.D) : r * before x ∈ A' := by
    unfold r before
    rw [Function.comp_apply, ← map_mul]
    exact jet_mem H b (M.clears _ hx)

  obtain ⟨z, hz, eq⟩ := tb_div hr
  obtain ⟨ψ, scal, shifted, close⟩ :=
    T.shift A' τ r (fun i => z * δ i) φ τ_mem hr (fun i => mul_mem hz (hδ i))
      solves_growth solves_top (fun x hx => by rw [← agree']; exact clears x hx)
  let y (x : F) := if h : x ∈ T.R then ψ ⟨x, h⟩ else 0
  have agree_y (x : T.R) : y x = ψ x := dite_eq_left x.property
  have near (x : F) (hx : x ∈ S) : ∃ a ∈ A', y x = before x + r * a := by
    let x' : T.R := ⟨x, inside hx⟩
    obtain ⟨a, ha, he⟩ := close x' hx
    exact ⟨τ * a, mul_mem τ_mem ha, (agree_y x').trans (by rw [he, ← agree',
      ← mul_assoc r, mul_comm r τ])⟩

  -- For x, x' mutually inverse we control the ratio in either direction.
  have pair {x x' : F} (hx : x ∈ S) (hx' : x' ∈ S) (hp : x * x' = 1) :
      v.g x * v.g x' = 1 ∧
      (∃ a ∈ A', y x = a * before x) ∧
      (∃ a ∈ A', before x' = a * y x') := by
    let X : T.R := ⟨x, inside hx⟩
    let X' : T.R := ⟨x', inside hx'⟩
    have h : X * X' = 1 := Subtype.ext hp
    have g : v.g x * v.g x' = 1 := by
      change v.g X * v.g X' = _
      rw [agree, agree, ← map_mul, h, map_one]
    have g' : before x * before x' = 1 := by
      unfold before
      rw [Function.comp_apply, Function.comp_apply, ← map_mul, g, map_one]
    have hy : y x * y x' = 1 := by
      change y X * y X' = _
      rw [agree_y, agree_y, ← map_mul, h, map_one]
    have mem : before x' * y x ∈ A' := by
      obtain ⟨a, ha, e⟩ := near x hx
      rw [e, mul_add, mul_comm (before x') (before x), g', ← mul_assoc, mul_comm _ r]
      exact add_mem (one_mem _) (mul_mem (clears _ (T.covers hx')) ha)
    exact ⟨g, ⟨_, mem, by rw [mul_comm _ (before x), ← mul_assoc, g', one_mul]⟩,
      ⟨_, mem, by rw [mul_assoc, hy, mul_one]⟩⟩

  obtain ⟨u, hu, uj⟩ :=
    (pair (hs.jac_inv M.a) (hs.jac M.a) (inv_mul_cancel₀ (X.hne M.a))).2.2
  refine ⟨ψ, y, u, fun c => ?_, agree_y, fun i => ?_, uj.symm, hu, fun x hx => ?_, fun i => ?_⟩
  · rw [scal, ← jet_scalars H b]
    exact congrArg _ (ev.commutes _)
  · rw [← T.val_coord, agree_y, shifted, agree', spend, eq]
    simp only [mul_assoc]
  · obtain ⟨a, ha, e⟩ := near x hx
    rw [e, mul_add]
    exact add_mem (clears x (T.covers hx)) (mul_mem hr (mul_mem hr ha))
  · have hf := hs.chart M.a i
    have hi := hs.inv M.a i
    obtain ⟨g, ⟨a, ha, f⟩, -⟩ := pair hf hi (mul_inv_cancel₀ (X.hf M.a i))
    obtain ⟨a', ha', f'⟩ := (pair hi hf (inv_mul_cancel₀ (X.hf M.a i))).2.1
    rw [f, f', tb_mul, mul_mul_mul_comm]
    exact mul_mem (mul_mem (tb_mem ha') ha) (jet_log H b g (M.monomial i))

/-! ## Local cost bound for a moved pilot -/

/-- The charge estimate on one source chart. -/
private lemma local_cost
    (hL : 0 < L) (hq : 2 * spend m ≤ q)
    (cert : Certificate X S (L*2) m (L*q) U κ) (hs : Covers X S)
    (δ : ∀ i, I → W (U.p i) (m+1) (U.k' i))
    {e : U.I → ℕ} (he : ∀ᶠ i in U.u, e i < U.p i ^ m)
    (T : QuantitativeShift.Test k X.t S) (hv : v.Good T.D)
    (H : Lifts E chart κ) (b : B) (M : Mark X T.D v (chart b)) :
    let j := v.g (X.jac M.a)
    let t i n := (H.lift b (v.g (X.t n))).rep i
    let W' i := waeval (t i) ((move (cert.P i) (δ i)).coeff (e i))
    E.CostAll (chart b).R (fun i => U.p i ^ m) (fun i => Set.range (fun d =>
      E.red i (j^L * M.r) ^ (q * U.p i ^ m) * coeff d (W' i))) := by
  classical
  intro j t W'
  let r := (jet H b M.r).rep
  let dir (n : I) : Ambient E J m :=
    Ultrafield.mk fun i => W.map (algebraMap (U.k' i) _) (δ i n)
  obtain ⟨ψ, y, u, scal, agree, shifted, uj, hu, hy, log⟩ :=
    shift T hs hv H b M dir (fun n => scalar_mem _)
  let Y i x := (y x).rep i

  -- Choose a common budget using the integrality established in `shift`.
  let gloss i n := W.teich (W.base (Y i ((X.f M.a n)⁻¹))) * Y i (X.f M.a n)
  have mr : Ultrafield.mk r ∈ growth (chart b).R := by
    unfold r
    rw [Ultrafield.mk_rep]
    exact jet_mem H b M.r_mem
  have mu : Ultrafield.mk u.rep ∈ growth (chart b).R := by rwa [Ultrafield.mk_rep]
  have my (x : S) : Ultrafield.mk (r * (y x).rep) ∈ growth (chart b).R := by
    unfold r
    rw [map_mul, Ultrafield.mk_rep, Ultrafield.mk_rep]
    exact hy x x.property
  have mg (n : I) : Ultrafield.mk (fun i => gloss i n) ∈ growth (chart b).R := by
    have h := log n
    rw [← Ultrafield.mk_rep (y (X.f M.a n)), ← Ultrafield.mk_rep (y ((X.f M.a n)⁻¹)),
      tb_mk, ← map_mul] at h
    exact h
  obtain ⟨budget, br, bu, by', bg⟩ :=
    ((growth_iff.mp mr).and ((growth_iff.mp mu).and
      ((eventually_all.mpr fun x => growth_iff.mp (my x)).and
        (eventually_all.mpr fun n => growth_iff.mp (mg n))))).exists

  -- Read the shifted identity and coordinates on component disks.
  have identity := cert.identity _ Y T.R inside ψ scal
    (fun x => (Ultrafield.mk_rep _).trans (agree x))
  have rb := jet_base H b (x := r) (Ultrafield.mk_rep _)
  have jeq : Ultrafield.mk (u.rep * (y (X.jac M.a)).rep) = jet H b j := by
    rw [map_mul, Ultrafield.mk_rep, Ultrafield.mk_rep]
    exact uj
  have teq (n : I) : ∀ᶠ i in U.u, Y i (X.t n) =
      W.map Disk.embed (t i n) + W.teich Disk.Z * W.teich (W.base (r i)) ^ spend m *
        W.map (algebraMap (U.k' i) _) (δ i n) := by
    have h := shifted n
    unfold dir at h
    rw [← Ultrafield.mk_rep (jet H b M.r), tb_mk, Function.comp_apply, jet_eq, τ,
      ← map_pow, ← map_mul, ← map_mul, ← map_add, ← Ultrafield.mk_rep (y (X.t n))] at h
    exact Ultrafield.mk_eq_mk.mp h
  have red : ∀ᶠ i in U.u, E.red i (j ^ L * M.r) = E.red i j ^ L * E.red i M.r :=
    Ultrafield.mk_eq_mk.mp (show Ultrafield.mk (fun i => E.red i (j ^ L * M.r)) =
      Ultrafield.mk ((fun i => E.red i j)^L * fun i => E.red i M.r) by
        rw [map_mul, map_pow, E.mk_red, E.mk_red, E.mk_red, map_mul, map_pow])

  refine ⟨budget.boxSet, budget.subset, budget.2 * (L*q + (q + cert.C) + 1), ?_⟩
  filter_upwards [he, cert.cost, br, bu, eventually_all.mpr by', eventually_all.mpr bg,
    identity, rb, jet_base H b jeq, eventually_all.mpr teq, red]
    with i hi cost or' ou oy og idn hr hj ht hm
  have est := Disk.estimate hL hq hi (scalar_vcharge E J m budget i)
    (cost M.a) hr hj ht or' ou oy og (idn M.a)
  rintro _ ⟨d, rfl⟩
  dsimp only
  rw [hm, ← coeff_C_mul, map_pow, map_mul, map_pow]
  exact est d

/-! ## Global supply -/

/-- Keeping a polynomial nonzero on specialization.
The `Good` condition on its value asks that it and its inverse
be defined. -/
private lemma off (hi : AlgebraicIndependent k X.t) (P : MvPolynomial I k) (hp : P ≠ 0)
    (ht : ∀ i, X.t i ∈ v.R) (h : v.Good {aeval X.t P}) :
    aeval (v.g ∘ X.t) P ≠ 0 := by
  have hn : aeval X.t P ≠ 0 := fun e => hp (hi (e.trans (map_zero _).symm))
  let x : I → v.R := fun i => ⟨_, ht i⟩
  let y : v.R := ⟨(aeval X.t P)⁻¹, (h _ (Finset.mem_singleton_self _)).2⟩
  have prod : aeval x P * y = 1 := by
    have eq : v.R.val (aeval x P) = aeval X.t P :=
      DFunLike.congr_fun (comp_aeval x v.R.val) P
    apply Subtype.ext
    change v.R.val (aeval x P) * _ = _
    rw [eq]
    exact mul_inv_cancel₀ hn
  have prod' := congrArg v.p prod
  rw [map_mul, ← AlgHom.comp_apply, comp_aeval,
    show (fun i => v.p (x i)) = v.g ∘ X.t from funext fun i => (v.agree (x i)).symm, map_one]
    at prod'
  exact left_ne_zero_of_mul_eq_one prod'

/-- Choose a movement good for all charts in the sense needed:
we need nonvanishing only on one chart; then charge control holds on
every chart by `local_cost`. -/
private lemma supply_of_index [Nonempty B]
    (hL : 0 < L) (hq : 2 * spend m ≤ q)
    (cert : Certificate X S (L*2) m (L*q) U κ) (hs : Covers X S)
    (T : QuantitativeShift.Test k X.t S) (hv : v.Good T.D)
    (H : Lifts E chart κ) (wit : Witness H) (ind : E.Independent)
    (hx : aeval (v.g ∘ X.t) cert.index.q ≠ 0)
    (M : ∀ b, Mark X T.D v (chart b)) (basis : Basis J G Ω[G⁄k]) :
    Supply L (m*cert.C) basis chart M := by
  let b : B := Classical.ofNonempty
  let t := v.g ∘ X.t
  let z i n := (H.lift b (t n)).rep i
  have ex : ∀ᶠ i in U.u,
      ∃ (δ : I → W (U.p i) (m+1) (U.k' i)) (e : ℕ), e < U.p i ^ m ∧
        waeval (z i) ((move (cert.P i) δ).coeff e) ≠ 0 := by
    filter_upwards [cert.index.low, cert.index.avoids E ind t hx,
      eventually_all.mpr (fun n => H.base b (t n))] with i lo avoid base
    apply lo (z i)
    rw [show (fun n => W.base (z i n)) =
      algebraMap (E.G' i) _ ∘ (E.red i ∘ t) from funext base, aeval_algebraMap_apply]
    exact (map_ne_zero _).mpr avoid
  obtain ⟨g, hg, he⟩ := eventually_iff_exists_mem.mp ex
  choose! δ e bound nz using he

  let F' i := (move (cert.P i) (δ i)).coeff (e i)
  have deg : ∀ᶠ i in U.u, Deg (energy (U.p i)) (↑(m*cert.C * U.p i ^ m)) (F' i) := by
    filter_upwards [cert.degree] with i hi
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.cast_mul, mul_assoc]
      using (deg_move hi (δ i) (e i)).to_energy
  let h b := v.g (X.jac (M b).a) ^ L * (M b).r
  have bound' := (eventually_mem_set.mpr hg).mono bound
  obtain ⟨s, hs⟩ := wit I t F' (m*cert.C) q (by unfold spend at hq; omega) h deg
    ⟨b, (eventually_mem_set.mpr hg).mono nz⟩
    (fun a => local_cost hL hq cert hs δ bound' T hv H a (M a)) basis
  refine ⟨s, fun T₀ => ?_⟩
  obtain ⟨T, hT, R, hR⟩ := hs T₀
  exact ⟨T, hT, _, inferInstance, R, hR⟩

/-- From the reduction, jet-symbol and certificate principles to
uniform cotangent tensor supply. -/
public theorem transfer (red : ReductionPrinciple) (jets : Jets.Claim)
    (cert : TwistCertificateTheorem) : TransferTheorem := by
  intro k F I A _ _ _ _ _ _ _ _ _ _ _ X
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hi : AlgebraicIndependent k X.t :=
    OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential.mpr (by
      unfold Function.comp
      rw [← show (X.b : I → Ω[F⁄k]) = _ from funext X.hb]
      exact X.b.linearIndependent)
  obtain ⟨U, extension⟩ := red k
  obtain ⟨S, hs, h⟩ := cert X
  obtain ⟨T⟩ := QuantitativeShift.exists_test hi S
  refine ⟨T.D, fun L hL => ?_⟩
  obtain ⟨m, -, hm⟩ := h (L*2)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hm
  obtain ⟨κ, lift⟩ := jets.scalar U (m+1)
  obtain ⟨q, hq, ge⟩ : ∃ q, 2 * spend m ≤ q ∧ M ≤ L*q :=
    ⟨_, le_sup_right, le_trans le_sup_left (Nat.le_mul_of_pos_left _ hL)⟩
  obtain ⟨C⟩ := hM _ ge U κ
  -- The exception and degree bound are fixed before the source.
  refine ⟨{aeval X.t C.index.q}, m*C.C, ?_⟩
  intro G J B _ _ _ _ _ _ v hv hv' basis chart marks
  obtain ⟨E, ind, extraction⟩ := extension G
  obtain ⟨H, wit⟩ := jets.jets lift extraction chart
  exact supply_of_index hL hq C hs T hv H wit ind
    (off hi _ C.index.hq (fun i => (hv _ (T.covers (hs.pilot i))).1) hv') marks basis

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
