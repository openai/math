module

public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.ArcTransfer
public import OAI.NumberTheory.Vojta.Geometry.Arc.LogCanonicalTensors
import OAI.NumberTheory.Vojta.Geometry.LineBundle.RationalFunctions
import OAI.NumberTheory.Vojta.Geometry.Birational.PoleCriterion
import OAI.NumberTheory.Vojta.Geometry.DenseOpen.TangentBasis
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionFieldExtension
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Arcs on SNC pairs: application of the function-field lemma

This file realizes `ArcGoal` by applying `Arc.Claim`. It is the geometric
interface from the arc criterion to log canonical effectivity.

In `ArcGoal`, `H` is big. `K` is to be the log canonical, `σ` the boundary.
The statement only needs their description in étale local coordinates
`z` (with `σ` given locally by their product up to units), and corresponding
dlog frames `e`. The condition on `K` says that in the generic trivialization
with generator `c`, a determinant of a local dlog frame (written in the
fixed reference basis `b`) is a regular local generator.
`P` is a polynomial on copies of the tangent space (coordinates dual to
`b`). It is twisted by `H^(-N)`, so the local regularity condition in a dlog
frame uses the denominator `(H.coeff y)^N`.

* `Place Y` indexes places: by properness we include all valuation rings of
  the function field over the base; the "good" places include
  the codimension-one valuations.
* `coords` picks homogeneous coordinates from an ample power with the
  properties required by `Arc.Claim`. Use the big criterion to include as
  ratios finitely many field generators; also include a subfamily cutting
  out the boundary, by ampleness. Then the local boundary equation given
  by ratio of pivot coordinates matches the product of local coordinates
  up to units (`eqn`), giving the right integrality bounds.
* By `Polar`, polarize to a nonzero multilinear tensor preserving the
  bound. Also form tangent frames of derivations: dlog duals acting
  integrally on local functions by étaleness. Hence at good places
  they act integrally on the valuation ring, as required.
* After applying the arc lemma, `conclude`: let `D` be local determinant
  (`b.det e`). Determinants for tangent frames use `D⁻¹`; the output gives
  `m,C` such that `(D^(-a) / H.coeff)^m * C` is integral at good places. Then
  `(c^a)^m * C` is a rational section of `(K^a / H)^m`, regular at these
  places. Thus this bundle is effective by Hartogs.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence.LineBundle

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.ArcBridge

variable {k : Type} [Field k] {Y : Scheme.{0}} [IsIntegral Y]
variable (π : Y ⟶ Sp k)

/-- Include valuation rings with center, in a form that also includes an
explicit place for each codimension-one stalk. -/
structure Place (Y : Scheme.{0}) [IsIntegral Y] where
  y : Y
  O : ValuationSubring Y.Fn
  includesLocal : Y.fnLocal y ≤ O.toSubring

def Good (v : Place Y) : Prop := Y.fnLocal v.y = v.O.toSubring

lemma mem_of_good {v : Place Y} (h : Good v) (x : Y.Fn) :
    x ∈ v.O ↔ x ∈ Y.fnLocal v.y := by rw [h]; rfl

local instance (y : Y) : IsDomain (Y.Os y) :=
  inferInstanceAs (IsDomain (Y.presheaf.stalk y))

lemma valuation_place (y : Y) [ValuationRing (Y.Os y)] :
    ∃ v : Place Y, Good v ∧ y = v.y :=
  ⟨⟨y, ⟨Y.fnLocal y, fun x => ValuationRing.isInteger_or_isInteger (Y.Os y) x⟩, le_rfl⟩, rfl, rfl⟩

lemma cover_places [IsProper π] (O : ValuationSubring Y.Fn) (h : ∀ a, π.spFn a ∈ O) :
    ∃ v : Place Y, v.O = O := by
  obtain ⟨z, hz⟩ := π.extends_ptFn O h
  have heq : (algebraMap O Y.Fn).comp z.evalOs = Y.toFn z.support := by
    apply Y.ptOs_map_injective
    rw [← Scheme.pt.map_map, z.ptOs_map_evalOs, hz, Y.map_toFn]
  refine ⟨⟨z.support, O, ?_⟩, rfl⟩
  rintro _ ⟨a, rfl⟩
  rw [← heq]
  exact (z.evalOs a).property

lemma big_local [CompactSpace Y] [QuasiSeparatedSpace Y] {H : Y.Line}
    (h : Big H) {A : Set Y.Fn} (hA : A.Finite) :
    ∃ (n : ℕ) (c : Y.Fn), 0 < n ∧ c ≠ 0 ∧ ∀ v : Place Y,
      H.coeff v.y ^ n * c ∈ v.O ∧ ∀ f ∈ A, H.coeff v.y ^ n * c * f ∈ v.O := by
  obtain ⟨n, ⟨s, hs, hne, ht⟩, hn⟩ :=
    ((h.eventually_ratios 1 hA).and (Filter.eventually_gt_atTop 0)).exists
  rw [mul_one] at hs ht
  refine ⟨n, Y.atGen s, hn, hne, fun v => ?_⟩
  rw [← coeff_pow]
  refine ⟨v.includesLocal (hs v.y).regular, fun f hf => ?_⟩
  obtain ⟨t, ht, he⟩ := ht f hf
  rw [mul_assoc, mul_comm (Y.atGen s), ← he]
  exact v.includesLocal (ht v.y).regular

lemma ratio_eq {L : Y.Line} {s t : Y.Raw} {y : Y} (hs : L.RegAt y s) (ht : L.RegAt y t) :
    Y.atGen s / Y.atGen t = Y.toFn y (s y) / Y.toFn y (t y) := by
  rw [hs.toFn, ht.toFn, mul_div_mul_left _ _ (L.coeff_ne_zero y)]

lemma ratio_mem {L : Y.Line} {s t : Y.Raw} {y : Y} (hs : L.RegAt y s) (ht : L.RegAt y t)
    (hu : IsUnit (t y)) : Y.atGen s / Y.atGen t ∈ Y.fnLocal y := by
  rw [ratio_eq hs ht, div_eq_mul_inv]
  exact mul_mem (Y.toFn_mem ..) (Y.toFn_inv_mem hu)

lemma coords [IsProjective π] {B : Y.Line} {σ : Y.Raw}
    (hσ : B.Reg σ) (hne : Y.atGen σ ≠ 0) :
    letI := π.spFn.toAlgebra
    ∃ (ι : Type) (_ : Finite ι) (x : ι → Y.Fn) (i₀ : ι) (D : Set ι) (p q : Y → ι),
      x i₀ = 1 ∧ IntermediateField.adjoin k (Set.range x) = ⊤ ∧
      (∀ y, x (p y) ≠ 0) ∧ (∀ y i, x i / x (p y) ∈ Y.fnLocal y) ∧
      (∀ y, q y ∈ D) ∧ (∀ y, x (q y) ≠ 0) ∧
      (∀ y, ∀ i ∈ D, x i / x (q y) ∈ Y.fnLocal y) ∧
      (∀ y, ∃ u : (Y.Os y)ˣ, x (q y) / x (p y) = Y.toFn y (σ y * u.val)) := by
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  let := π.spFn.toAlgebra
  have := π.essFiniteType_spFn
  obtain ⟨S, hS⟩ : (⊤ : IntermediateField k Y.Fn).FG := IntermediateField.fg_top ..
  obtain ⟨L, ha⟩ := IsProjective.exists_isAmple π
  obtain ⟨n, ⟨ha₁, ha₂⟩, s₀, hs₀, h₀, hs⟩ :=
    ((ha.eventually_globallyGenerated.and (ha.eventually_globallyGenerated_mul B⁻¹)).and
      (ha.big.eventually_ratios 1 S.finite_toSet)).exists
  rw [mul_one] at hs₀ hs
  choose s hs es using fun f : ↥S => hs f.val f.property
  obtain ⟨I, _, a, ha⟩ := ha₁.exists_generates
  obtain ⟨J, _, b, hb⟩ := ha₂.exists_generates
  choose p hp using ha.exists_isUnit
  choose q hq using hb.exists_isUnit
  let ι := Option (↥S ⊕ (I ⊕ J))
  let l : I → ι := fun i => some (.inr (.inl i))
  let r : J → ι := fun j => some (.inr (.inr j))
  let v : ι → Y.Raw := fun i => i.elim s₀ (Sum.elim s (Sum.elim a (fun j => b j * σ)))
  have hv : ∀ i, (L ^ n).Reg (v i) := by
    rintro (_ | (f | (i | j)))
    · exact hs₀
    · exact hs f
    · exact ha.reg i
    · change (L ^ n).Reg (b j * σ)
      simpa using (hb.reg j).mul hσ
  let x := fun i => Y.atGen (v i) / Y.atGen s₀
  have ex (i j) : x i / x j = Y.atGen (v i) / Y.atGen (v j) :=
    div_div_div_cancel_right₀ h₀ _ _
  refine ⟨ι, inferInstance, x, none, Set.range r, fun y => l (p y), fun y => r (q y),
    div_self h₀, ?_, ?_, ?_, fun _ => Set.mem_range_self _, ?_, ?_, ?_⟩
  · apply top_unique
    rw [← hS]
    refine IntermediateField.adjoin.mono _ _ _ ?_
    intro f hf
    refine ⟨some (.inl ⟨f, hf⟩), ?_⟩
    exact (div_eq_iff h₀).mpr (es ⟨f, hf⟩)
  · exact fun y => div_ne_zero ((ha.reg _ y).atGen_ne_zero (hp y)) h₀
  · intro y i
    rw [ex]
    exact ratio_mem (hv i y) (hv _ y) (hp y)
  · intro y
    apply div_ne_zero _ h₀
    change Y.atGen (b _ * σ) ≠ 0
    rw [map_mul]
    exact mul_ne_zero ((hb.reg _ y).atGen_ne_zero (hq y)) hne
  · rintro y _ ⟨j, rfl⟩
    rw [ex]
    change Y.atGen (b j * σ) / Y.atGen (b (q y) * σ) ∈ _
    rw [map_mul, map_mul, mul_div_mul_right _ _ hne]
    exact ratio_mem (hb.reg j y) (hb.reg _ y) (hq y)
  · intro y
    refine ⟨(hq y).unit * (hp y).unit⁻¹, ?_⟩
    rw [ex, ratio_eq (hv _ y) (hv _ y)]
    change Y.toFn y (b (q y) y * σ y) / Y.toFn y (a (p y) y) = _
    rw [div_eq_iff ((hp y).map _).ne_zero, ← map_mul]
    congr 1
    rw [Units.val_mul, mul_assoc, mul_assoc, show (↑(hp y).unit⁻¹ : Y.Os y) * a (p y) y = 1
      from (hp y).unit.inv_mul, mul_one]
    exact mul_comm _ _

lemma conclude [Smooth π] (K H : Y.Line) (a : ℕ) (c : Y.Fn) (hc : c ≠ 0)
    (D : Y → Y.Fn) (hn : ∀ y, D y ≠ 0) (hD : ∀ y, K.Regular y (c * D y))
    (h : ∃ (m : ℕ) (C : Y.Fn), 0 < m ∧ C ≠ 0 ∧ ∀ v : Place Y, Good v →
      ((D v.y)⁻¹ ^ a / H.coeff v.y) ^ m * C ∈ v.O) :
    QEff (K ^ a / H) := by
  obtain ⟨m, C, hm, hC, h⟩ := h
  refine ⟨m, hm, (eff_iff_dvr π).mpr
    ⟨(c ^ a) ^ m * C, mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hc)) hC, ?_⟩⟩
  intro y _
  obtain ⟨v, hv, rfl⟩ := valuation_place y
  have hy := mul_mem (pow_mem (pow_mem (hD v.y) a) m) ((mem_of_good hv _).mp (h v hv))
  rw [← mul_assoc, ← mul_pow, ← mul_div_assoc, ← mul_pow, mul_assoc, mul_assoc,
    mul_inv_cancel₀ (hn v.y), mul_one, mul_pow, mul_div_right_comm, mul_pow, mul_assoc] at hy
  rw [Regular, coeff_pow, coeff_div, coeff_pow]
  exact hy

lemma inv_coord (v : Place Y) {n : ℕ} (z : Fin n → Y.Os v.y) {p q : Y.Fn}
    (e : ∃ u : (Y.Os v.y)ˣ, q / p = Y.toFn v.y ((∏ j, z j) * u.val))
    (hp : p ≠ 0) (hq : q ≠ 0) (i : Fin n) (h : p / q ∈ v.O) :
    (Y.toFn v.y (z i))⁻¹ ∈ v.O := by
  obtain ⟨u, e⟩ := e
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_assoc, map_mul] at e
  rw [inv_eq_of_mul_eq_one_right (show Y.toFn v.y (z i) * (_ * (p / q)) = 1 by
      rw [← mul_assoc, ← e, ← inv_div, inv_mul_cancel₀ (div_ne_zero hp hq)])]
  exact mul_mem (v.includesLocal (Y.toFn_mem ..)) h

public theorem _root_.OAI.NumberTheory.Vojta.Geometry.DenseOpen.arc (arc : Arc.Claim) : ArcGoal := by
  intro k _ _ Y _ π _ _ K B H σ hσ hH
  let := π.spFn.toAlgebra
  intro n b c hc Slots _ P N a hP hdeg h
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  have := charZero_of_injective_algebraMap (algebraMap k Y.Fn).injective

  choose z e het hz hass he hdet hcost using h
  have preserves (y : Y) (i : Fin n) (f : Y.Fn) (hf : f ∈ Y.fnLocal y) :
      Tangent.dual (e y) i f ∈ Y.fnLocal y := by
    let := (π.spOs y).toAlgebra
    have : IsScalarTower k (Y.Os y) Y.Fn :=
      .of_algebraMap_eq fun t => (π.toFn_spOs y t).symm
    exact @Tangent.dual_preserves k Y.Fn _ _ _ _ _ _ (e y) _ _ _ _ this (z y) (het y) (he y) i f hf

  have hne : Y.atGen σ ≠ 0 :=
    (hass (genericPoint Y)).ne_zero_iff.mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ => hz _ i)
  obtain ⟨ι, _, x, i₀, D, p, q, h₀, hgen, hp, hxp, hqD, hq, hxq, hpq⟩ := coords π hσ hne
  have eqn (y : Y) : ∃ u : (Y.Os y)ˣ,
      x (q y) / x (p y) = Y.toFn y ((∏ i, z y i) * u.val) := by
    obtain ⟨u, hu⟩ := hpq y
    obtain ⟨w, hw⟩ := (hass y).symm
    exact ⟨w * u, by rw [Units.val_mul, ← mul_assoc, hw, ← hu]⟩

  obtain ⟨d, hd, t, ht, hcost'⟩ := Tangent.exists_tensor b hP
  let S : Arc.Data k Y.Fn ι (Place Y) :=
    { x := x, one := i₀, x_one := h₀, gen := hgen, B := D
      good := Good, O := Place.O
      base_mem := fun v a => v.includesLocal (π.spFn_mem _ a)
      cover := cover_places π
      p := fun v => p v.y
      xp_ne := fun v => hp v.y
      xp_pivot := fun v i => v.includesLocal (hxp _ i)
      q := fun v => q v.y
      q_mem := fun v => hqD v.y
      xq_ne := fun v => hq v.y
      xq_pivot := fun v i hi => v.includesLocal (hxq _ i hi)
      r := n
      e := fun v => Tangent.dual (e v.y)
      y := fun v i => Y.toFn v.y (z v.y i)
      y_ne := fun v i => (map_ne_zero_iff _ (Y.toFn_injective _)).mpr (hz _ i)
      y_mem := fun v _ => v.includesLocal (Y.toFn_mem ..)
      y_inv_mem := fun v => inv_coord v _ (eqn _) (hp _) (hq _)
      dlog_y := fun v => Tangent.dual_log (he v.y)
      good_mem := fun v hv i f hf =>
        v.includesLocal (preserves v.y i f ((mem_of_good hv _).mp hf))
      good_boundary := by
        intro v _ i
        obtain ⟨u, hu⟩ := eqn v.y
        rw [hu, map_mul, map_prod]
        exact v.includesLocal (Tangent.dual_log_prod (he v.y) _ i (preserves _ i)
          (Y.toFn_mem ..) (Y.toFn_inv_mem u.isUnit))
      h := fun v => H.coeff v.y
      h_ne := fun _ => H.coeff_ne_zero _
      big := big_local hH
      d := d, t := t, t_ne := ht, N := N
      t_cost := fun v i => v.includesLocal (hcost' (e v.y) _ _ (hcost v.y) i) }

  rw [Nat.mul_comm] at hdeg
  obtain ⟨m, C, hm, hC, r⟩ := arc S a (hd.trans_lt hdeg) (Tangent.dual b)
  refine conclude π _ _ _ c hc (fun y => b.det (e y))
    (fun y => (b.isUnit_det _).ne_zero) ?_ ⟨m, C, hm, hC, ?_⟩
  · intro y
    obtain ⟨s, hs, _, heq⟩ := hdet y
    rw [← heq]
    exact hs.regular
  · intro v hv
    rw [← Tangent.dual_det]
    exact r v hv

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.ArcBridge
