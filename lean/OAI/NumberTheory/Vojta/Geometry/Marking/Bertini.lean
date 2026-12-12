module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
public import OAI.NumberTheory.Transcendence.Geo.Point.Basic
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
public import OAI.NumberTheory.Transcendence.Geo.Proj.Bertini
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line

/-!
# Generic smoothness and Bertini in characteristic zero

SNC at a point over the generic point upgrades to relative SNC there.
Consequently a basepoint-free system on a smooth variety (or smooth
with SNC boundary) has smooth (resp. transverse) general member:
apply the generic SNC result on the product with the parameter space,
appending the universal incidence divisor as last label. The Bertini code
builds closely on `Transcendence.Geo.Proj.Bertini`. In contrast to the
Bertini there, we have characteristic zero and thus generic smoothness,
but critically need to allow systems not separating tangent vectors
(we'll use sections pulled back from the base).
-/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry Scheme.Hom Scheme.IdealSheafData
open IsLocalRing

namespace OAI.NumberTheory.Vojta.Geometry.Mark

variable {k : Type} [Field k] {X S : Scheme.{0}} {ι : Type}

theorem generic_sncAt [CharZero k] (s : S ⟶ Sp k) [AlgebraicGeometry.IsIntegral S]
    [LocallyOfFiniteType s] {f : X ⟶ S} [LocallyOfFiniteType f]
    {E : ι → X.IdealSheafData} {x : X} (hx : f x = genericPoint S)
    (h : (f ≫ s).SNCAt x E) : f.SNCAt x E := by
  have : IsField (S.Os (f x)) := by rw [hx]; exact Field.toIsField S.functionField
  let := this.toField
  let := (s.pt (S.ptOs (f x))).toRingHom.toAlgebra
  have := charZero_of_injective_algebraMap (algebraMap k (S.Os (f x))).injective
  obtain ⟨z, hz, ez⟩ := h.coord
  have := hz.smoothAt.isRegularLocalRing
  have := LocallyOfFiniteType.isLocallyNoetherian s
  have hp := f.fpAt x
  refine ⟨h.finite, h.fgAt, z, ⟨hp, ?_⟩, ez⟩
  let w (i) : maximalIdeal (X.Os x) := ⟨z i, (mem_support_iff_stalk_le _).mp i.2 (by
    rw [ez]
    exact Ideal.subset_span rfl)⟩
  have ft := hp.essFiniteType
  refine (RingHom.formalCoord_iff_jet (.of_regular ft) ft ?_ w).mpr
    (hz.linearIndependent_jet w)
  exact .of_perfectField
    (ft.comp (RingHom.FiniteType.of_surjective _ residue_surjective).essFiniteType)

end OAI.NumberTheory.Vojta.Geometry.Mark

open OAI.NumberTheory.Transcendence Filter

namespace AlgebraicGeometry.Scheme.Hom

variable {K : Type} [Field K] {X : Scheme.{0}} {f : X ⟶ Sp K}
  {ι κ : Type} [Fintype ι] {D : κ → X.IdealSheafData}

open KaehlerDifferential in
private theorem linear_coord {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {z : ι → A} (hz : (algebraMap R A).FormalCoord z)
    (b : R) (s : ι → R) (hs : ∃ i, IsUnit (s i)) :
    (algebraMap R A).FormalCoord (fun _ : Unit =>
      algebraMap R A b + ∑ i, z i * algebraMap R A (s i)) := by
  classical
  rw [RingHom.formalCoord_iff]
  obtain ⟨j, hj⟩ := hs
  obtain ⟨a, ha⟩ := hj.map (algebraMap R A)
  obtain ⟨l, hl⟩ := hz.exists_linearMap (M := Unit →₀ A)
    (fun i => if i = j then (a⁻¹ : Aˣ).val • Finsupp.single () 1 else 0)
  refine ⟨(RingHom.formalCoord_iff.mp hz).1, l, fun _ => ?_⟩
  simp only [map_add, map_sum, Derivation.map_algebraMap, zero_add,
    Derivation.leibniz, smul_zero, map_smul, hl]
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left rfl, ← ha, smul_smul]
    simp
  · intro i _ hij; simp [hij]
  · simp

variable [CharZero K] {L : X.Line} {b : X.Raw} {s : ι → X.Raw} {v : Set X}

/-- On X × Spec R, consider the incidence condition, with coefficients
forming coordinates on Spec R. After restricting to the good open
in X, the augmented family is SNC over a dense open in Spec R. -/
private theorem incidence {R : Type} [CommRing R]
    [AlgebraicGeometry.IsNoetherian (Sp R)] [AlgebraicGeometry.IsIntegral (Sp R)]
    {U : Scheme.{0}} {q : U ⟶ X} {r : U ⟶ Sp R} {g : Sp R ⟶ Sp K}
    [QuasiCompact r] [LocallyOfFiniteType r] [LocallyOfFiniteType g]
    (sq : IsPullback q r f g) (a : ι → R)
    (hc : ∀ p, g.Coord p (fun i => Sp.raw (a i) p))
    (hv : IsOpen v) (h : ∀ x ∈ v, f.SNCAt x D)
    (hb : L.Reg b) (hs : ∀ i, L.Reg (s i))
    (hj : ∀ x ∈ v, ∃ i, IsUnit (s i x)) :
    ∃ J : U.IdealSheafData,
      (∀ y, J.stalk y = Ideal.span {(q.rawMap b + ∑ i, r.spCoord (a i) * q.rawMap (s i)) y}) ∧
      ∀ᶠ p in nhds (genericPoint (Sp R)), ∀ y, r y = p → q y ∈ v →
        r.SNCAt y (Option.elim · J (fun i => (D i).comap q)) := by
  let t := q.rawMap b + ∑ i, r.spCoord (a i) * q.rawMap (s i)
  have reg : (q.lineMap L).Reg t :=
    (hb.pull q).add (r.reg_sum_spCoord (fun i => (hs i).pull q) a)
  obtain ⟨J, hJ⟩ := exists_ideal_line reg
  refine ⟨J, hJ, Incidence.eventually_generic r (q.continuous.isOpen_preimage v hv)
    isOpen_sncAt (fun z _ => genericPoint_specializes z) ?_⟩
  intro y hy hv
  -- At a point over the generic point, it suffices to check SNC over K,
  -- again with incidence divisor as extra label.
  apply OAI.NumberTheory.Vojta.Geometry.Mark.generic_sncAt g hy
  rw [← sq.w]
  have hq : q.SNCAt y (fun _ : Unit => J) := by
    refine .of_coord (z := fun _ : Unit => t y) (fun _ => (fg_line reg hJ).fgAt y)
      ?_ Subtype.val_injective (fun _ => hJ y)
    have hc' := (hc (r y)).baseChange sq.flip
    refine ⟨hc'.fpAt, ?_⟩
    let := (q.mapOs y).toAlgebra
    simp only [t, Pi.add_apply, Finset.sum_apply, Pi.mul_apply]
    exact linear_coord (R := X.Os _) hc'.formal (b _) (fun i => s i _) (hj _ hv)
  let e : Option κ ≃ κ ⊕ Unit := Equiv.optionEquivSumPUnit κ
  convert (hq.comp (h _ hv)).restrict e.injective using 1
  funext i
  cases i <;> rfl

open MvPolynomial in
theorem bertiniOnCharZero [QuasiCompact f] [LocallyOfFiniteType f]
    (hv : IsOpen v) (h : ∀ x ∈ v, f.SNCAt x D)
    (hb : L.Reg b) (hs : ∀ i, L.Reg (s i))
    (hj : ∀ x ∈ v, ∃ i, IsUnit (s i x)) :
    ∀ᶠ c in generalCoefficients ι K,
      ∃ I : X.IdealSheafData, (∀ x, I.stalk x = Ideal.span
        {(b + ∑ i, f.spCoord (c i) * s i) x}) ∧
        ∀ x ∈ v, f.SNCAt x (Option.elim · I D) := by
  let g := Sp.map (C : K →+* MvPolynomial ι K)
  let q := pullback.fst f g
  let r := pullback.snd f g
  have sq : IsPullback q r f g := .of_hasPullback ..
  have : Smooth g := smooth_iff_forall_smoothAt.mpr fun x =>
    (Sp.chart_mvPolynomial x).coord.smoothAt
  obtain ⟨J, hJ, hgood⟩ := incidence sq MvPolynomial.X
    (fun p => (Sp.chart_mvPolynomial p).coord) hv h hb hs hj
  filter_upwards [(tendsto_eval_support _).eventually hgood] with c hc
  -- Pull back at the parameter value c.
  have ec : (eval c).comp C = RingHom.id _ := RingHom.ext fun _ => eval_C _
  have ht : Sp.map (eval c) ≫ g = 𝟙 _ := by rw [← Sp.map_comp, ec, Sp.map_id]
  obtain ⟨j, hj, hr⟩ := sq.exists_lift (𝟙 X) (f ≫ Sp.map (eval c)) (by simp [ht])
  have cart : IsPullback j f r (Sp.map (eval c)) :=
    .of_right (by rw [hj, ht]; exact .id_horiz _) hr sq
  refine ⟨J.comap j, fun x => ?_, fun x hx => ?_⟩
  · rw [stalk_comap, hJ, Ideal.map_span, Set.image_singleton, ← rawMap_apply]
    have eq (z) : j.rawMap (q.rawMap z) = z := by
      rw [← RingHom.comp_apply, ← comp_rawMap, hj, id_rawMap, RingHom.id_apply]
    simp only [map_add, map_sum, map_mul, eq, ← comp_spCoord, hr, spCoord_comp_map, eval_X]
  · have := (hc (j x)
      (by rw [← comp_apply, hr]; exact congrArg (Sp.map (eval c)) (Subsingleton.elim ..))
      (by rw [← comp_apply, hj]; exact hx)).baseChange cart
    convert this using 1
    funext i
    obtain _ | i := i
    · rfl
    · simp [← comap_comp, hj]

theorem SNC.bertiniCharZero [QuasiCompact f] (h : f.SNC D)
    (hb : L.Reg b) (hs : ∀ i, L.Reg (s i))
    (hj : ∀ x, ∃ i, IsUnit (s i x)) :
    ∀ᶠ c in generalCoefficients ι K,
      ∃ I : X.IdealSheafData, (∀ x, I.stalk x = Ideal.span
        {(b + ∑ i, f.spCoord (c i) * s i) x}) ∧
        f.SNC (Option.elim · I D) := by
  have := h.smooth
  have := h.finite
  simpa only [snc_iff, Set.mem_univ, forall_true_left] using
    bertiniOnCharZero isOpen_univ (fun x _ => h.sncAt x) hb hs (fun x _ => hj x)

end AlgebraicGeometry.Scheme.Hom
