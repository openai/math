module
public import OAI.Analysis.Fredholm.CompactOperators

namespace OAI

/-!
# Abstract lemmas for the cut problem

Most importantly, `mass_bridge`: given suitable spectral index criteria on both sides
(primal and adjoint operators), and vanishing lemmas of Stokes/Bochner type, deduce
bijectivity on the right-hand side by adding an off-diagonal mass on the left-hand side.
Everything is phrased entirely on the same high Sobolev levels; this avoids questions of
weak adjoint boundary regularity. Also some transport lemmas.
-/

noncomputable section
public section
namespace Yamabe.TorusCap.Cigar.Kernel.BoundaryKernel
open ContinuousLinearMap Function

variable {T Z : Type}
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Complementary projections. -/
structure ProjectionIdentities (P Q : T →L[ℝ] T) : Prop where
  total x : P x + Q x = x
  pp x : P (P x) = P x

namespace ProjectionIdentities
variable {P Q : T →L[ℝ] T}

theorem pq (c : ProjectionIdentities P Q) (x : T) : P (Q x) = 0 := by
  have h := congrArg P (c.total x)
  rw [map_add, c.pp] at h
  exact add_eq_left.mp h

theorem symm (c : ProjectionIdentities P Q) : ProjectionIdentities Q P :=
  ⟨fun x => (add_comm ..).trans (c.total x), fun x => by
    have h := c.total (Q x)
    rwa [c.pq, zero_add] at h⟩

theorem qq (c : ProjectionIdentities P Q) (x : T) : Q (Q x) = Q x := c.symm.pp x
theorem qp (c : ProjectionIdentities P Q) (x : T) : Q (P x) = 0 := c.symm.pq x

theorem qadd (c : ProjectionIdentities P Q) {x y z : T} (hy : P y = y) (hz : P z = z)
    (h : Q x + y = z) : Q x = 0 ∧ y = z := by
  have h' := congrArg P h
  rw [map_add, c.pq, hy, hz, zero_add] at h'
  rw [h'] at h
  exact ⟨add_eq_right.mp h, h'⟩

theorem jump (c : ProjectionIdentities P Q) {T₀ : Type} [NormedAddCommGroup T₀] [NormedSpace ℝ T₀]
    (e : T ≃L[ℝ] T₀) : Bijective (e.toContinuousLinearMap ∘L Q - e.toContinuousLinearMap ∘L P :
        T →L[ℝ] T₀) := by
  have h : Involutive (fun x => Q x - P x) := by
    intro x
    change Q (Q x - P x) - P (Q x - P x) = x
    rw [map_sub, map_sub, c.qq, c.qp, c.pq, c.pp, sub_zero, zero_sub, sub_neg_eq_add,
      c.symm.total]
  change Bijective (fun x => e (Q x) - e (P x))
  simp only [← map_sub]
  exact e.bijective.comp h.bijective

end ProjectionIdentities

section Solve

variable {X Y X' Y' : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']

/-- Massive trick: add off-diagonal compact terms and use an injectivity hypothesis. -/
private theorem solve
    {D : X →L[ℝ] Y} {A : X' →L[ℝ] Y'} {U : X →L[ℝ] Y'} {V : X' →L[ℝ] Y}
    (hd : D.IsFredholm) (ha : A.IsFredholm)
    (hindex : D.index + A.index = 0)
    (hu : IsCompactOperator U) (hv : IsCompactOperator V)
    (hinj : ∀ x x', D x = V x' → A x' = U x → x = 0 ∧ x' = 0) (y : Y) :
    ∃ x x', D x = V x' + y := by
  let K : X × X' →L[ℝ] Y × Y' :=
    (inl ℝ Y Y' ∘L V ∘L snd ℝ X X') + (inr ℝ Y Y' ∘L U ∘L fst ℝ X X')
  have hK (x x') : K (x, x') = (V x', U x) := Prod.ext (add_zero _) (zero_add _)
  have hc : IsCompactOperator K :=
    ((hv.comp_clm (snd ℝ X X')).clm_comp (inl ℝ Y Y')).add
      ((hu.comp_clm (fst ℝ X X')).clm_comp (inr ℝ Y Y'))
  let M := D.prodMap A + -K
  have hm (x x') : M (x, x') = (D x, A x') - (V x', U x) := by
    change (D x, A x') + -K (x, x') = _
    rw [hK, sub_eq_add_neg]
  have hi : Injective M := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, x'⟩ h
    rw [hm, sub_eq_zero, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := hinj x x' h.1 h.2
    exact Prod.ext h1 h2
  have hneg : IsCompactOperator (-K : X × X' →L[ℝ] Y × Y') := hc.neg
  have hd' := hd.prodMap ha
  have hf : M.IsFredholm := hd'.add_compact hneg
  have hz : M.index = 0 :=
    (hd'.index_add_compact hneg).trans ((hd.index_prodMap ha).trans hindex)
  obtain ⟨⟨x, x'⟩, h⟩ := (hf.injective_iff_surjective hz).mp hi (y, 0)
  rw [hm, sub_eq_iff_eq_add'] at h
  exact ⟨x, x', congrArg Prod.fst h⟩

end Solve

variable {X₁ Y₁ X₂ Y₂ : Type}
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]

/-- Pair boundary-value problem with coupled test row. -/
@[expose] def bvp (D₁ : X₁ →L[ℝ] Y₁) (D₂ : X₂ →L[ℝ] Y₂)
    (tr₁ : X₁ →L[ℝ] T) (tr₂ : X₂ →L[ℝ] T) (test : T × T →L[ℝ] Z) :
    X₁ × X₂ →L[ℝ] (Y₁ × Y₂) × Z :=
  (D₁.prodMap D₂).prod (test ∘L tr₁.prodMap tr₂)

/-- Fredholmness/index comparison for any boundary test with Fredholm incoming part. -/
@[expose] def Criterion (D₁ : X₁ →L[ℝ] Y₁) (D₂ : X₂ →L[ℝ] Y₂)
    (tr₁ : X₁ →L[ℝ] T) (tr₂ : X₂ →L[ℝ] T) (Q P : T →L[ℝ] T) (k : ℤ) : Prop :=
  ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (test : T × T →L[ℝ] Z), (test ∘L Q.prod P).IsFredholm →
    (bvp D₁ D₂ tr₁ tr₂ test).IsFredholm ∧
    (bvp D₁ D₂ tr₁ tr₂ test).index = k + (test ∘L Q.prod P).index

private theorem Criterion.normalized
    [CompleteSpace T]
    {D₁ : X₁ →L[ℝ] Y₁} {D₂ : X₂ →L[ℝ] Y₂}
    {tr₁ : X₁ →L[ℝ] T} {tr₂ : X₂ →L[ℝ] T} {Q P : T →L[ℝ] T} {k : ℤ}
    (hc : Criterion D₁ D₂ tr₁ tr₂ Q P k)
    {test : T × T →L[ℝ] T}
    (ht : test ∘L Q.prod P = .id ℝ T) :
    (bvp D₁ D₂ tr₁ tr₂ test).IsFredholm ∧ (bvp D₁ D₂ tr₁ tr₂ test).index = k := by
  have h := hc test
  rw [ht, index_id, add_zero] at h
  exact h isFredholm_id

section Incoming

/-- Full spectral polarisation, including soft choice. `bh` is the tangential principal
part after order normalisation. -/
structure Polar (bh Q P : T →L[ℝ] T) : Prop where
  comps : ProjectionIdentities P Q
  neg : IsCompactOperator (((.id ℝ T : T →L[ℝ] T) + bh) ∘L Q)
  pos : IsCompactOperator (((.id ℝ T : T →L[ℝ] T) - bh) ∘L P)

theorem Polar.dual {bh Q P : T →L[ℝ] T} (w : Polar bh Q P) : Polar (-bh) P Q := by
  refine ⟨w.comps.symm, ?_, ?_⟩
  · rw [← sub_eq_add_neg]
    exact w.pos
  · rw [sub_neg_eq_add]
    exact w.neg

theorem Polar.of_compact_change
    (N U : T →L[ℝ] T) {bh Q P : T →L[ℝ] T}
    (c : ProjectionIdentities P Q)
    (dq : IsCompactOperator (Q - N : T →L[ℝ] T))
    (dp : IsCompactOperator (P - U : T →L[ℝ] T))
    (neg : IsCompactOperator (((.id ℝ T : T →L[ℝ] T) + bh) ∘L N))
    (pos : IsCompactOperator (((.id ℝ T : T →L[ℝ] T) - bh) ∘L U)) :
    Polar bh Q P := by
  have go (A X Y : T →L[ℝ] T)
      (x : IsCompactOperator (A ∘L X))
      (d : IsCompactOperator (Y - X : T →L[ℝ] T)) : IsCompactOperator (A ∘L Y) := by
    rw [← sub_add_cancel Y X, ContinuousLinearMap.comp_add]
    exact (d.clm_comp A).add x
  exact ⟨c, go _ _ _ neg dq, go _ _ _ pos dp⟩

variable {T₀ : Type}
    [NormedAddCommGroup T₀] [NormedSpace ℝ T₀]

/-- Use a transmission index theorem in different boundary coordinates. -/
theorem criterion_of_transmission
    {D₁ : X₁ →L[ℝ] Y₁} {D₂ : X₂ →L[ℝ] Y₂}
    {tr₁ : X₁ →L[ℝ] T₀} {tr₂ : X₂ →L[ℝ] T₀}
    {bh Q P : T →L[ℝ] T} {k : ℤ}
    (bh₀ : T₀ →L[ℝ] T₀)
    (e : T₀ ≃L[ℝ] T) (inter : ∀ x, e (bh₀ x) = bh (e x))
    (w : Polar bh Q P)
    (trans : ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
      (a₁ a₂ : T →L[ℝ] T₀) (test : T₀ × T₀ →L[ℝ] Z),
      IsCompactOperator (((.id ℝ T₀ : T₀ →L[ℝ] T₀) + bh₀) ∘L a₁) →
      IsCompactOperator (((.id ℝ T₀ : T₀ →L[ℝ] T₀) - bh₀) ∘L a₂) →
      (a₁ - a₂).IsFredholm → (test ∘L a₁.prod a₂).IsFredholm →
      (bvp D₁ D₂ tr₁ tr₂ test).IsFredholm ∧
      (bvp D₁ D₂ tr₁ tr₂ test).index =
        k + (test ∘L a₁.prod a₂).index - (a₁ - a₂).index) :
    Criterion D₁ D₂ (e.toContinuousLinearMap ∘L tr₁) (e.toContinuousLinearMap ∘L tr₂)
      Q P k := by
  intro Z _ _ _ test ht
  let a₁ := e.symm.toContinuousLinearMap ∘L Q
  let a₂ := e.symm.toContinuousLinearMap ∘L P
  let test₀ := test ∘L e.toContinuousLinearMap.prodMap e.toContinuousLinearMap
  have jump : Bijective (a₁ - a₂ : T →L[ℝ] T₀) := w.comps.jump e.symm
  have row : test₀ ∘L a₁.prod a₂ = test ∘L Q.prod P := by
    refine ContinuousLinearMap.ext fun x => ?_
    exact congrArg test (Prod.ext (e.apply_symm_apply (Q x)) (e.apply_symm_apply (P x)))
  let I := ContinuousLinearMap.id ℝ T
  let I₀ := ContinuousLinearMap.id ℝ T₀
  have move (A : T →L[ℝ] T) (hc : IsCompactOperator A) (A₀ : T →L[ℝ] T₀)
      (h : ∀ x, e (A₀ x) = A x) : IsCompactOperator A₀ := by
    have : A₀ = e.symm.toContinuousLinearMap ∘L A :=
      ContinuousLinearMap.ext fun x => e.injective <|
        (h x).trans (e.apply_symm_apply (A x)).symm
    rw [this]
    exact hc.clm_comp e.symm.toContinuousLinearMap
  have c₁ : IsCompactOperator ((I₀ + bh₀) ∘L a₁) := by
    apply move ((I + bh) ∘L Q) w.neg
    intro x
    change e (e.symm (Q x) + bh₀ (e.symm (Q x))) = Q x + bh (Q x)
    rw [map_add, inter, e.apply_symm_apply]
  have c₂ : IsCompactOperator ((I₀ - bh₀) ∘L a₂) := by
    apply move ((I - bh) ∘L P) w.pos
    intro x
    change e (e.symm (P x) - bh₀ (e.symm (P x))) = P x - bh (P x)
    rw [map_sub, inter, e.apply_symm_apply]
  have h := trans a₁ a₂ test₀ c₁ c₂ (isFredholm_of_bijective jump)
  rw [index_of_bijective jump, sub_zero, row] at h
  exact h ht

end Incoming

variable {X₁' Y₁' X₂' Y₂' : Type}
    [NormedAddCommGroup X₁'] [NormedSpace ℝ X₁']
    [NormedAddCommGroup Y₁'] [NormedSpace ℝ Y₁']
    [NormedAddCommGroup X₂'] [NormedSpace ℝ X₂']
    [NormedAddCommGroup Y₂'] [NormedSpace ℝ Y₂']

section Mass
variable [CompleteSpace T] [CompleteSpace X₁] [CompleteSpace X₂]
    [CompleteSpace Y₁] [CompleteSpace Y₂]
    [CompleteSpace X₁'] [CompleteSpace X₂'] [CompleteSpace Y₁'] [CompleteSpace Y₂']

/-- The right primal problem is bijective.

* Subscripts ₁ (left; exterior), ₂ (right; cigar).
* D primal, A adjoint.
* Compact operators U, V: left Sobolev inclusions.
* P, Q: complementary projections on the full trace space T. P selects primal incoming
  on right; Q on left. For adjoint this is reversed.
* row: right primal boundary condition, pins incoming data as witnessed by `i`.
* `green`: left vanishing for massive problem with complementary spectral conditions.
* `primal`, `adj`: right kernel vanishings.
-/
theorem mass_bridge
    {D₁ : X₁ →L[ℝ] Y₁} {D₂ : X₂ →L[ℝ] Y₂}
    {A₁ : X₁' →L[ℝ] Y₁'} {A₂ : X₂' →L[ℝ] Y₂'}
    {tr₁ : X₁ →L[ℝ] T} {tr₂ : X₂ →L[ℝ] T}
    {tr₁' : X₁' →L[ℝ] T} {tr₂' : X₂' →L[ℝ] T}
    {U : X₁ →L[ℝ] Y₁'} {V : X₁' →L[ℝ] Y₁}
    {P Q : T →L[ℝ] T} {k k' : ℤ}
    {row : T →L[ℝ] Z} {i : Z →L[ℝ] T}
    (criterionD : Criterion D₁ D₂ tr₁ tr₂ Q P k)
    (criterionA : Criterion A₁ A₂ tr₁' tr₂' P Q k')
    (hz : k + k' = 0)
    (hu : IsCompactOperator U) (hv : IsCompactOperator V)
    (c : ProjectionIdentities P Q)
    (pi : ∀ z, P (i z) = i z)
    (ri : ∀ z, row (i z) = z)
    (irp : ∀ t, i (row (P t)) = P t)
    (green : ∀ x y, D₁ x = V y → A₁ y = -U x →
      Q (tr₁ x) = 0 → P (tr₁' y) = 0 → x = 0 ∧ y = 0)
    (primal : ∀ x, D₂ x = 0 → row (tr₂ x) = 0 → x = 0)
    (adj : ∀ y, A₂ y = 0 → Q (tr₂' y) = 0 → y = 0) :
    Bijective (D₂.prod (row ∘L tr₂)) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    exact fun x h => primal x (congrArg Prod.fst h) (congrArg Prod.snd h)
  have ii : Injective i := LeftInverse.injective (g := row) ri
  let D := bvp D₁ D₂ tr₁ tr₂ (Q.coprod (i ∘L row))
  let A := bvp A₁ A₂ tr₁' tr₂' (P.coprod Q)
  -- complementary boundary tests ensure joint index zero
  have hd : D.IsFredholm ∧ D.index = k := by
    apply criterionD.normalized
    refine ContinuousLinearMap.ext fun t => ?_
    change Q (Q t) + i (row (P t)) = t
    rw [c.qq, irp, c.symm.total]
  have ha : A.IsFredholm ∧ A.index = k' := by
    apply criterionA.normalized
    refine ContinuousLinearMap.ext fun t => ?_
    change P (P t) + Q (Q t) = t
    rw [c.pp, c.qq, c.total]
  have index : D.index + A.index = 0 := by rw [hd.2, ha.2, hz]
  -- mass on the left
  let incl := inl ℝ (Y₁ × Y₂) T ∘L inl ℝ Y₁ Y₂
  let incl' := inl ℝ (Y₁' × Y₂') T ∘L inl ℝ Y₁' Y₂'
  let U' := incl' ∘L (-U) ∘L fst ℝ X₁ X₂
  let V' := incl ∘L V ∘L fst ℝ X₁' X₂'
  have hu' : IsCompactOperator U' := (hu.neg.comp_clm (fst ℝ X₁ X₂)).clm_comp incl'
  have hv' : IsCompactOperator V' := (hv.comp_clm (fst ℝ X₁' X₂')).clm_comp incl
  have hinj : ∀ x y, D x = V' y → A y = U' x → x = 0 ∧ y = 0 := by
    rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ hD hA
    change ((D₁ x₁, D₂ x₂), Q (tr₁ x₁) + i (row (tr₂ x₂))) = ((V y₁, 0), 0) at hD
    change ((A₁ y₁, A₂ y₂), P (tr₁' y₁) + Q (tr₂' y₂)) = ((-U x₁, 0), 0) at hA
    rw [Prod.mk.injEq, Prod.mk.injEq] at hD hA
    obtain ⟨bd, bd'⟩ := c.qadd (pi _) (map_zero P) hD.2
    obtain ⟨ba, ba'⟩ := c.symm.qadd (c.qq _) (map_zero Q) hA.2
    obtain ⟨lx, ly⟩ := green x₁ y₁ hD.1.1 hA.1.1 bd ba
    have rx := primal x₂ hD.1.2 (ii (bd'.trans (map_zero i).symm))
    have ry := adj y₂ hA.1.2 ba'
    exact ⟨Prod.ext lx rx, Prod.ext ly ry⟩
  -- solve with data supported on right primal
  rintro ⟨y, z⟩
  obtain ⟨⟨x₁, x₂⟩, w, h⟩ := solve hd.1 ha.1 index hu' hv' hinj ((0, y), i z)
  change ((D₁ x₁, D₂ x₂), Q (tr₁ x₁) + i (row (tr₂ x₂))) =
    ((V w.1 + 0, 0 + y), 0 + i z) at h
  rw [zero_add, zero_add, Prod.mk.injEq, Prod.mk.injEq] at h
  have h' := (c.qadd (pi _) (pi _) h.2).2
  exact ⟨x₂, Prod.ext h.1.2 (ii h')⟩

end Mass

section Repack

variable {H : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Intertwining from induced problem on fields to Dirac problem. -/
@[expose] def IntertwinesOperatorAndTrace
    (d : X₁ →L[ℝ] Y₁) (s : X₁ →L[ℝ] H)
    (D : X₁' →L[ℝ] Y₁') (tr : X₁' →L[ℝ] T)
    (h : T →L[ℝ] H) : Prop :=
  ∃ (u : X₁ →L[ℝ] X₁') (v : Y₁ →L[ℝ] Y₁'),
    Bijective u ∧ Bijective v ∧
    (∀ x, D (u x) = v (d x)) ∧
    (∀ x, h (tr (u x)) = s x)

variable
    {d₁ : X₁ →L[ℝ] Y₁} {d₂ : X₂ →L[ℝ] Y₂}
    {s₁ : X₁ →L[ℝ] H} {s₂ : X₂ →L[ℝ] H}
    {D₁ : X₁' →L[ℝ] Y₁'} {D₂ : X₂' →L[ℝ] Y₂'}
    {tr₁ : X₁' →L[ℝ] T} {tr₂ : X₂' →L[ℝ] T}
    {h : T →L[ℝ] H}

theorem IntertwinesOperatorAndTrace.bijective
    (pk : IntertwinesOperatorAndTrace d₁ s₁ D₁ tr₁ h)
    {r : H →L[ℝ] Z}
    (hb : Bijective (D₁.prod ((r ∘L h) ∘L tr₁))) :
    Bijective (d₁.prod (r ∘L s₁)) := by
  obtain ⟨u, v, hu, hv, hd, hs⟩ := pk
  have he : (D₁.prod ((r ∘L h) ∘L tr₁)) ∘ u =
      Prod.map v id ∘ (d₁.prod (r ∘L s₁)) := by
    funext x
    exact Prod.ext (hd x) (congrArg r (hs x))
  apply ((hv.prodMap bijective_id).of_comp_iff' _).mp
  rw [← he]
  exact hb.comp hu

theorem IntertwinesOperatorAndTrace.fredholm
    (pk₁ : IntertwinesOperatorAndTrace d₁ s₁ D₁ tr₁ h)
    (pk₂ : IntertwinesOperatorAndTrace d₂ s₂ D₂ tr₂ h)
    {r : H × H →L[ℝ] Z}
    (hf : (bvp D₁ D₂ tr₁ tr₂ (r ∘L h.prodMap h)).IsFredholm) :
    (bvp d₁ d₂ s₁ s₂ r).IsFredholm := by
  obtain ⟨u₁, v₁, hu₁, hv₁, hd₁, hs₁⟩ := pk₁
  obtain ⟨u₂, v₂, hu₂, hv₂, hd₂, hs₂⟩ := pk₂
  let u := u₁.prodMap u₂
  let v := (v₁.prodMap v₂).prodMap (.id ℝ Z)
  have hu : Bijective u := hu₁.prodMap hu₂
  have hv : Bijective v := (hv₁.prodMap hv₂).prodMap bijective_id
  have he : (bvp D₁ D₂ tr₁ tr₂ (r ∘L h.prodMap h)) ∘L u =
      v ∘L (bvp d₁ d₂ s₁ s₂ r) := by
    refine ContinuousLinearMap.ext fun x => ?_
    exact Prod.ext (Prod.ext (hd₁ x.1) (hd₂ x.2))
      (congrArg r (Prod.ext (hs₁ x.1) (hs₂ x.2)))
  apply (isFredholm_of_bijective hv).of_comp_left
  rw [← he]
  exact hf.comp (isFredholm_of_bijective hu)

end Repack

section Tangential
variable {IL IR H : Type}
    [NormedAddCommGroup IL] [NormedSpace ℝ IL]
    [NormedAddCommGroup IR] [NormedSpace ℝ IR]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Pass the Fredholm property of a tangential test from a parametrization of incoming
tangential data to precomposition by full spectral projections. Incoming tangential data
must lift, and span everything up to compacts. -/
theorem fredholm_incoming [CompleteSpace T]
    (P Q : T →L[ℝ] T) (c : ProjectionIdentities P Q)
    (h : T →L[ℝ] H) (r : H × H →L[ℝ] Z)
    (left : IL →L[ℝ] H) (right : IR →L[ℝ] H)
    (hr : (r ∘L left.prodMap right).IsFredholm)
    (iL : IL →L[ℝ] T) (iR : IR →L[ℝ] T)
    (hL : ∀ x, h (iL x) = left x)
    (hR : ∀ x, h (iR x) = right x)
    (qL : ∀ x, Q (iL x) = iL x)
    (pR : ∀ x, P (iR x) = iR x)
    (gL : T →L[ℝ] IL) (gR : T →L[ℝ] IR)
    (soft : T →L[ℝ] T) (hc : IsCompactOperator soft)
    (total : ∀ x, iL (gL x) + iR (gR x) + soft x = x) :
    ((r ∘L h.prodMap h) ∘L Q.prod P).IsFredholm := by
  let j := iL.coprod iR
  let g := gL.prod gR
  have he : ((r ∘L h.prodMap h) ∘L Q.prod P) ∘L j = r ∘L left.prodMap right := by
    refine ContinuousLinearMap.ext fun x => ?_
    change r (h (Q (iL x.1 + iR x.2)), h (P (iL x.1 + iR x.2))) = r (left x.1, right x.2)
    rw [← qL, ← pR, map_add Q, map_add P, c.pp, c.qq, c.pq, c.qp, add_zero,
      zero_add, qL, pR, hL, hR]
  rw [← he] at hr
  have hjg : (j ∘L g).IsFredholm := by
    have hminus : j ∘L g = (.id ℝ T : T →L[ℝ] T) + -soft := by
      refine ContinuousLinearMap.ext fun x => ?_
      exact (eq_sub_iff_add_eq.mpr (total x)).trans (sub_eq_add_neg ..)
    rw [hminus]
    exact isFredholm_id.add_compact (show IsCompactOperator (-soft : T →L[ℝ] T) from hc.neg)
  have hj : j.IsFredholm :=
    ⟨finiteDimensional_ker_right_of_comp hr.ker_finiteDimensional, finiteDimensional_cok_left_of_comp hjg.cok_finiteDimensional⟩
  exact hj.of_comp_right hr

end Tangential

end Yamabe.TorusCap.Cigar.Kernel.BoundaryKernel

end

end

end OAI
