module

import Mathlib.LinearAlgebra.Dual.Lemmas

public import OAI.NumberTheory.Transcendence.Geo.Proj.Slice
public import OAI.NumberTheory.Transcendence.Geo.Proj.Separates

/-!
# Bertini incidence estimate

At a point over the parameter space, failure of transversality gives
many independent vanishing coordinates. These are
* coordinates cutting out the active boundary divisors,
* the total section,
* partial derivatives of the section along coordinates on the stratum.

The latter two groups form part of a coordinate chart relative to
the original scheme, because they are affine-linear equations in the
parameters whose linear parts have full rank by first-jet separation.
-/

public section
noncomputable section

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry.Scheme.Hom

variable {X S U P : Scheme.{0}} {f : X ⟶ S} {g : P ⟶ S}
  {q : U ⟶ X} {r : U ⟶ P}
  {K : Type} [Field K] {ι κ : Type} [Fintype ι]

theorem SmoothAt.coord_of_tangent_indep (x : X.pt K) (h : f.SmoothAt x.support)
    (z : ι → X.Os x.support)
    (hz : ∀ c : ι → K, (∀ v : f.Tangent x, ∑ i, c i * v (z i) = 0) → c = 0) :
    f.Coord x.support z := by
  classical
  rw [coord_iff_surjective_tangentEval x h, ← LinearMap.dualMap_injective_iff,
    ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro d hd
  obtain ⟨c, rfl⟩ := (dotProductEquiv K ι).surjective d
  rw [hz c, map_zero]
  exact fun v => DFunLike.congr_fun hd v

namespace Incidence

private def lin (q : U ⟶ X) {y : U} (c : ι → U.Os y)
    (b : X.Os (q y)) (s : ι → X.Os (q y)) : U.Os y :=
  q.mapOs y b + ∑ i, c i * q.mapOs y (s i)

private theorem coord_lin (y : U.pt K) {c : ι → U.Os y.support} [Fintype κ]
    (hc : q.Coord y.support c)
    (b : κ → X.Os (q y.support)) (s : κ → ι → X.Os (q y.support))
    (hs : ∀ d : κ → K, (∀ i, ∑ j, d j * (q.pt y).evalOs (s j i) = 0) → d = 0) :
    q.Coord y.support (fun j => lin q c (b j) (s j)) := by
  classical
  refine hc.smoothAt.coord_of_tangent_indep y _ fun d hd => hs d fun i => ?_
  obtain ⟨v, hv⟩ := hc.surjective_tangentEval (fun k => if k = i then 1 else 0)
  have hv' (k) : v (c k) = if k = i then 1 else 0 := congrFun hv k
  simpa [lin, RingHom.Tangent.leibniz, hv', mul_ite, Scheme.pt.evalOs_pt] using! hd v

private def toTangent (x : X.pt K)
    (D : (f.mapOs x.support).Tangent (RingHom.id _)) : f.Tangent x :=
  let v := RingHom.Tangent.map x.evalOs D
  v

omit [Fintype ι] in
private theorem indep (x : X.pt K) {s : ι → X.Raw} (h : f.JetSeparatesAt x.support s)
    [Fintype κ] [DecidableEq κ]
    (D : κ → (f.mapOs x.support).Tangent (RingHom.id _)) (t : κ → X.Os x.support)
    (hD : ∀ i j, D i (t j) = if j = i then 1 else 0)
    (d : Option κ → K)
    (hd : ∀ i, ∑ j, d j * x.evalOs (j.elim (s i x.support) (fun k => D k (s i x.support))) = 0) :
    d = 0 := by
  let v : f.Tangent x := ∑ j, d (some j) • RingHom.Tangent.map x.evalOs (D j)
  obtain ⟨hv, e⟩ := h x rfl v (-d none) fun i => by
    specialize hd i
    rw [Fintype.sum_option] at hd
    rw [neg_mul, eq_neg_iff_add_eq_zero, add_comm]
    simpa [v, Tangent.raw, Scheme.pt.eval_def] using hd
  funext i
  obtain _ | i := i
  · exact neg_eq_zero.mp e
  · have e' : v (t i) = 0 := by rw [hv]; rfl
    simpa [v, hD, apply_ite, mul_ite] using e'

private theorem deriv_lin (sq : IsPullback q r f g) (y : U.pt K)
    (a : ι → P.Os (r y.support))
    (b : X.Os (q y.support)) (s : ι → X.Os (q y.support))
    (D : (f.mapOs (q y.support)).Tangent (RingHom.id _)) :
    ∃ v : r.Tangent y,
      (∀ z, v (q.mapOs y.support z) = y.evalOs (q.mapOs _ (D z))) ∧
      v (lin q (r.mapOs y.support ∘ a) b s) =
        y.evalOs (lin q (r.mapOs y.support ∘ a) (D b) (D ∘ s)) := by
  obtain ⟨v, hv⟩ := (bijective_dPt_of_isPullback sq (x := y) rfl).2
    (toTangent (q.pt y) D)
  have hv' (z) : v (q.mapOs y.support z) = y.evalOs (q.mapOs _ (D z)) := by
    have e : v (q.mapOs y.support z) = (q.pt y).evalOs (D z) := DFunLike.congr_fun hv z
    rw [e, Scheme.pt.evalOs_pt]
    rfl
  exact ⟨v, hv', by simp [lin, RingHom.Tangent.leibniz, hv']⟩

/-- At least n vanishing coordinates. -/
@[expose]
def Cuts (f : X ⟶ S) (x : X) (n : ℕ) : Prop :=
  ∃ (τ : Type) (z : τ → X.Os x),
    Nat.card τ = n ∧ f.Coord x z ∧ ∀ i, z i ∈ maximalIdeal _

private theorem bad (sq : IsPullback q r f g) (y : U.pt K)
    {a : ι → P.Os (r y.support)} (ha : g.Coord _ a)
    (b : X.Os (q y.support)) (s : ι → X.Raw)
    (hs : f.JetSeparatesAt (q y.support) s)
    {z : κ → X.Os (q y.support)} (hz : f.Coord _ z) (hz' : ∀ i, z i ∈ maximalIdeal _)
    (w : U.Os y.support)
    (hw : lin q (r.mapOs _ ∘ a) b (fun i => s i (q y.support)) = w)
    (hw₀ : y.evalOs w = 0)
    (hw₁ : ∀ v : r.Tangent y, (∀ i, v (q.mapOs _ (z i)) = 0) → v w = 0) :
    Cuts (q ≫ f) y.support (f.rdim (q y.support) + 1) := by
  classical
  have := hz.finite
  obtain ⟨t, ht⟩ := hz.exists_chart
  let J := Fin (f.rdim (q y.support) - Nat.card κ)
  choose D hD using fun j : J => ht.coord.formal.surjective_evalPi (RingHom.id _)
    (Sum.elim (fun _ => 0) (fun i => if i = j then 1 else 0))
  let A (j : Option J) u := j.elim u (fun k => D k u)
  let van (j : Option J) := lin q (r.mapOs _ ∘ a) (A j b) (fun i => A j (s i (q y.support)))
  have hc : q.Coord _ van := coord_lin y (ha.baseChange sq.flip) _ _
    (indep (q.pt y) hs D t (fun i j => congrFun (hD i) (.inr j)))
  refine ⟨_, _, ?_, hc.comp hz, ?_⟩
  · have : Nat.card (Option J) = Nat.card J + 1 := by
      simp [Nat.card_eq_fintype_card]
    rw [Nat.card_sum, this, ht.rdim, Nat.card_sum, add_assoc]
  · rintro (i | j)
    · exact fun hi => hz' i ((isUnit_map_iff _ _).mp hi)
    · suffices e : y.evalOs (van j) = 0 from fun hj => (hj.map y.evalOs).ne_zero e
      obtain _ | j := j
      · exact (congrArg y.evalOs hw).trans hw₀
      obtain ⟨v, hv, e⟩ := deriv_lin sq y a b (fun i => s i (q y.support)) (D j)
      rw [hw] at e
      refine e.symm.trans (hw₁ v fun i => ?_)
      rw [hv, show D j (z i) = 0 from congrFun (hD j) (.inl i), map_zero, map_zero]

open IdealSheafData

private theorem bad_sliceAt' (sq : IsPullback q r f g) (y : U.pt K)
    {D : κ → X.IdealSheafData} (h : f.SNCAt (q y.support) D)
    {a : ι → P.Raw} (ha : g.Coord (r y.support) (fun i => a i (r y.support)))
    (b : X.Raw) {s : ι → X.Raw} (hs : f.JetSeparatesAt (q y.support) s)
    (hn : ¬ r.SliceAt y.support (fun i => (D i).comap q)
      ((q.rawMap b + ∑ i, r.rawMap (a i) * q.rawMap (s i)) y.support)) :
    Cuts (q ≫ f) y.support (f.rdim (q y.support) + 1) := by
  generalize hw : (q.rawMap b + ∑ i, r.rawMap (a i) * q.rawMap (s i)) y.support = w at hn
  obtain ⟨z, hc, hz⟩ := h.coord
  refine bad sq y ha (b _) s hs hc ?_ w ?_ ?_ ?_
  · intro i hunit
    exact (mem_support_iff_stalk_ne_top _).mp i.property
      ((hz i).trans (Ideal.span_singleton_eq_top.mpr hunit))
  · rw [← hw, Pi.add_apply, Finset.sum_apply]; rfl
  · by_contra h'
    exact hn (.inl ((isUnit_map_iff _ _).mp (isUnit_iff_ne_zero.mpr h')))
  · intro v hv
    by_contra h'
    let e := activeComap q y.support D
    refine hn (.inr ⟨_, ((hc.baseChange sq).reindex e).option_of_tangent v
      (fun i => hv _) h', fun i => ?_⟩)
    have hi : (D i).stalk _ = _ := hz (e i)
    rw [stalk_comap, hi, Ideal.map_span, Set.image_singleton]; rfl

theorem bad_sliceAt (sq : IsPullback q r f g) {y : U}
    {D : κ → X.IdealSheafData} (h : f.SNCAt (q y) D)
    {a : ι → P.Raw} (ha : g.Coord (r y) (fun i => a i (r y)))
    (b : X.Raw) {s : ι → X.Raw} (hs : f.JetSeparatesAt (q y) s)
    (hn : ¬ r.SliceAt y (fun i => (D i).comap q)
      ((q.rawMap b + ∑ i, r.rawMap (a i) * q.rawMap (s i)) y)) :
    Cuts (q ≫ f) y (f.rdim (q y) + 1) := by
  obtain ⟨k, _, p, rfl⟩ : ∃ (k : Type) (_ : Field k) (p : U.pt k), p.support = y :=
    ⟨_, _, (U.ptOs y).map (IsLocalRing.residue _),
      by rw [Scheme.pt.support_map, Scheme.pt.support_ptOs]⟩
  exact bad_sliceAt' sq p h ha b hs hn

end Incidence
end AlgebraicGeometry.Scheme.Hom
