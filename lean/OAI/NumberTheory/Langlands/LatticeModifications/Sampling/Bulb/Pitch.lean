module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.BoxCost
import OAI.NumberTheory.Langlands.AG.AffSpace.AffineTotal
import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Origin cost of affine power maps

Compose one-coordinate costs. Each is an isomorphic reparametrization
of a monic projection.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

open Bin Polynomial

variable {k : Type} [Field k] {ι : Type}

abbrev Plane (k : Type) [Field k] (ι : Type) := Spec (P k ι)

abbrev center (k : Type) [Field k] (ι : Type) : pt k ⟶ Plane k ι := here origin

def tune (k : Type) [Field k] {ι : Type} (e : ι → ℕ) : P k ι ⟶ P k ι :=
  poly (fun i => var i ^ e i)

lemma tune_var (e : ι → ℕ) (i) : (tune k e).hom (var i) = var i ^ e i := poly_var ..

variable {e : ι → ℕ}

lemma tune_origin (pos : ∀ i, 0 < e i) : tune k e ≫ origin = origin := by
  refine poly_ext fun i => ?_
  change origin.hom ((tune k e).hom _) = _
  rw [tune_var, map_pow, origin_var, zero_pow (pos i).ne']

lemma center_tune (pos : ∀ i, 0 < e i) :
    center k ι ≫ Spec.map (tune k e) = center k ι := by
  rw [center, here_restrict, tune_origin pos]

private lemma at_center (x : PrimeSpectrum (P k ι)) (h : ∀ i, var i ∈ x.asIdeal) :
    x = ptSpec _ (bpt (center k ι)) := by
  let q := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k x.asIdeal)
  let c : baseAlg k ⟶ CommAlgCat.of k ((P k ι) ⧸ x.asIdeal) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k k _)
  have eq : q = origin ≫ c := by
    refine poly_ext fun i => ?_
    change _ = c.hom (origin.hom _)
    rw [origin_var, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h i)
  refine PrimeSpectrum.ext (Ideal.ext fun a => ?_)
  rw [center, here_zero]
  calc
    _ ↔ q.hom a = 0 := Ideal.Quotient.eq_zero_iff_mem.symm
    _ ↔ origin.hom a = 0 := by
        rw [eq]
        exact map_eq_zero (algebraMap k ((P k ι) ⧸ x.asIdeal))

lemma tune_unique (x : (Plane k ι).Pt)
    (h : ptMap (Spec.map (tune k e)) x = bpt (center k ι)) :
    x = bpt (center k ι) := by
  refine (ptSpec _).injective (at_center _ (fun i => ?_))
  apply (ptSpec _ x).isPrime.mem_of_pow_mem (e i)
  rw [← tune_var]
  change var i ∈ (primeMap (tune k e) (ptSpec _ x)).asIdeal
  rw [← ptSpec_ptMap, h, center, here_zero, origin_var]

lemma tune_iso (pos : ∀ i, 0 < e i) :
    IsolatedAt (Spec.map (tune k e)) (center k ι) :=
  ⟨_, isOpen_univ, Set.mem_univ _, fun x _ eq => tune_unique x
    (eq.trans (by rw [← bpt_comp, center_tune pos]))⟩

private lemma one_model (i : ι) (elsewhere : ∀ j, j ≠ i → e j = 1) :
    let p : Polynomial (P k ι) := X ^ e i - C (var i)
    ∃ f : box p ⟶ P k ι, IsIso (Spec.map f) ∧
      into p ≫ f = tune k e ∧ f.hom (seed p) = var i := by
  classical
  intro p
  have rt : value (tune k e) (var i) p = 0 := by
    change eval₂ _ (var i) (_ - _) = _
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    exact sub_eq_zero.mpr (tune_var e i).symm
  let f := unpack _ _ rt
  have res : into p ≫ f = _ := into_unpack _ _ rt
  have seed_eq : f.hom (seed p) = var i := unpack_seed _ _ rt
  let g := poly fun j => if j = i then seed p else (into p).hom (var j)
  have var_eq : g.hom (var i) = seed p := (poly_var ..).trans (ite_eq_left rfl)
  have gf : g ≫ f = 𝟙 _ := by
    refine poly_ext fun j => ?_
    change f.hom (g.hom _) = var j
    by_cases h : j = i
    · rw [h, var_eq, seed_eq]
    · rw [show g.hom _ = (into p).hom (var j) from (poly_var ..).trans (ite_eq_right h)]
      change (into p ≫ f).hom _ = _
      rw [res, tune_var, elsewhere j h, pow_one]
  have fg : f ≫ g = 𝟙 _ := by
    refine Bin.ext ?_ ?_
    · rw [← Category.assoc, res, Category.comp_id]
      refine poly_ext fun j => ?_
      change g.hom ((tune k e).hom _) = _
      rw [tune_var, map_pow]
      by_cases h : j = i
      · rw [h, var_eq]
        have m := form_self p
        change eval₂ _ _ (_ - _) = _ at m
        rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at m
        exact m
      · rw [elsewhere j h, pow_one]
        exact (poly_var ..).trans (ite_eq_right h)
    · change g.hom (f.hom _) = seed p
      rw [seed_eq, var_eq]
  exact ⟨f, ⟨Spec.map g, by rw [← Spec.map_comp, gf, Spec.map_id],
    by rw [← Spec.map_comp, fg, Spec.map_id]⟩, res, seed_eq⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)] [Kit k]

lemma space_smooth (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)]
    [Kit k] (ι : Type) [Finite ι] :
    BSmooth (toPt (AffSpace (pt k) ι)) (Nat.card ι) := AffSpace.bsmooth _ _

lemma plane_smooth (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)]
    [Kit k] (ι : Type) [Finite ι] :
    BSmooth (toPt (Plane k ι)) (Nat.card ι) := by
  have := (BSmooth.iso (plane k ι)).comp (space_smooth k ι)
  rw [zero_add] at this
  exact this

lemma plane_qp (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)]
    [Kit k] (ι : Type) [Finite ι] : QP (Plane k ι) := by
  have : QP (pt k) := qp_pt
  exact (plane_smooth k ι).qp

variable [AmpleAPI]

private lemma tune_one [Finite ι] (pos : ∀ i, 0 < e i)
    (i : ι) (elsewhere : ∀ j, j ≠ i → e j = 1) :
    BProper (Spec.map (tune k e)) ∧
    localDegree (Spec.map (tune k e)) (center k ι) (fundamental _) (fundamental _) = e i := by
  have := plane_qp k ι
  have sm := plane_smooth k ι
  let p : Polynomial (P k ι) := X ^ e i - C (var i)
  obtain ⟨f, iso, res, seed_eq⟩ := one_model (k := k) i elsewhere
  have mon : p.Monic := monic_X_pow_sub_C _ (pos i).ne'
  have := Bin.qp mon
  rw [← res, Spec.map_comp]
  refine ⟨(BProper.iso _).comp (finiteMap mon).proper.bproper, ?_⟩
  have fund : BFlat (toPt (Spec (box p))) _ := (bflat mon).comp sm.flat
  change localDegree (_ ≫ π p) _ _ _ = _
  nth_rw 1 [← pull_fund (BSmooth.iso (Spec.map f)).flat fund]
  have bx : into p ≫ f ≫ origin = origin := by rw [← Category.assoc, res, tune_origin pos]
  have z : (f ≫ origin).hom (seed p) = 0 := by
    change origin.hom (f.hom _) = _
    rw [seed_eq, origin_var]
  rw [cost_open (.of_isIso _) sm.duality _ (isolated mon _),
      cost_ctl (bflat mon) sm, center, here_restrict, op_cost mon _ bx z]
  have trp : tr origin p = (X - C 0) ^ e i := by
    unfold tr p
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
        show origin.hom.toRingHom (var i : P k ι) = 0 from origin_var _,
        map_zero, sub_zero, sub_zero]
  rw [trp, rootMultiplicity_X_sub_C_pow]

lemma tune_cost [Fintype ι] (pos : ∀ i, 0 < e i) :
    BProper (Spec.map (tune k e)) ∧
    localDegree (Spec.map (tune k e)) (center k ι) (fundamental _) (fundamental _) =
      ∏ i, (e i : ℚ) := by
  classical
  have := plane_qp k ι
  have sm := plane_smooth k ι
  let r (s : Finset ι) (i : ι) := if i ∈ s then e i else 1
  have pr (s : Finset ι) (i : ι) : 0 < r s i := by unfold r; split; exact pos i; exact Nat.one_pos
  suffices ∀ s, BProper (Spec.map (tune k (r s))) ∧
      localDegree (Spec.map (tune k (r s))) (center k ι) (fundamental _) (fundamental _) =
        ∏ i ∈ s, (e i : ℚ) by
    simpa only [show r Finset.univ = e by ext; simp [r]] using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty =>
    have t : tune k (r ∅) = 𝟙 _ := poly_ext fun i => by
      rw [tune_var, show r ∅ i = 1 by simp [r], pow_one]; rfl
    rw [t, Spec.map_id, Finset.prod_empty]
    exact ⟨.iso _, localDegree_id _ sm.duality⟩
  | @insert i s ne ih =>
    have t : tune k (r (insert i s)) = tune k (r s) ≫ tune k (r {i}) := by
      refine poly_ext fun j => ?_
      rw [tune_var]
      change _ = (tune k _).hom ((tune k _).hom _)
      rw [tune_var, map_pow, tune_var]
      by_cases h : j = i
      · simp [r, h, ne]
      · simp [r, h]
    obtain ⟨pr1, c⟩ := tune_one (k := k) (pr {i}) i (fun j h => by simp [r, h])
    rw [t, Spec.map_comp, Finset.prod_insert ne]
    refine ⟨pr1.comp ih.1, ?_⟩
    rw [localDegree_comp (tune_iso (pr {i}))
      (by rw [center_tune (pr {i})]; exact tune_iso (pr s)) _ sm.duality sm.duality,
      center_tune (pr {i}), c, ih.2, show r {i} i = e i by simp [r]]

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
