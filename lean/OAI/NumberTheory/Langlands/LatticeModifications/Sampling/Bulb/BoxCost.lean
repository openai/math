module

import OAI.NumberTheory.Langlands.AG.UniversallyClosed
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.BoxGeometry

/-!
# The price of a monic projection

At a selected zero of the special polynomial (here 0), the local degree
is its multiplicity. Reduce by flat base change to the one-variable
algebra. Near the site we can discard the residual factor; then a
one-point calculation by length.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

open Function Polynomial

variable {k : Type} [Field k]

namespace Bin

private lemma pow_subsingleton (n : ℕ) :
    Subsingleton (Spec (box (X ^ n : Polynomial (baseAlg k)))).Pt := by
  let p : Polynomial (baseAlg k) := X ^ n
  have crit (x : PrimeSpectrum (box p)) (q : Polynomial (baseAlg k)) :
      form p q ∈ x.asIdeal ↔ q.eval 0 = 0 := by
    have hx : form p X ∈ x.asIdeal :=
      x.isPrime.mem_of_pow_mem n (by rw [← map_pow, form_self]; exact x.asIdeal.zero_mem)
    obtain ⟨g, e⟩ : X ∣ q - C (q.eval 0) := by
      simpa only [map_zero, sub_zero] using
        (dvd_iff_isRoot.mpr (show (q - C (q.eval 0)).IsRoot 0 by
          rw [IsRoot, eval_sub, eval_C, sub_self]))
    have m : form p q - form p (C (q.eval 0)) ∈ x.asIdeal := by
      rw [← map_sub, e, map_mul]
      exact x.asIdeal.mul_mem_right _ hx
    constructor
    · intro h
      have c : form p (C (q.eval 0)) ∈ x.asIdeal := by
        simpa using x.asIdeal.sub_mem h m
      by_contra ne
      have u : IsUnit (q.eval 0 : k) := isUnit_iff_ne_zero.mpr ne
      exact x.isPrime.ne_top (x.asIdeal.eq_top_of_isUnit_mem c ((u.map C).map (form p)))
    · intro e
      rwa [e, map_zero, map_zero, sub_zero] at m
  constructor
  intro x y
  refine (ptSpec _).injective (PrimeSpectrum.ext (Ideal.ext fun b => ?_))
  obtain ⟨q, rfl⟩ := onto p b
  exact (crit _ q).trans (crit _ q).symm

end Bin

lemma op_open {X Y Z : Space k}
    [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)] [Kit k]
    [Good X] [Good Y] {d : ℕ}
    {j : Z ⟶ X} (hj : OpenImm j) {f : X ⟶ Y} (hf : BFlat f d)
    (x : pt k ⟶ Z) (iso : IsolatedAt f (x ≫ j)) :
    (flatOp (j ≫ f)).localDegree x = (flatOp f).localDegree (x ≫ j) := by
  have := hj.bsmooth.rep.source
  rw [← FlatBasic.flatOp_thenAs hf hj.bsmooth.flat rfl]
  change ((flatOp f).thenOp (flatOp j)).localDegree _ = _
  rw [LocalDegreeAPI.degree_comp _ _ (isolated_open hj _) iso,
    LocalDegreeAPI.degree_open hj, one_mul]

namespace Bin

open Langlands

variable [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)] [Kit k] [AmpleAPI]

private lemma op_pt {p : Polynomial (baseAlg k)}
    (mon : p.Monic) (f : box p ⟶ baseAlg k)
    (base : into p ≫ f = 𝟙 _) (zero : f.hom (seed p) = 0)
    (flat : BFlat (toPt (Spec (box p))) 0)
    (iso : IsolatedAt (toPt _) (here f)) :
    (flatOp (toPt _)).localDegree (here f) = p.rootMultiplicity 0 := by
  let n := p.rootMultiplicity 0
  let q : Polynomial (baseAlg k) := X ^ n
  obtain ⟨g, e, nd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd mon.ne_zero 0
  rw [map_zero, sub_zero] at e
  have prod : q * g = p := e.symm
  have dvd : q ∣ p := ⟨_, e⟩
  have unit : IsUnit (f.hom (form p g)) := by
    rw [map_form, base, zero, ← eval_tr]
    rw [show tr (𝟙 _) g = g from Polynomial.map_id]
    exact (isUnit_iff_ne_zero (G₀ := k)).mpr (mt dvd_iff_isRoot.mpr nd)
  have van : f.hom (form p q) = 0 := unit.mul_left_inj.mp (by
    rw [zero_mul, ← map_mul, ← map_mul, prod, form_self, map_zero])
  let o := Spec.map (toAway (form p g))
  let z := here (liftAway _ f unit)
  have zo : z ≫ o = here f := by
    rw [here_restrict, toAway_liftAway]
  obtain ⟨j, sq⟩ := trim_open dvd prod
  obtain ⟨w, ew, -⟩ := incl_lift dvd van
  have := (incl_closed dvd).mono
  have zj : z ≫ j = here w := by
    rw [← cancel_mono (incl dvd), Category.assoc, ew, sq.w, Category.id_comp]
    exact zo
  have ho := openImm_toAway (form p g)
  have mq : q.Monic := monic_X_pow _
  have : QP (pt k) := qp_pt
  have : QP (Spec (baseAlg k)) := (BSmooth.iso (ptIso k).inv).qp
  have flatq : BFlat (toPt (Spec (box q))) 0 :=
    (bflat mq).comp (BSmooth.iso (ptIso k).inv).flat
  have : QP (Spec (box p)) := flat.qp
  have : QP (Spec (box q)) := flatq.qp
  have : Subsingleton (Spec (box q)).Pt := pow_subsingleton n
  let b : Module.Basis (Fin q.natDegree) k (box q) := basis mq
  have : Module.Finite k (box q) := .of_basis b
  calc
    _ = (flatOp (toPt _)).localDegree z := by
      rw [← zo]
      exact (op_open ho flat z (zo.symm ▸ iso)).symm
    _ = (flatOp (toPt _)).localDegree (z ≫ j) :=
      op_open (ho.base sq.flip) flatq z
        (isolated_of_inj (fun _ _ _ => Subsingleton.elim ..) _)
    _ = _ := by
      rw [zj, single flatq w, Module.finrank_eq_card_basis b,
        Fintype.card_fin, show q.natDegree = n by simp [q]]

lemma op_cost {A : CommAlgCat.{0} k} [QP (Spec A)] {p : Polynomial A}
    (mon : p.Monic) (f : box p ⟶ baseAlg k) {x : A ⟶ baseAlg k}
    (base : into p ≫ f = x) (zero : f.hom (seed p) = 0) :
    (flatOp (π p)).localDegree (here f) = (tr x p).rootMultiplicity 0 := by
  have sq := changeBox_pushout x p
  obtain ⟨w, hw, bw⟩ := sq.exists_desc f (𝟙 _) (base.trans (Category.comp_id _).symm)
  have wz : w.hom (seed _) = 0 := by
    rw [← changeBox_seed]
    exact (congrArg (·.hom (seed p)) hw).trans zero
  have iso_sq : IsPullback (𝟙 _) (toPt _) (π (tr x p)) (ptIso k).hom :=
    .of_horiz_isIso ⟨(cancel_mono (ptIso k).inv).mp (Subsingleton.elim ..)⟩
  have pb : IsPullback (Spec.map (changeBox x p)) (toPt _) (π p) (here x) :=
    iso_sq.paste_horiz sq.spec
  have v := (bflat mon).base pb
  have := v.rep.source
  have : QP (Spec (box p)) := qp mon
  have iso := (LocalDegreeAPI.isolated_base pb (here w)).mpr (isolated mon _)
  rw [← show here w ≫ Spec.map (changeBox x p) = here f by rw [here_restrict, hw],
    ← LocalDegreeAPI.degree_base pb _ iso, FlatBasic.flatOp_base (bflat mon)]
  exact op_pt (mon.map _) w bw wz v iso

end Bin
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
