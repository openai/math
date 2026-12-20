module

public import OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles.Basic
public import OAI.NumberTheory.Transcendence.Geo.Betti.Trace
public import OAI.NumberTheory.Transcendence.Geo.Betti.Purity
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
public import OAI.NumberTheory.Transcendence.Geo.Betti.Point
public import OAI.NumberTheory.Transcendence.Geo.Proj.RelMat
import OAI.NumberTheory.Transcendence.Geo.Ideal.Hypersurface
import OAI.NumberTheory.Transcendence.Geo.Ideal.Point
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Rdim
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.PD.ThomAPI

/-!
# Projective space normalization

The top power of c₁ of O(1) integrates to one. Use a coordinate
hyperplane and c₁ of a smooth divisor.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles

open Betti Analytic

variable (A : Type) [CommRing A]

section

variable {M : Type} [TopologicalSpace M] [Plots M] [Purity]

omit [Plots M] [Purity] in
lemma value_pullH {N : Type} [TopologicalSpace N] (f : C(N,M)) (x : N) (a : cohom A M 0) :
    value x (pullH A f 0 a) = value (f x) a :=
  value_pull ..

open Classical in
public lemma value_theta_zero {S : Set M} (h : PureSupport 0 S) (x : M) :
    value x (πH A _ _ (theta A 0 S)) = if x ∈ S then 1 else 0 := by
  split
  · rename_i hx
    obtain ⟨z,hz⟩ := h.normal x hx
    obtain ⟨U, _, hxU, g, _, _, e⟩ := h.isTheta A x hx z hz
    have e' := congrArg (πH A _ _) e
    rw [πH_subPull, πH_subPull, πH_stdTheta_zero] at e'
    change pullH A _ 0 (πH A _ 0 _) = pullH A g 0 (constClass _ 1) at e'
    exact (value_pullH A (subVal U) ⟨x,hxU⟩ _).symm.trans (by
      rw [e', value_pullH, value_constClass])
  · rename_i hx
    exact (value_pullH A (subVal Sᶜ) ⟨x,hx⟩ _).symm.trans (by
      rw [pullH_πH, map_zero])

public lemma trace_zero [TracePurity] [Fintype M] (reg : BettiRegular M) (dim : PureDim M 0)
    (x : cohom A M 0) :
    compactTrace A _ 0 x = ∑ y, value y x := by
  classical
  let t : cohom A M 0 →ₗ[A] A :=
    { toFun := fun x => ∑ y, value y x
      map_add' := by simp [Finset.sum_add_distrib]
      map_smul' := by simp [Finset.mul_sum] }
  refine (DFunLike.congr_fun (compactTrace_unique reg dim t ?_) x).symm
  intro y
  change ∑ z, value z (πH A _ 0 _) = _
  simp_rw [value_theta_zero A (.singleton reg (dim y))]
  simp

end

public lemma pull_cupPow {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (f : C(N,M)) (x : cohom A M 2) (n : ℕ) :
    pullH A f _ (cupPow x n) = cupPow (pullH A f _ x) n := by
  induction n with
  | zero => exact pullH_constClass ..
  | succ n ih => rw [cupPow_succ, cupPow_succ, pullH_cupH, ih]

section Coordinate

open SFT PSpace

attribute [local implicit_reducible] PSpace.rel

variable {ι κ : Type} [Finite ι] [Finite κ]

/-- O(1) restricts as expected along a coordinate subspace. -/
public lemma lineMap_relEmb (S : Scheme.{0}) (e : ι ↪ κ) :
    ((relEmb S e).hom.lineMap (relO1 S κ)).Isomorphic (relO1 S ι) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [lineMap_relO1, relEmb_eq]
  exact (hasCoords_relMat ..).lineMap_isomorphic
    (((embMat_inj e).map _).generates (generates_relX S ι)).reg

open Scheme.IdealSheafData

lemma ker_le_of_range {X Y Z : Scheme.{0}} {i : Y ⟶ X} {j : Z ⟶ X}
    [IsClosedImmersion i]
    (h : ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : X.pt R),
      x ∈ Set.range j.pt → x ∈ Set.range i.pt) :
    i.ker ≤ j.ker := by
  rw [j.le_ker_iff_stalk]
  intro z
  rw [← Ideal.map_eq_bot_iff_le_ker, ← stalk_comap, ← eval_ptOs,
    ← eval_pt, eval_ker_eq_bot_iff]
  exact h _ (Set.mem_range_self _)

lemma range_pt_iff {S : Scheme.{0}} {X Y : SFT S}
    {R : Type} [CommRing R] {s : S.pt R}
    (f : Y ⟶ X) (x : X.pt s) :
    x ∈ Set.range f.pt ↔ x.1 ∈ Set.range f.hom.pt := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.1, rfl⟩
  · rintro ⟨y, hy⟩
    refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
    rw [← f.over, Scheme.pt.pt_comp, hy, x.2]

public lemma ker_relEmb (S : Scheme.{0}) (i : ι) :
    ∀ x, (relEmb S (.subtype (· ≠ i))).hom.ker.stalk x =
      Ideal.span {relX S i x} := by
  let e := Function.Embedding.subtype (· ≠ i)
  let P := rel ι S
  have := isClosedImmersion_relEmb S e
  obtain ⟨Z, j, hj⟩ := (reg_relX S i).exists_isHypersurface
  have := hj.closed
  have eq {R : Type} [CommRing R] [IsLocalRing R] (x : P.X.pt R) :
      x ∈ Set.range (relEmb S e).hom.pt ↔ x ∈ Set.range j.pt := by
    let x' : P.pt (P.π.pt x) := ⟨x, rfl⟩
    have h : Rep (relPt x') (fun k => x.eval (relX S k)) := (hasCoords_relX S).rep x
    refine (range_pt_iff (relEmb S e) x').symm.trans ?_
    rw [relEmb_pt_range e h, hj.mem_range_pt_iff]
    simp [e]
  have eq' : (relEmb S e).hom.ker = j.ker :=
    le_antisymm (ker_le_of_range fun x => (eq x).mpr) (ker_le_of_range fun x => (eq x).mp)
  simp only [show (Function.Embedding.subtype (· ≠ i)) = e from rfl, eq']
  exact hj.stalk

end Coordinate

open PSpace SFT Picard

variable {k : Type} [Field k]

/-- Intersecting with the class of a smooth divisor. -/
public lemma trace_c1 [Projection] [AnRegular] [Purity] [ChernThom]
    {X Y : SchFT k} [Smooth X.π] [Smooth Y.π] [IsProper X.π]
    (i : Y ⟶ X) [IsClosedImmersion i.hom]
    {d D : ℕ} (hd : 1 + d = D) (dim : ∀ x, X.π.rdim x = D) (dim' : ∀ x, Y.π.rdim x = d)
    {L : X.X.Line} {r : X.X.Raw}
    (hr : L.Reg r) (he : ∀ x, i.hom.ker.stalk x = Ideal.span {r x})
    (s : (Sp k).pt ℂ) (z : cohom A (X.pt s) (2*d)) :
    compactTrace A _ D (cupH (by omega) (extendH ℤ A _ 2 (X.c1 s L)) z) =
      compactTrace A _ d (pullH A (i.an s) _ z) := by
  have h : ThomPair i i.offImm 1 :=
    ⟨i.truePair_offImm, inferInstance, inferInstance,
      fun y => by rw [dim, dim', ← hd, add_comm]⟩
  rw [ChernThom.c1_eq_theta h s hr he]
  change compactTrace A _ D (cupH _ (extendH ℤ A _ (2*(1:ℕ)) _) _) = _
  rw [extendH_eq, postH_πH, h.relPostH_theta]
  exact Projection.thom hd dim h s A z

private lemma card_pt {ι : Type} [Finite ι] (h : Nat.card ι = 1) (s : (Sp k).pt ℂ) :
    Subsingleton ((rel ι (Sp k)).pt s) ∧ Nonempty ((rel ι (Sp k)).pt s) := by
  obtain ⟨_, ⟨i⟩⟩ := Nat.card_eq_one_iff_unique.mp h
  constructor
  · constructor
    intro x y
    apply relPt_injective
    obtain ⟨_,hx⟩ := exists_rep (relPt x)
    obtain ⟨_,hy⟩ := exists_rep (relPt y)
    exact (hx.eq_iff_cross hy).mpr (fun j k => by rw [Subsingleton.elim j k])
  · exact ⟨relPtLift s (ofVec (fun _ => 1) (unimod_of_isUnit (i := i) isUnit_one))⟩

public theorem Normalization.assemblyStep
    [Projection] [AnRegular] [Purity] [TracePurity] [ChernThom] [ChernLaws] :
    Normalization where
  power {k} _ s A _ ι _ n h := by
    induction n generalizing ι with
    | zero =>
      let X := rel ι (Sp k)
      obtain ⟨_,_⟩ := card_pt h s
      let := Fintype.ofFinite (X.pt s)
      have dim (x : X.X) : X.π.rdim x = 0 := by rw [rdim_rel, h]
      refine (trace_zero A (X.bettiRegular s)
        (fun x => dim _ ▸ X.π.hasDim_an x) (constClass _ 1)).trans ?_
      simp
      rw [← Nat.card_eq_fintype_card,
        (Nat.card_eq_one_iff_unique.mpr (card_pt h s)), Nat.cast_one]
    | succ n ih =>
      classical
      obtain ⟨i⟩ := (Nat.card_pos_iff.mp (by rw [h]; omega)).1
      have h' : Nat.card {j // j ≠ i} = n+1 := by
        let := Fintype.ofFinite ι
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = i),
          ← Nat.card_eq_fintype_card (α := ι), h]
        simp
      have := isClosedImmersion_relEmb (Sp k) (.subtype (· ≠ i))
      rw [cupPow_succ, trace_c1 A (relEmb (Sp k) (.subtype (· ≠ i))) (by omega)
        (fun x => by rw [rdim_rel, h]; omega)
        (fun x => by rw [rdim_rel, h']; omega)
        (reg_relX (Sp k) i) (ker_relEmb (Sp k) i),
        pull_cupPow, ← extendH_pullH]
      erw [← c1_pull, c1_eq _ s (lineMap_relEmb ..)]
      exact ih _ inferInstance h'

end OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles
