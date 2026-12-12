module

public import OAI.NumberTheory.Transcendence.Exponential.CM.Obstruction
public import OAI.NumberTheory.Transcendence.Exponential.CM.Tower
public import OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction
public import OAI.NumberTheory.Transcendence.Exponential.Peak.Path
public import OAI.NumberTheory.Transcendence.Exponential.Peak.Basic
public import OAI.NumberTheory.Transcendence.MixedTate.AV.UVE
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Geom
public import OAI.NumberTheory.Transcendence.MixedTate.AV.NF

import OAI.NumberTheory.Transcendence.MixedTate.AV.BasePeriod
import OAI.NumberTheory.Transcendence.Exponential.CM.Period
import OAI.NumberTheory.Transcendence.Exponential.LoopResults
import OAI.NumberTheory.Transcendence.Exponential.Peak.Lambda

/-!
# Building the giant system

We form a peak for the universal vector extension. In particular,
this makes the division tower available. We check that comparison
is the required one (maps the eigenvectors into class lines),
then we are reduced to proving motion.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open AlgebraicGeometry CategoryTheory Matrix Module Drive AGp Peak

private lemma bijective_cmp {k : Type} [CommRing k] {B : AGp (Sp k)} {s}
    (h : B.Balanced s)
    {L : Type} [AddCommGroup L] [Subsingleton L] (j : L →+ B.ratPt) :
    Function.Bijective (AGp.Lambda.comparison B j s) := by
  change IsBaseChange ℂ (AGp.Lambda.logLinear B j s)
  have e : AGp.Lambda.logLinear B j s =
      (B.lattice s).subtype ∘ₗ (AGp.Lambda.inclEquiv B j s).symm.toLinearMap :=
    LinearMap.ext fun _ => (AGp.Lambda.val_symm_inclEquiv _ _ _ _).symm
  rw [e]
  exact IsBaseChange.comp_equiv _ _ h

variable {K : IntermediateField ℚ ℂ} [NumberField K] {n : Type} [Fintype n] [DecidableEq n]
variable [ExpTheory] [UVETheory]

private theorem exists_system [GeometryTheory] [PeakPath] [PeakGeometry]
    {A : AGp (Sp K)} (hA : A.AbVar) (m : A.Mark (fiber K) n) (hi : m.Integral)
    {U : A.VecExt} (hu : U.Universal) :
    ∃ (V : Vertex K n) (d : Basis n K U.total.ratLie),
      OnDivision m hi V ∧ Curves.PotentialPathGenerated (V.sys Set.univ) ∧
      ∀ x, V.P.val *ᵥ x = (extendBasis _ d).equivFun (m.sharp U x) := by
  let j : (Fin 0 → ℤ) →+ U.total.ratPt := 0
  let s := fiber K
  let φ := (m.int hi).trans ((U.liftZ s).trans (AGp.Lambda.inclEquiv _ j s))
  let hc := bijective_cmp (hu.balanced hA.semi s) j
  let b := Basis.ofEquivFun φ.symm
  obtain ⟨d⟩ : Nonempty (Basis n K U.total.ratLie) :=
    let d := Module.Free.chooseBasis K U.total.ratLie
    ⟨d.reindex ((extendBasis s d).indexEquiv (AGp.Lambda.logBasis _ _ _ hc b))⟩
  let P : Peak K n := ⟨_, U.good hA.toGood, 0, j, hc, b, d⟩
  have hV := P.isLambda_vector
  refine ⟨_, d, ?_, hV.potential _, fun x => ?_⟩
  · intro k _
    refine ⟨fun x => U.p.pt _ (P.grid x), fun v => ?_, fun σ x => ?_⟩
    · obtain ⟨a,ha⟩ := exists_division (P := P) (φ v) k
      have hr : P.Rep (fun i => (v i : ZMod k)) a (φ v).u := by
        refine ⟨φ v, funext fun i => ?_, ha.symm, rfl⟩
        rw [residue_apply]
        change ((b.repr _ i : ℤ) : ZMod k) = _
        rw [Basis.ofEquivFun_repr_apply, LinearEquiv.symm_apply_apply]
      rw [hr.grid (fun i => Fin.elim0 i)]
      refine (U.p.naturality _ _ _).symm.trans ?_
      erw [ha]
      change U.p.pt _ (U.total.exp _ (_ • (U.liftZ s (m.int hi v)).val)) = _
      rw [pt_exp, map_smul, U.d_liftZ]
      rfl
    · rw [hV.grid]
      exact U.p.naturality ..
  rw [hV.period, Ω_mulVec]
  refine congrArg P.dC.equivFun ?_
  rw [Basis.equivFun_symm_apply, Mark.sharp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : m.basisRat i = A.incQ _ (m.int hi (Pi.single i 1)) :=
    Subtype.ext (by simp [m.int_single])
  rw [e, bC_apply]
  have hb : P.b i = φ (Pi.single i 1) := by
    change Basis.ofEquivFun _ _ = _
    rw [Basis.coe_ofEquivFun]
    rfl
  rw [hb]
  simp
  rfl

variable {A : AGp (Sp qbar)} {B : AGp (Sp K)} {m : A.Mark cmPt n} {m' : B.Mark (fiber K) n}

omit [UVETheory] [DecidableEq n] in
private lemma has_desc (c : Cart (geomBase K) A B)
    (hc : ∀ v, c.d geom_fiber (m.real v) = m'.real v)
    (U : B.VecExt) (U₀ : A.VecExt)
    (c' : Cart (geomBase K) U₀.total U.total) (hp : c'.Comm c U₀.p U.p)
    {x : n → ℂ} {a} (h : Ray (m.sharp U₀ x) a)
    (d : Basis n K U.total.ratLie) (i : n) :
    MClass.Has ((extendBasis (fiber K) d).equivFun (m'.sharp U x) i) a := by
  have hb (i) : c.dQ geom_fiber (m.basisRat i) = m'.basisRat i := by
    classical
    apply Subtype.ext
    rw [Cart.dQ_val, m.coe_basisRat, m'.coe_basisRat, ← m.real_single, hc, m'.real_single]
  have he : c'.d geom_fiber (m.sharp U₀ x) = m'.sharp U x := by
    rw [Mark.sharp_sum, Mark.sharp_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← Cart.dQ_val]
    rw [hp.dQ_liftQ geom_fiber]
    rw [hb]
  rw [← he, ← Cart.equivFun_extendBasis_liftBasis]
  rw [Basis.equivFun_apply, ← Basis.coord_apply]
  exact h _ (LieAlgebraic.coord (c'.liftBasis d) i)

omit [ExpTheory] [UVETheory] in
private lemma normal_sup (G : GiantField) (L : IntermediateField ℚ ℂ) [NumberField L] :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ Normal ℚ K ∧ G.K ⊔ L ≤ K := by
  let M := ↥(G.K ⊔ L)
  let K := IntermediateField.normalClosure ℚ M ℂ
  have h : IsNormalClosure ℚ M K :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  refine ⟨K, {}, h.normal, ?_⟩
  exact IntermediateField.le_normalClosure _

omit [ExpTheory] [UVETheory] in
private lemma separating (G : GiantField) (D : CMData G.K) :
    ∃ r f, Function.Injective (fun x : G.K →+* ℂ => x r) ∧ D.Acts f r := by
  obtain ⟨r,hr⟩ := Field.exists_primitive_element ℚ G.K
  obtain ⟨k,hk,f,hf⟩ := D.denom r
  refine ⟨_, f, fun x y e => ?_, hf⟩
  have h : x r = y r := by simpa [map_nsmul, hk.ne'] using e
  exact congrArg AlgHom.toRingHom
    ((Field.primitive_element_iff_algHom_eq_of_eval ℚ ℂ (fun _ => IsAlgClosed.splits _)
      r x.toRatAlgHom).mp hr y.toRatAlgHom h)

open CMTorus

public theorem GiantObstruction.assemblyStep [GeometryTheory] [PeakPath] [PeakGeometry]
    [NFTheory] (h : PathCharacterObstruction) (motion : GiantMotion) : GiantObstruction := by
  intro G D hp
  obtain ⟨L,_,hd⟩ := NFTheory.desc_av D.av
  obtain ⟨K,_,_,hK⟩ := normal_sup G L
  obtain ⟨B,c,hB,hc⟩ := hd K (le_sup_right.trans hK)
  obtain ⟨r,f,hr,hf⟩ := separating G D
  obtain ⟨f',rfl⟩ := hc.surjective f
  obtain ⟨m,hi⟩ := D.av.exists_mark_dim cmPt
  obtain ⟨b,hb⟩ := D.exists_match m
  let m' := m.transport (c.d geom_fiber) (c.d_mem_latticeQ geom_fiber)
  have hi' : m'.Integral := (m.transport_integral_iff _ _ (c.d_mem_lattice _)).mpr hi
  obtain ⟨U,hu⟩ := hB.exists_universal (fiber K)
  obtain ⟨V,d,hdiv,hV,he⟩ := exists_system hB m' hi' hu
  have hrep : m'.Rep m' (f'.d _) (dualAction b r) := by
    refine ⟨fun v => ?_⟩
    simp only [Mark.rat_apply, m', Mark.transport_real]
    rw [← (c.comm_liftMap c f').d]
    exact congrArg _ ((hb.rep hf).rat v)
  have hpure : G.giant.Pure m'.J b := by
    simp only [m', Mark.transport_J]
    exact hb.pure hp
  have mot : Groups.Motion (torus b) Set.univ (V.sys Set.univ).T :=
    motion G K _ ⟨le_sup_left.trans hK, B, hB, m', hi', b, hpure, r, hr, f', hrep, V, hdiv⟩
  refine ⟨_, _, _, b, V.P, h.potential (by simp) hV (fun p _ _ => map_mul (V.galC p) _ _)
    mot (zClosed_torus _) (G.zConnected_torus _)
    (fun σ _ => definedOver_torus _ σ (map_ratCast σ)), ?_⟩
  intro x z hz i
  rw [he, hz.mclass]
  exact has_desc (m' := m') c (fun _ => rfl) U (U.back c) _ (U.comm_back_p c)
    (hb.ray_sharp _ x) d i

end OAI.NumberTheory.Transcendence.Exponential
