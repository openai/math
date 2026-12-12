module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.ConnectionLemmas
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.MonodromyGradings
import OAI.NumberTheory.Transcendence.IteratedPeriods.HomogeneousNilpotentOrbits
public import OAI.NumberTheory.Transcendence.Groups.Hodge.WeightGrading
public import OAI.NumberTheory.Transcendence.Torsion.Lattice
import OAI.NumberTheory.Transcendence.Torsion.Integralizable

/-!
# Integral fittings

Some elementary conventions for subquotient lattices and weight-adapted
coordinates. Integral split injections and surjections present
intersection and quotient; rational morphisms admitting such forms
just use corresponding rational bases in source/target.

Credits as in the project. We need two private ingredients, in very
large dependency cones (~100k–240k LOC). To keep build costs for the
new arguments low we port:

* The flag and adapted lemmas (~50 lines) from `OAI.NumberTheory.Transcendence.IteratedPeriods.PanelsProof`.
* The private `fit_mhs` (~30 lines) from `OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedLift.Kindle`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds

open Groups Matrix Function Module

namespace LatticeSplittings

section Integral

variable {m n : Type} [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n]

local notation "iq" => Int.castRingHom ℚ

-- Compare also OAI.NumberTheory.Transcendence.Exponential.Plus.FlagIntegral (transpose code from injSplit)

public lemma split_epi (p : Matrix n m ℚ) (hp : Surjective p.mulVec) :
    ∃ (g : GL n ℚ) (M : Matrix n m ℤ) (S : Matrix m n ℤ),
      M * S = 1 ∧ g.val * p = M.map iq := by
  have : Injective pᵀ.mulVec := by
    rwa [injective_mulVec_iff_rank, rank_transpose, ← surjective_mulVec_iff_rank]
  obtain ⟨b,M,S,e,hS⟩ := rectify_injective _ this
  have : IsUnit b.valᵀ := (isUnit_transpose _).mpr b.isUnit
  refine ⟨this.unit,Mᵀ,Sᵀ, by rw [← transpose_mul,hS,transpose_one], ?_⟩
  rw [transpose_map, ← e, transpose_mul, transpose_transpose]; rfl

public lemma split_mono (p : Matrix m n ℚ) (hp : Injective p.mulVec) :
    ∃ (g : GL n ℚ) (M : Matrix m n ℤ) (S : Matrix n m ℤ),
      S * M = 1 ∧ p * g.val = M.map iq := by
  obtain ⟨b,M,S,e,hS⟩ := rectify_injective p hp
  exact ⟨b,M,S,hS,e⟩

end Integral

variable {n : Type}

-- Patch sub-namespace from OAI.NumberTheory.Transcendence.IteratedPeriods.PanelsProof

/-! ## Integral basis adapted to the weight filtration -/

namespace Patch

open Submodule Set

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
  (L : Submodule ℤ E) (h : L.IsLattice ℚ)
  {W : ℤ → Submodule ℚ E} (m : Monotone W)
  {a b : ℤ} (lo : W a = ⊥) (hi : W b = ⊤)
include h m lo hi

lemma flag (ab : a ≤ b) :
    ∃ (q : Type) (c : Basis q ℚ E) (w : q → ℤ),
      RespectsLattice L c ∧ (∀ i, w i ≤ b) ∧
      ∀ k, W k = span ℚ (c '' {i | w i ≤ k}) := by
  induction b,ab using Int.leInduction generalizing E with
  | base =>
    obtain ⟨_,c,d⟩ := exists_respectsLattice L h
    have e := hi.symm.trans lo
    exact ⟨_,c,fun _ => a,d,fun _ => le_rfl, fun _ =>
      (le_top.trans (le_trans e.le bot_le)).antisymm (le_top.trans (le_trans e.le bot_le))⟩
  | succ b _ ih =>
    let U := W b
    let V k := (W k).comap U.subtype
    have low : V a = ⊥ := by simp [V,lo]
    have high : V b = ⊤ := comap_subtype_eq_top.mpr le_rfl
    obtain ⟨q,c,w,d,max,span⟩ := ih _
      (isLattice_comap L h U.subtype U.injective_subtype)
      (fun _ _ e => comap_mono (m e)) low high
    obtain ⟨r,c',d',eq⟩ := extend_respectsLattice L h c d
    let t : q ⊕ Fin r → ℤ := Sum.elim w (fun _ => b+1)
    have bound (i) : t i ≤ b+1 := by
      rcases i with i|i
      · exact (max i).trans (by omega)
      · exact le_rfl
    refine ⟨_,c',t,d',bound,fun k => ?_⟩
    by_cases g : b+1 ≤ k
    · rw [eq_univ_of_forall (s := {i | t i ≤ k}) (fun i => (bound i).trans g),
        image_univ,Basis.span_eq]
      exact top_unique (hi ▸ m g)
    · have seteq : {i | t i ≤ k} = Sum.inl '' {i | w i ≤ k} := by
        ext i
        cases i <;> simp [t,g]
      rw [seteq, ← image_comp,eq,image_comp, ← map_span, ← span]
      rw [map_comap_subtype,inf_eq_right.mpr (show W k ≤ U from m (by omega))]

public lemma adapted (e : Basis n ℚ E) :
    ∃ (c : Basis n ℚ E) (w : n → ℤ),
      RespectsLattice L c ∧ ∀ k, W k = span ℚ (c '' {i | w i ≤ k}) := by
  obtain ⟨q,c,w,d,-,hw⟩ := flag L h m lo (top_unique (hi ▸ m (le_max_right a b)))
    (le_max_left ..)
  let u := c.indexEquiv e
  refine ⟨_,w ∘ u.symm,d.reindex u,fun k => ?_⟩
  rw [Basis.coe_reindex,image_comp,
    show {i | (w ∘ u.symm) i ≤ k} = u.symm ⁻¹' {i | w i ≤ k} from rfl,
    image_preimage_eq _ u.symm.surjective, ← hw]

end Patch

end LatticeSplittings

namespace LatticeSplittings

open Submodule

variable {n : Type} [DecidableEq n] [Fintype n]

local notation "glZ" => GeneralLinearGroup.map (algebraMap ℤ ℂ)

-- From fit_mhs (OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedLift.Kindle)
public lemma adapt (M : MHS n) :
    ∃ (g : GL n ℤ) (w : n → ℤ),
      Adapted (fun k => (M.W k).map (glZ g).val.mulVecLin) w := by
  obtain ⟨a,ha⟩ := M.opposed.botW
  obtain ⟨z,hz⟩ := M.opposed.topW
  have bot : M.rationalWeight a = ⊥ := ((M.eq_rationalWeight_iff ..).mpr
    (by rw [ha,vecSpan_bot])).symm
  have top : M.rationalWeight z = ⊤ := ((M.eq_rationalWeight_iff ..).mpr
    (by rw [hz,vecSpan_top])).symm
  let b := Pi.basisFun ℚ n
  have hb : RespectsLattice (span ℤ (Set.range b)) b := rfl
  obtain ⟨c,w,hc,wt⟩ := Patch.adapted _ hb.isLattice M.mono_rationalWeight bot top b
  obtain ⟨S,hS⟩ := hb.changeBasis hc
  have col (i : n) : vecMap (algebraMap ℚ ℂ) (c i) = (glZ S).val *ᵥ Pi.single i 1 := by
    have hc (j) := congrArg (fun A => A j i) hS
    simp [b, Basis.toMatrix_apply] at hc
    rw [mulVec_single_one]
    ext j
    rw [vecMap_apply, ← hc]
    simp [GeneralLinearGroup.map]
  have eq : ((glZ S)⁻¹.val.mulVecLin) ∘ ((vecMap (algebraMap ℚ ℂ)) ∘ c) =
      Pi.basisFun ℂ n := by
    ext i : 1
    simp only [Function.comp_apply, col, mulVecLin_apply, gl_inv_mulVec_cancel]
    simp
  refine ⟨S⁻¹,w,fun k v => ?_⟩
  beta_reduce
  rw [← M.vecSpan_rationalWeight, wt, vecSpan_span, map_inv, map_span,
    ← Set.image_comp, ← Set.image_comp, Function.comp_assoc, eq, Basis.mem_span_image]
  simp [Set.subset_def]
  exact forall_congr' fun i => not_imp_comm.trans (by simp)

end LatticeSplittings

namespace LatticeSplittings

/-! Reading integral split bases, and comparison of lattices (all at
fixed rational coordinates). -/

@[expose] public section

variable {n m : Type} [DecidableEq n] [Fintype n] [Fintype m]

local notation "iq" => Int.castRingHom ℚ

omit [DecidableEq n] [Fintype m] in
lemma Integral.mul {v : n → ℚ} (hv : Integral v) (M : Matrix m n ℤ) :
    Integral (M.map iq *ᵥ v) := by
  obtain ⟨u, rfl⟩ := hv
  exact ⟨M *ᵥ u, funext fun i => RingHom.map_mulVec ..⟩

/-- Injection: intersection lattice. -/
lemma intersection {M : Matrix m n ℤ} {S : Matrix n m ℤ} (h : S * M = 1) (v : n → ℚ) :
    Integral (M.map iq *ᵥ v) ↔ Integral v := by
  refine ⟨fun h' => ?_, (·.mul M)⟩
  have := h'.mul S
  rwa [mulVec_mulVec, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero iq) (map_one iq), one_mulVec] at this

/-- Quotient: image lattice. -/
lemma image {M : Matrix n m ℤ} {S : Matrix m n ℤ} (h : M * S = 1) (v : n → ℚ) :
    Integral v ↔ ∃ u : m → ℚ, Integral u ∧ M.map iq *ᵥ u = v := by
  constructor
  · intro hv
    refine ⟨_, hv.mul S, ?_⟩
    rw [mulVec_mulVec, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero iq) (map_one iq), one_mulVec]
  · rintro ⟨u,hu,rfl⟩
    exact hu.mul M

omit [DecidableEq n] in
/-- Comparing lattices, via the transition matrix in either direction:
a fixed positive integer clears. -/
lemma denominator (M : Matrix n m ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ v : m → ℚ, Integral v → Integral (d • (M *ᵥ v)) := by
  obtain ⟨d,hd,B,h⟩ := rat_matrix_multiple M
  exact ⟨d,hd,fun v hv => by rw [← smul_mulVec, ← h]; exact hv.mul B⟩

end
end LatticeSplittings

public theorem LatticeSplittings.integral_splitting_laws : LatticeSplittings.IntegralSplittingLaws where
  split_mono := LatticeSplittings.split_mono
  split_epi := LatticeSplittings.split_epi
  intersection := LatticeSplittings.intersection
  image := LatticeSplittings.image
  adapt := LatticeSplittings.adapt

/-! Backing: real polarized flag contract. -/

public theorem antipodal_criterion : AntipodalCriterion := by
  intro n d f B F w
  exact ⟨fun h => ⟨h.1, h.conj_projector⟩, fun h => h.1.antipodal_of_conj_projector h.2⟩

namespace MonodromyWeights

open OAI.NumberTheory.Transcendence.MumfordTate.Spec

section

/-! Centered.respects and Centered.unique from
`PeriodRelations/Joint/Support/Filtration`; port to limit imports. -/

variable {K n : Type} [Field K] [Fintype n] [DecidableEq n]
  {N : Matrix n n K} {W W' : ℤ → Submodule K (n → K)}

/-- Additive intertwiners, used here on the same underlying pair (vector space, N). -/
theorem Centered.respects (h : Centered N W) (h' : Centered N W')
    (f : (n → K) →+ (n → K)) (hf : ∀ v, f (N *ᵥ v) = N *ᵥ f v) {i v} :
    v ∈ W i → f v ∈ W' i := by
  let P (j : ℤ) := ∀ v ∈ W j, f v ∈ W' j
  -- Work inwards from both ends simultaneously.
  have inward (j : ℕ) (h1 : P j) (h2 : P (-(j:ℤ)-1)) :
      P (j - (1:ℤ)) ∧ P (-(j:ℤ)) := by
    have hf' (v) : f (N ^ j *ᵥ v) = N ^ j *ᵥ f v := by
      clear h1 h2
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', ← mulVec_mulVec, hf, ih, mulVec_mulVec]
    constructor
    · intro v hv
      refine h'.inj j (h1 v (h.mono (by omega) hv)) ?_
      rw [← hf']
      exact h2 _ (h.mono (by omega) (h.lower_pow j hv))

    · intro v hv
      obtain ⟨u,hu,e⟩ := h.surj j hv
      have s := h2 _ e
      rw [map_sub, hf'] at s
      have t := h'.lower_pow j (h1 _ hu)
      exact sub_add_cancel (f v) _ ▸ (W' (-(j:ℤ))).add_mem
        (h'.mono (by omega) s) (h'.mono (by omega) t)
  obtain ⟨l,hl⟩ := h.lo
  obtain ⟨u,hu⟩ := h'.hi
  have both (j : ℕ) : P j ∧ P (-(j:ℤ)-1) := by
    let big := max ((max u (-l)).toNat) j
    suffices ∀ k ≤ big, P (k : ℕ) ∧ P (-(k:ℤ)-1) by exact this j (by omega)
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self =>
      constructor
      · intro v _
        apply h'.mono (show u ≤ big by omega)
        rw [hu]
        trivial
      · intro v hv
        have t : v ∈ W l := h.mono (by omega) hv
        rw [hl, Submodule.mem_bot] at t
        simp [t]
    | of_succ k hk ih =>
      have h3 := inward _ ih.1 ih.2
      convert h3 using 2 <;> omega
  suffices P i from this v
  cases i with
  | ofNat j => exact (both j).1
  | negSucc j => rw [show Int.negSucc j = -(j:ℤ)-1 by omega]; exact (both j).2

theorem Centered.unique (h : Centered N W) (h' : Centered N W') : W = W' :=
  le_antisymm (fun _ _ => h.respects h' (.id _) fun _ => rfl)
    (fun _ _ => h'.respects h (.id _) fun _ => rfl)

end

variable {n : Type} [DecidableEq n] [Fintype n] {N : Mat n}

lemma bot (t : ℕ) (hN : N ^ t = 0) {j : ℤ} (h : j ≤ -(t:ℤ)) : mw N j = ⊥ := by
  apply bot_unique
  rw [mw_le]
  intro a b hab x _
  rw [pow_eq_zero_of_le (by omega : t ≤ a) hN, zero_mulVec]
  exact Submodule.zero_mem _

lemma top (t : ℕ) (hN : N ^ (t+1) = 0) {j : ℤ} (h : (t:ℤ) ≤ j) : mw N j = ⊤ := by
  apply top_unique
  intro v _
  simpa using mem_mw (j := 0) (k := t) (a := j) (N := N) (v := v) (by omega) (by rw [hN, zero_mulVec])

lemma ker (j : ℕ) (x : n → ℂ) (hx : N ^ j *ᵥ x = 0) : x ∈ mw N ((j:ℤ)-1) := by
  cases j with
  | zero => simp_all
  | succ j =>
    simpa using mem_mw (j := 0) (k := j) (a := _) (N := N) (v := x) (le_refl _) (by simpa using hx)

lemma surjective (j : ℕ) (k i : ℤ) (h : k ≤ -(j:ℤ)) (hk : k + 2 * j ≤ i) :
    mw N k ≤ (mw N i).map (N ^ j).mulVecLin := by
  rw [mw_le]
  intro a b hab x hx
  have s : N ^ j * N ^ (a-j) = N ^ a := by rw [← pow_add]; congr 1; omega
  refine ⟨_, mem_mw (j := a-j) (k := b+j) (v := x) (by omega) ?_, by rw [mulVecLin_apply, mulVec_mulVec, s]⟩
  rw [show b+j+1=b+1+j by omega, pow_add, mulVec_mulVec, mul_assoc, s, ← mulVec_mulVec, hx]

lemma centered (hN : IsNilpotent N) : Centered N (mw N) where
  mono := mw_mono _
  lo := by obtain ⟨t,h⟩ := hN; exact ⟨_, bot _ h le_rfl⟩
  hi := by
    obtain ⟨t,h⟩ := hN
    exact ⟨_, top t (by rw [pow_succ, h, zero_mul]) le_rfl⟩
  lower := mw_lower
  inj j v _ hv := by
    obtain ⟨x,hx,e⟩ := surjective j _ ((j:ℤ)-1) (by omega) (by omega) hv
    simpa using Submodule.add_mem _ (ker j (v-x) (by rw [mulVec_sub]; exact sub_eq_zero.mpr e.symm)) hx
  surj j v hv := by
    obtain ⟨x,hx,e⟩ := surjective j _ j le_rfl (by omega) hv
    exact ⟨x,hx, sub_eq_zero.mpr e.symm ▸ Submodule.zero_mem _⟩

public theorem readsCentered_ok : ReadsCentered := by
  constructor
  · intro _ _ _ _ h _
    exact ⟨fun p => p.unique (centered h), fun e => e ▸ centered h⟩
  · intro _ _ _ j
    split
    · exact top 0 (by simp) (by omega)
    · exact bot 1 (by simp) (by omega)

end MonodromyWeights

end OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds
