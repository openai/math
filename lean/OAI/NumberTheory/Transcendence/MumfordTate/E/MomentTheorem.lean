module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.BaseDefs
public import OAI.NumberTheory.Transcendence.Groups.Moment
public import OAI.NumberTheory.Transcendence.MumfordTate.E.Orbit
import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
import OAI.NumberTheory.Transcendence.Groups.RSys.SubGroup
import OAI.NumberTheory.Transcendence.Groups.Group.Equations
import OAI.NumberTheory.Transcendence.Groups.VecSpan
import OAI.NumberTheory.Transcendence.MumfordTate.E.Recognition
import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# From orbits to equations and common group

Main lemma `TensorOrbit.conclusion`.
Given orbit certificates for tensor expressions, the qualitative
conclusions of Theorem E hold. Moreover we give explicit equations
from the certificate for a single vector in a tensor expression:
the input vector for a polynomial moment.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E

open Groups Matrix MvPolynomial

variable {Γ n : Type} [Group Γ] [DecidableEq n] [Fintype n]

/-- Tensor orbit hypothesis. -/
def TensorOrbit (ρ : Γ →* GL n ZHat) : Prop :=
  ∀ e : TensorExpr, OrbitIso (e.eval.comp ρ)

variable {ρ : Γ →* GL n ZHat}

lemma TensorOrbit.orbit (h : TensorOrbit ρ) : OrbitIso ρ :=
  h .x

/-! ## Minimal space -/

lemma piGroup_le {G : Subgroup (GL n ℂ)} (hc : ZClosed (G : Set (GL n ℂ)))
    (hd : DefinedOver ℚ (G : Set (GL n ℂ)))
    (hm : ∀ p γ, realize ρ p γ ∈ G) : piGroup ρ ≤ G :=
  zSubgroupClosureOver_minimal
    (Set.iUnion_subset fun p => Set.range_subset_iff.mpr (hm p)) hc hd

lemma piGroup_eval (e : TensorExpr) {g : GL n ℂ} (hg : g ∈ piGroup ρ) :
    e.eval g ∈ piGroup (e.eval.comp ρ) := by
  refine piGroup_le (G := Subgroup.comap e.eval (piGroup (e.eval.comp ρ)))
    ((piGroup_closed _).preimage e.regular_eval)
    ((piGroup_rational _).preimage (e.equivariant_eval _)) (fun p γ => ?_) hg
  rw [Subgroup.mem_comap, realize_apply, ← TensorExpr.map_eval]
  exact realize_mem_piGroup _ p γ

section

variable {v : n → ℤ} {d : ℕ} {W : Summand n}

lemma OrbitCert.stable_pi (h : OrbitCert ρ v W d) {g : GL n ℂ}
    (hg : g ∈ piGroup ρ) {x : n → ℂ} (hx : x ∈ W.over ℂ) :
    g.val *ᵥ x ∈ W.over ℂ := by
  have hw : DefinedOver ℚ (W.over ℂ : Set (n → ℂ)) :=
    fun σ _ _ hx => W.map_mem_over σ.toRingHom hx
  have hle : piGroup ρ ≤ glSubStabilizer (W.over ℂ) :=
    piGroup_le (zClosed_glSubStabilizer _) hw.glSubStabilizer fun p γ =>
      mem_glSubStabilizer.mpr fun _ hx => h.stable_map (ZHat.std p) γ hx
  exact mem_glSubStabilizer.mp (hle hg) hx

theorem OrbitCert.minimal (h : OrbitCert ρ v W d) : MinimalSpace ρ v (W.over ℚ) := by
  have hw := W.over_eq_span_map (algebraMap ℚ ℂ)
  refine ⟨⟨W.map_mem_over (Int.castRingHom ℚ) h.int_mem, ?_⟩, ?_⟩
  · unfold PiStable
    rw [← hw]
    exact fun g hg _ hx => h.stable_pi hg hx
  · rintro V ⟨hv, hs⟩
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    rw [← vecSpan_le_vecSpan_iff (algebraMap ℚ ℂ), vecSpan_eq_span, vecSpan_eq_span, ← hw, ← h.std_eq p]
    apply orbitAt_le
    intro γ
    refine hs (realize ρ p γ) (realize_mem_piGroup ρ p γ) _ ?_
    have := mem_vecSpan_of_mem (algebraMap ℚ ℂ) hv
    rw [vecSpan_eq_span] at this
    rwa [show vecMap (algebraMap ℚ ℂ) (Int.cast ∘ v) = Int.cast ∘ v by ext; simp] at this

end

/-! ## Moment equations -/

/-- Explicit list of equations: combine the polynomials of the moment
using dual summand coordinates (a basis of the annihilator). -/
def equations (μ : Moment n) (W : Summand μ.idx) (l : List ↥W.dual.s) :
    List (MvPolynomial (Bool × n × n) ℤ) :=
  l.map fun i => μ.expand (W.dual.incl.col i)

section

variable {R S : Type} [CommRing R] [CommRing S]
variable {μ : Moment n} {W : Summand μ.idx}

lemma span_equations {l : List ↥W.dual.s} (hl : ∀ i, i ∈ l) :
    spanEquations R (equations μ W l) = (W.dual.over R).map μ.expand := by
  rw [spanEquations, W.dual.over_eq_span, Submodule.map_span]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_ofPred_eq, equations, List.mem_map, hl, true_and, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, (μ.map_expand (Int.castRingHom R) (W.dual.incl.col i)).symm⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, μ.map_expand (Int.castRingHom R) (W.dual.incl.col i)⟩

/-- Given a family of points whose moment values span W,
a polynomial from a row vanishes iff the row annihilates W. -/
lemma vanishes_iff {ι : Type} [Algebra R S]
    (hi : Function.Injective (algebraMap R S))
    {a : ι → GL n S}
    (hspan : Submodule.span S (Set.range (μ.value ∘ a)) = W.over S)
    (v : μ.idx → R) :
    (∀ i, aeval (glEntries (a i)) (μ.expand v) = 0) ↔ v ∈ W.dual.over R := by
  simp only [Moment.aeval_expand]
  rw [← W.dual.map_mem_over_iff (algebraMap R S) hi, W.dual.mem_over_dual,
    W.dual_dual, ← hspan]
  constructor
  · intro h y hy
    rw [dotProduct_comm]
    have hs : Submodule.span S (Set.range (μ.value ∘ a)) ≤
        (dotProductBilin S S (algebraMap R S ∘ v)).ker :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr h)
    exact hs hy
  · intro h i
    rw [dotProduct_comm]
    exact h _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Completeness of a moment for degree b. -/
structure Complete (μ : Moment n) (b : ℕ) : Prop where
  works {T : Type} [CommRing T] (g : GL n T) : μ.Works g
  expands {T : Type} [CommRing T] (f : MvPolynomial (Bool × n × n) T) :
    (∃ v, μ.expand v = f) ↔ f.totalDegree ≤ b

lemma complete_full {t : List n} (ht : ∀ i, i ∈ t) (b : ℕ) :
    Complete (Moment.full t b) b :=
  ⟨fun g => Moment.works_full g t b, fun f => Moment.exists_expand_full_iff ht b f⟩

lemma Complete.equations {b : ℕ} (hc : Complete μ b)
    {l : List ↥W.dual.s} (hl : ∀ i, i ∈ l) {ι : Type} [Algebra R S]
    (hi : Function.Injective (algebraMap R S)) {a : ι → GL n S}
    (hspan : Submodule.span S (Set.range (μ.value ∘ a)) = W.over S)
    (f : MvPolynomial (Bool × n × n) R) :
    f ∈ spanEquations R (equations μ W l) ↔
      f.totalDegree ≤ b ∧ ∀ i, aeval (glEntries (a i)) f = 0 := by
  rw [span_equations hl, ← hc.expands]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨_, rfl⟩, (vanishes_iff hi hspan v).mpr hv⟩
  · rintro ⟨⟨v, rfl⟩, hv⟩
    exact ⟨v, (vanishes_iff hi hspan v).mp hv, rfl⟩

/-! ## Moment values span the certified space -/

structure MomentCert (ρ : Γ →* GL n ZHat) (b : ℕ)
    (μ : Moment n) (W : Summand μ.idx) (d : ℕ) : Prop where
  complete : Complete μ b
  orbit : OrbitCert (μ.e.eval.comp ρ) μ.input W d

namespace MomentCert

variable {b d : ℕ} (h : MomentCert ρ b μ W d)
include h

lemma span_of_orbitAt (f : ZHat →+* R)
    (hf : orbitAt (μ.e.eval.comp ρ) μ.input f = W.over R) :
    Submodule.span R (Set.range
      (μ.value ∘ ((GeneralLinearGroup.map f).comp ρ))) = W.over R := by
  rw [← hf, orbitAt]
  apply congrArg (Submodule.span R)
  apply congrArg Set.range
  funext γ
  rw [Function.comp_apply, MonoidHom.comp_apply,
    ← (h.complete.works _).input_eq, ← TensorExpr.map_eval]
  rfl

lemma span_realize (p : Nat.Primes) :
    Submodule.span ℂ (Set.range (μ.value ∘ realize ρ p)) = W.over ℂ :=
  h.span_of_orbitAt _ (h.orbit.std_eq p)

lemma span_pi :
    Submodule.span ℂ (Set.range (μ.value ∘ (piGroup ρ).subtype)) = W.over ℂ := by
  apply le_antisymm
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro g
    rw [Function.comp_apply, ← (h.complete.works _).input_eq]
    exact h.orbit.stable_pi (piGroup_eval _ g.prop)
      (W.map_mem_over (Int.castRingHom ℂ) h.orbit.int_mem)
  · rw [← h.span_realize ⟨2, Nat.prime_two⟩]
    exact Submodule.span_mono (Set.range_subset_iff.mpr
      (fun γ => ⟨⟨_, realize_mem_piGroup ρ _ γ⟩, rfl⟩))

lemma span_residual (p : Nat.Primes) (hp : ¬ p.val ∣ d)
    (k : Type) [Field k] [CharP k p.val] :
    Submodule.span k (Set.range (μ.value ∘ residualRep ρ p k)) = W.over k := by
  let u := (ZMod.castHom (dvd_refl p.val) k).comp PadicInt.toZMod
  apply h.span_of_orbitAt (u.comp (ZHat.proj p))
  apply h.orbit.eqAt
  · exact fun x hx => map_mem_orbitAt u (proj_mem_orbitAt p hx)
  · exact isUnit_iff_ne_zero.mpr (mt (CharP.cast_eq_zero_iff k p.val d).mp hp)

variable {l : List ↥W.dual.s}

lemma span (hl : ∀ i, i ∈ l) [Algebra R ℂ] (hi : Function.Injective (algebraMap R ℂ))
    (f : MvPolynomial (Bool × n × n) R) :
    f ∈ spanEquations R (equations μ W l) ↔
      f.totalDegree ≤ b ∧ f ∈ GLRelations R (piGroup ρ : Set (GL n ℂ)) := by
  rw [h.complete.equations hl hi h.span_pi, mem_GLRelations]
  exact and_congr_right' Subtype.forall

lemma residual_span (hl : ∀ i, i ∈ l) (p : Nat.Primes) (hp : ¬ p.val ∣ d)
    {k : Type} [Field k] [CharP k p.val] (f : MvPolynomial (Bool × n × n) k) :
    f ∈ spanEquations k (equations μ W l) ↔
      f.totalDegree ≤ b ∧ ∀ γ, eval (glEntries (residualRep ρ p k γ)) f = 0 := by
  rw [h.complete.equations hl (algebraMap k k).injective (h.span_residual p hp k)]
  simp [aeval_eq_eval]

theorem equationsCert (hl : ∀ i, i ∈ l) :
    EquationsCert ρ b d (equations μ W l) := by
  refine ⟨h.orbit.d_pos, h.span hl, ?_, h.residual_span hl⟩
  intro p hp k _ _ f hdeg hf
  have he := (h.residual_span hl p hp f).mpr ⟨hdeg, hf⟩
  refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ => add_mem)
    (fun a _ _ => Submodule.smul_of_tower_mem _ a) he
  rintro _ ⟨g, hg, rfl⟩
  apply Ideal.mem_map_of_mem
  refine ((h.span hl (FaithfulSMul.algebraMap_injective ℤ ℂ) g).mp ?_).2
  exact Submodule.subset_span ⟨g, hg, by
    rw [show Int.castRingHom ℤ = RingHom.id _ from Subsingleton.elim _ _, MvPolynomial.map_id]⟩

lemma relations_iff (p : Nat.Primes) (f : MvPolynomial (Bool × n × n) ℂ)
    (hf : f.totalDegree ≤ b) :
    f ∈ GLRelations ℂ (piGroup ρ : Set (GL n ℂ)) ↔
      ∀ γ, aeval (glEntries (realize ρ p γ)) f = 0 := by
  let l : List ↥W.dual.s := Finset.univ.toList
  have hl : ∀ i, i ∈ l := by simp [l]
  have hi := (algebraMap ℂ ℂ).injective
  refine (and_iff_right hf).symm.trans ?_
  rw [← h.span hl hi,
    h.complete.equations hl hi (h.span_realize p), and_iff_right hf]

end MomentCert
end

namespace TensorOrbit

variable (h : TensorOrbit ρ)
include h

lemma exists_cert (b : ℕ) : ∃ μ W d, MomentCert ρ b μ W d := by
  let t : List n := Finset.univ.toList
  let μ := Moment.full t b
  obtain ⟨W, d, hc⟩ := h μ.e μ.input
  exact ⟨μ, W, d, complete_full (by simp [t]) b, hc⟩

theorem relations_iff (p : Nat.Primes) (f : MvPolynomial (Bool × n × n) ℂ) :
    f ∈ GLRelations ℂ (piGroup ρ : Set (GL n ℂ)) ↔
      ∀ γ, aeval (glEntries (realize ρ p γ)) f = 0 := by
  obtain ⟨μ, W, d, hc⟩ := h.exists_cert f.totalDegree
  exact hc.relations_iff p f le_rfl

theorem zClosure_range (p : Nat.Primes) :
    zClosure (Set.range (realize ρ p)) = (piGroup ρ : Set (GL n ℂ)) := by
  have heq : GLRelations ℂ (Set.range (realize ρ p)) =
      GLRelations ℂ (piGroup ρ : Set (GL n ℂ)) := by
    refine Ideal.ext fun f => ?_
    rw [h.relations_iff p, mem_GLRelations, Set.forall_mem_range]
  ext g
  rw [mem_zClosure_iff_GLRelations, heq, ← mem_zClosure_iff_GLRelations,
    (piGroup_closed ρ).zClosure_eq]

theorem common : IsMonodromy ρ (piGroup ρ) := by
  refine ⟨piGroup_closed _, piGroup_rational _, fun p f => ?_⟩
  let := (Arith.Local.stdEmb p.val).toAlgebra
  rw [(piGroup_rational ρ).map_GLRelations ℚ_[p.val], ← comap_GLRelations _ ℂ,
    Ideal.mem_comap, h.relations_iff p]
  refine forall_congr' fun γ => ?_
  rw [aeval_map_algebraMap]
  change aeval (glEntries (GeneralLinearGroup.map
    (Algebra.ofId ℚ_[p.val] ℂ).toRingHom (localRep ρ p γ))) f = 0 ↔ _
  rw [aeval_glEntries_map, map_eq_zero, aeval_eq_eval]

theorem conclusion : Conclusion ρ := by
  refine ⟨h.common, ?_, h.orbit, OrbitCert.minimal, ?_⟩
  · intro G hG
    have heq : GLRelations ℚ (G : Set (GL n ℂ)) =
        GLRelations ℚ (piGroup ρ : Set (GL n ℂ)) :=
      (recognition.1 ρ).1.unique h.common ⟨2, Nat.prime_two⟩ _ (hG.padic _)
    refine SetLike.coe_injective (Set.ext fun g => ?_)
    rw [hG.closed.mem_iff_GLRelations hG.rational,
      (piGroup_closed ρ).mem_iff_GLRelations (piGroup_rational ρ), heq]
  · intro b
    obtain ⟨μ, W, d, hc⟩ := h.exists_cert b
    exact ⟨_, _, hc.equationsCert (l := Finset.univ.toList) (by simp)⟩

end TensorOrbit
end OAI.NumberTheory.Transcendence.MumfordTate.E
