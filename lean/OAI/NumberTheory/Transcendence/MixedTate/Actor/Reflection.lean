module

import OAI.NumberTheory.Transcendence.Curves.GM.Galois
import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc
import OAI.NumberTheory.Transcendence.Shared.DenseNF
import Mathlib.Analysis.Calculus.Deriv.Star
public import OAI.NumberTheory.Transcendence.MixedTate.Actor.Transfer
public import OAI.NumberTheory.Transcendence.MixedTate.LoopD.Qual
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Systems

/-!
# Complex conjugation and extending specialization to the full group

Path frames admit a direct reflection compatibility: complex conjugation
in the profinite Galois action is integral and realizes actual conjugation
on the periods. This lets us use transfer over a dense quadratic extension
to get specializations for all Galois elements over ℚ.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open scoped ComplexConjugate

namespace Curves

abbrev barGal : Gal(ℂ/ℚ) := Complex.conjAe.restrictScalars ℚ

theorem bar_apply (z : ℂ) : barGal z = conj z := rfl

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
variable {ι κ : k →+* ℂ} (e : ∀ a, conj (ι a) = κ a)

def reflectSol (e : ∀ a, conj (ι a) = κ a) : C(Sol ι A, Sol κ A) :=
  ⟨Sol.conj barGal e, (Sol.continuous_iff _).mpr fun a =>
    Complex.continuous_conj.comp (Sol.continuous_apply a)⟩

@[simp] theorem reflectSol_apply (x : Sol ι A) (a) :
    reflectSol e x a = conj (x a) := rfl

variable {x y : Sol ι A}

theorem ProPath.GalRel.reflect (p : ProPath x y) :
    ProPath.GalRel barGal p (p.map (reflectSol e)) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun B u u' h => ?_⟩
  let v : B.Fiber (reflectSol e y) :=
    Sol.conj barGal (fun _ => rfl) (B.tr p u)
  suffices k : B.tr (p.map (reflectSol e)) u' = v from k.symm ▸ fun _ => rfl
  obtain ⟨q, hq⟩ := (B.tr_eq_iff p u _).mp rfl
  refine (B.tr_eq_iff ..).mpr ⟨(q.map (reflectSol e)).cast (Sol.ext fun a => (h a).symm)
    (Sol.ext fun _ => rfl), ?_⟩
  erw [ProPath.map_cast, ← ProPath.map_comp, ProPath.map_congr q
    (f := (B.proj κ).comp (reflectSol e))
    (g := (reflectSol e).comp (B.proj ι)) (fun z => Sol.ext fun _ => rfl),
    ProPath.map_comp, hq, ProPath.map_cast, ProPath.cast_cast, ProPath.cast_cast]

open Analytic KaehlerDifferential

variable {p : ℂ → Sol ι A} {z : ℂ}

open Filter Topology in
theorem reflect_hol (hp : HolAt p z) :
    HolAt (fun w => reflectSol e (p (conj w))) (conj z) := by
  apply Sol.regAt_iff.mpr
  have h : ∀ᶠ y in 𝓝 (conj z), HolAt p (conj y) :=
    (show Tendsto conj (𝓝 (conj z)) (𝓝 z) by
      simpa using Complex.continuous_conj.tendsto (conj z)).eventually hp.eventually
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy a
  apply holAt_of_analyticAt
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [hy] with w hw
  simpa only [starRingEnd_self_apply] using! (analytic_eval hw a).differentiableAt.conj_conj

theorem reflect_eval (hp : HolAt p z) (ω : Ω[A⁄k]) :
    (oneForm κ ω).eval (fun w => reflectSol e (p (conj w))) (conj z) =
    conj ((oneForm ι ω).eval p z) := by
  induction ω using differential_induction with
  | d a =>
    rw [oneForm_eval_D _ (reflect_hol e hp), oneForm_eval_D _ hp]
    exact (analytic_eval hp a).differentiableAt.hasDerivAt.conj_conj.deriv
  | add _ _ ih jh => simp [ih, jh]
  | smul a _ ih => simp [oneForm_eval_smul, ih]

variable [IsAnalyticCurve (Sol ι A)] [IsAnalyticCurve (Sol κ A)]

theorem reflect_integral (l : List Ω[A⁄k]) (γ : πpath x y) :
    conj (iteratedIntegral (γ.map (reflectSol e)) (l.map (oneForm κ))) =
    iteratedIntegral γ (l.map (oneForm ι)) := by
  induction l generalizing y with
  | nil => simp
  | cons ω l ih =>
    rw [List.map_cons, List.map_cons]
    refine PathFn.unique
      (fun _ δ => conj (iteratedIntegral (δ.map (reflectSol e))
        (oneForm κ ω :: l.map (oneForm κ))))
      (fun _ δ => iteratedIntegral δ (oneForm ι ω :: l.map (oneForm ι)))
      (by simp) ?_ γ
    intro y δ
    refine ⟨_, ?_, iteratedIntegral_deriv_cons ..⟩
    obtain ⟨g, ⟨U, hU, h⟩, hd⟩ :=
      iteratedIntegral_deriv_cons (δ.map (reflectSol e)) (oneForm κ ω) (l.map (oneForm κ))
    refine ⟨fun z => conj (g (reflectSol e z)), ⟨_, (reflectSol e).continuous.continuousAt.preimage_mem_nhds hU, ?_⟩, ?_⟩
    · intro z p hp
      beta_reduce
      rw [πpath.map_trans]
      exact congrArg conj (h (p.map (reflectSol e).continuous) hp)
    · intro p z hy hp
      have h' := (hd (by simp [hy]) (reflect_hol e hp)).conj_conj
      simpa [Function.comp_def, reflect_eval e hp, ih] using h'

end

open KaehlerDifferential Matrix Series

attribute [local instance] analyticCurve

/-- Betti matrix for complex conjugation is integral and realizes
the period comparison reflection, also when moving embeddings. -/
theorem reflect_matrix
    [CurveTopo] [Perfect] [ProGalois]
    {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι κ : k →+* ℂ}
    {α : Type} [Finite α] [DecidableEq α]
    (b : PathBasis (Sol ι A) α) (b' : PathBasis (Sol κ A) α)
    {ω : α → Ω[A⁄k]} (h : IsFormBasis ω)
    {x y : Sol ι A} {x' y' : Sol κ A}
    (hx : Sol.Conj barGal x x') (hy : Sol.Conj barGal y y') (n : ℕ) :
    ∃ Z : Matrix (Word α n) (Word α n) ℤ,
      (b.galMatrix n b' x y x' y' barGal).val = Z.map (Int.castRingHom _) ∧
      (b.compGL ω n x y).val.map conj = (b'.compGL ω n x' y').val * Z.map (Int.castRingHom _) := by
  have e : ∀ a, conj (ι a) = κ a := hx.base
  have ex : reflectSol e x = x' := Sol.ext hx
  have ey : reflectSol e y = y' := Sol.ext hy
  subst x' y'
  let Z := toMatrix (b.push ℤ n b' (reflectSol e) x y)
  have mapZ (R : Type) [CommRing R] :
      Z.map (Int.castRingHom R) = toMatrix (b.push R n b' (reflectSol e) x y) :=
    (toMatrix_map_iff ..).mpr (fun _ => b.map_push ..)
  refine ⟨Z, ?_, ?_⟩ <;> rw [mapZ] <;> apply b.matrix_ext x y
  · intro p
    rw [toMatrix_mulVec, b.push_betti]
    simpa using b.galMatrix_proBetti n b' (.reflect e (ProPath.of p))
  · intro p
    have he : conj ∘ (b.betti ℂ n p).coeff = (b.betti ℂ n p).coeff :=
      by rw [show conj ∘ _ = (Series.map conj (b.betti ℂ n p)).coeff from
          funext (fun i => by simp only [Function.comp_apply, coeff_eq, Series.map_apply]), b.map_betti]
    funext w
    rw [←mulVec_mulVec, toMatrix_mulVec, b.push_betti, b'.compGL_betti h,
      ←he, ←RingHom.map_mulVec, b.compGL_betti h,
      regularHolonomy_coeff, regularHolonomy_coeff,
      regularWord, regularWord, ←reflect_integral e _ p, starRingEnd_self_apply]

end Curves

namespace MixedTate.Hoffman.Arithmetic

open Curves Drive Matrix

abbrev Q : IntermediateField ℚ ℂ := ⊥

open Arith.Local

abbrev Gamma := ↥(GK Q)

def gamma (s : GQ) : Gamma := ⟨s, by simp [Q, GK_bot]⟩

def bar : Gamma := gamma (galRes barGal)

def two : Nat.Primes := ⟨2, Nat.prime_two⟩

def emb : ℤ_[2] →+* ℂ := stdEmbInt two

variable {K : IntermediateField ℚ ℂ}
variable {ι ι' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']

/-- All joint periods specialize by right Galois action. -/
def Arrows (V : Vertex K ι) (s : GK K) (G : Graph) : Prop :=
  ∀ i j, G.edge (V.P.val i j) ((V.P * V.galC two s).val i j)

theorem arrows_joint [NumberField K] [Drive.Closure]
    (V : Vertex K ι) (V' : Vertex K ι')
    (h : V.Ready False) (h' : V'.Ready False)
    (hc : Continuous V.gal) (hc' : Continuous V'.gal)
    (d : LoopD.DQual) (s : GK K) :
    ∃ G, Arrows V s G ∧ Arrows V' s G := by
  obtain ⟨G, hG⟩ := Graph.exists_of_rel (fun p hp => d.rat (V.sum V') (h.sum h')
    (Vertex.continuous_gal_sum hc hc') p hp two emb s)
  have ha : Arrows (V.sum V') s G := fun i j => hG (i, j)
  unfold Arrows at ha
  rw [Vertex.sum_P, Vertex.sum_galC, ←map_mul] at ha
  exact ⟨G, fun i j => ha (.inl i) (.inl j), fun i j => ha (.inr i) (.inr j)⟩

def Reflects (V : Vertex Q ι) : Prop :=
  Arrows V bar Graph.starGraph ∧
    ∀ i j, ∃ z : ℤ, (V.galC two bar).val i j = z

theorem Reflects.bar_right {V : Vertex Q ι} (r : Reflects V)
    {s : Gamma} {G : Graph} (h : Arrows V s G) :
    Arrows V (s * bar) G.preStar := by
  intro i j
  rw [map_mul, ←mul_assoc]
  change G.edge (conj _) _
  rw [show conj _ = _ from r.1 i j]
  rw [Units.val_mul, Units.val_mul]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine G.sum _ fun k => G.mul (h i k) ?_
  obtain ⟨z, hz⟩ := r.2 k j
  rw [hz]
  exact G.int z

theorem reflects_frame [CurveTopo] [Perfect] [ProGalois]
    {A : Type} [CommRing A] [Algebra Q A] [SmoothCurve Q A]
    {α : Type} [Finite α] [DecidableEq α] (F : PathFrame Q A α) (n : ℕ) :
    Reflects (F.vertex n) := by
  obtain ⟨Z, hg, hp⟩ := reflect_matrix F.b F.b F.basis
    (F.x.conj_extend_fixed bar.property) (F.y.conj_extend_fixed bar.property) n
  have h : ((F.vertex n).galC two bar).val = Z.map (Int.castRingHom _) := by
    ext
    rw [Vertex.galC_apply, GeneralLinearGroup.map_apply, PathFrame.vertex_gal,
      PathBasis.gal_apply (σ := barGal) _ _ _ _ _ rfl, hg]
    simp
  refine ⟨fun i j => ?_, fun i j => ⟨Z i j, by rw [h]; rfl⟩⟩
  rw [Units.val_mul, h]
  exact congrFun (congrFun hp i) j

/-- Rational specialization input. Allow acquiring readiness only
after complexification of the rational base. -/
structure Primed (V : Vertex Q ι) : Prop where
  reflection : Reflects V
  cont : Continuous V.gal
  dense_ready (K : IntermediateField ℚ ℂ) [NumberField K] (hK : Dense (K : Set ℂ)) :
    (V.baseChange (show Q ≤ K from bot_le)).Ready False

theorem primed_cover [CurveTopo] [Perfect] [ProGalois] [CoverReady False]
    {L : Line Q} (A : Cover L) {α : Type} [Finite α] [DecidableEq α]
    (F : PathFrame Q A α) (n : ℕ) :
    Primed (F.vertex n) where
  reflection := reflects_frame F n
  cont := F.continuous_gal n
  dense_ready K _ hK := by
    have h : Q ≤ K := bot_le
    let := (IntermediateField.inclusion h).toRingHom.toAlgebra
    rw [←PathFrame.vertex_baseChange]
    exact CoverReady.ready hK (A.tensor K) (F.baseChange h) n

private theorem primed_dense [Drive.Closure] [NumberField K] (hK : Dense (K : Set ℂ))
    {V : Vertex Q ι} {V' : Vertex Q ι'} (h : Primed V) (h' : Primed V')
    (d : LoopD.DQual) {s : Gamma} (hs : s.val ∈ GK K) :
    ∃ G, Arrows V s G ∧ Arrows V' s G :=
  arrows_joint _ _ (h.dense_ready K hK) (h'.dense_ready K hK)
    (Vertex.continuous_gal_baseChange h.cont _) (Vertex.continuous_gal_baseChange h'.cont _)
    d ⟨s.val, hs⟩

open IntermediateField Complex in
theorem primed_transfer [Drive.Closure]
    {V : Vertex Q ι} {V' : Vertex Q ι'} (h : Primed V) (h' : Primed V')
    (d : LoopD.DQual) (s : Gamma) :
    ∃ G, Arrows V s G ∧ Arrows V' s G ∧ (s = bar → G.Conjugates) := by
  by_cases e : s = bar
  · subst s
    exact ⟨_, h.reflection.1, h'.reflection.1, fun _ _ => rfl⟩
  suffices ∃ G, Arrows V s G ∧ Arrows V' s G by simpa [e]
  obtain ⟨u, hu⟩ := galRes_surjective s.val
  let L := ℚ⟮I⟯
  have : NumberField L := by
    have : FiniteDimensional ℚ L := adjoin.finiteDimensional (by
      apply IsIntegral.of_pow (n := 2) (by decide)
      rw [I_sq]
      exact isIntegral_one.neg)
    exact NumberField.of_module_finite ℚ _
  have hd : Dense (L : Set ℂ) := dense_of_I_mem (mem_adjoin_simple_self _ _)
  have mem (v : Gal(ℂ/ℚ)) (hv : v I = I) : galRes v ∈ GK L := by
    have ev : v.toAlgHom.comp L.val = L.val := by
      apply adjoin_algHom_ext
      simpa using hv
    rw [galRes_mem_GK]
    exact fun x hx => DFunLike.congr_fun ev ⟨x, hx⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show u I ^ 2 = I ^ 2 by rw [←map_pow, I_sq]; simp)
    with eu|eu
  · exact primed_dense hd h h' d (hu ▸ mem u eu)
  · have he : (s*bar⁻¹ : Gamma).val ∈ GK L := by
      change s.val * (galRes barGal)⁻¹ ∈ _
      rw [← hu, ← map_inv, ← map_mul]
      apply mem
      have ei : barGal⁻¹ I = -I := by
        apply barGal.injective
        rw [show barGal (barGal⁻¹ I) = I from barGal.apply_symm_apply _, bar_apply, map_neg, conj_I, neg_neg]
      change u (barGal⁻¹ I) = I
      rw [ei, map_neg, eu, neg_neg]
    obtain ⟨G, hG, hG'⟩ := primed_dense hd h h' d he
    rw [← inv_mul_cancel_right s bar]
    exact ⟨_, h.reflection.bar_right hG, h'.reflection.bar_right hG'⟩

/-- Cyclotomic and graph data available uniformly for transfer. -/
structure Scaling where
  char : Gamma →* ℤ_[2]
  cont : Continuous char
  neg : char bar = -1
  five : ∃ s, char s = 5
  transfer {ι : Type} [DecidableEq ι] [Fintype ι] (V : Vertex Q ι)
      (h : Primed V) (s : Gamma) :
      ∃ G, Arrows V s G ∧ G.edge period (emb (char s) * period) ∧
        (s = bar → G.Conjugates)

private def cyclo : Gamma →* ℤ_[2] :=
  (Units.coeHom _).comp ((cycQ 2).comp (GK Q).subtype)

variable [CurveTopo] [Perfect] [ProGalois] [FreeLine] [Drive.Closure] [CoverReady False]

omit [Drive.Closure] in
private theorem tate_vertex :
    ∃ V : Vertex Q (Word Unit 1), Primed V ∧
      ∀ (s : Gamma) (G : Graph), Arrows V s G →
        G.edge period (emb (cyclo s) * period) := by
  let L : PadicLogarithms.LogData Q Unit := {
    alpha := fun _ => 1
    mem := fun _ => Q.one_mem
    ell := fun _ => 0
    exp_ell := by simp
  }
  obtain ⟨F, -, -, -, hp, hg⟩ := GM.exists_frame L () (by intro; rfl)
  refine ⟨F.vertex 1, primed_cover (Cover.unit (GM.line Q)) F 1, ?_⟩
  intro s G h
  have cyc : ZHat.proj two (((F.vertex 1).gal s).val GM.letter GM.letter) = cyclo s := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    change _ = PadicInt.toZModPow n (cycQ 2 s.val).val
    erw [← RingHom.comp_apply, ZHat.eq_mod (2^n) ((PadicInt.toZModPow n).comp (ZHat.proj two)), cycQ_toZModPow]
    erw [← GeneralLinearGroup.map_apply, hg]
    simp
  have edge := h GM.letter GM.letter
  rw [hp, Units.val_mul, mul_apply, Finset.sum_eq_single GM.letter] at edge
  · rw [GM.matrix_apply, Vertex.galC_apply, GeneralLinearGroup.map_apply, RingHom.comp_apply, cyc,
      mul_comm] at edge
    exact edge
  · intro i _ hi
    cases i using GM.casesWord
    · exact absurd rfl hi
    · simp [GM.matrix_apply, L]
  · simp

omit [CurveTopo] [Perfect] [ProGalois] [FreeLine] [Drive.Closure] [CoverReady False] in
theorem emb_injective : Function.Injective emb := stdEmbInt_injective _

theorem scaling (d : LoopD.DQual) : Nonempty Scaling := by
  obtain ⟨T, p, tate⟩ := tate_vertex
  refine ⟨⟨cyclo, ?_, ?_, ?_, ?_⟩⟩
  · exact Units.continuous_val.comp ((continuous_cycQ 2).comp continuous_subtype_val)
  · have e : conj period = emb (cyclo bar) * period :=
      tate bar Graph.starGraph p.reflection.1
    apply emb_injective
    apply mul_right_cancel₀ (show period ≠ 0 from tatePeriod_ne_zero)
    rw [← e]
    simp [period, map_ofNat]
  · -- as in Arith.Local.KW
    have h : IsUnit ((5 : ℕ) : ℤ_[2]) :=
      PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (by decide))
    obtain ⟨s, hs⟩ := cycQ_surjective 2 h.unit
    refine ⟨gamma s, ?_⟩
    change (cycQ 2 s).val = 5
    rw [hs, h.unit_spec]
    norm_num
  · intro ι _ _ V h s
    obtain ⟨G, hv, ht, hc⟩ := primed_transfer h p d s
    exact ⟨G, hv, tate s G ht, hc⟩

end MixedTate.Hoffman.Arithmetic

end OAI.NumberTheory.Transcendence
