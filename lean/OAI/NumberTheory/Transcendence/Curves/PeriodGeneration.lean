module

public import OAI.NumberTheory.Transcendence.Curves.PeriodSpec
public import OAI.NumberTheory.Transcendence.Curves.Paths.BasisSpec
public import OAI.NumberTheory.Transcendence.Curves.Scheme.ComponentSpec

import OAI.NumberTheory.Transcendence.Curves.Integrals.Holonomy
import OAI.NumberTheory.Transcendence.Curves.Connectivity
import Mathlib.Topology.Subpath

/-!
# Ordinary loop generation of curve periods

* For open-path words of length n, it suffices to have loop words at
  both endpoints through length n+1. Use the commutator calculation
  and rank at least two, following P6.
* Thus realize generators on covers by lifting paths twice: to the
  component; then off the finite union of punctured fibres. On covers
  apply the calculation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open KaehlerDifferential Analytic

namespace regularWord

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι : k →+* ℂ} {x y z : Sol ι A} [IsAnalyticCurve (Sol ι A)]

lemma trans (γ : πpath x y) (δ : πpath y z) (w) :
    regularWord (γ.trans δ) w =
      ∑ i ∈ Finset.range (w.length+1), regularWord δ (w.take i) * regularWord γ (w.drop i) := by
  simp only [regularWord, iteratedIntegral_trans, Series.sum_splits,
    List.length_map, List.map_take, List.map_drop]

lemma mem_of_spanning (F : IntermediateField qbar ℂ)
    (hx : ∀ a, x a ∈ F) (hy : ∀ a, y a ∈ F) (γ : πpath x y)
    {α : Type} {ω : α → Ω[A⁄k]}
    (hω : Submodule.span k (Set.range (fun a => classOf k A (ω a))) = ⊤)
    (n : ℕ) (h : ∀ w : List α, w.length ≤ n → regularWord γ (w.map ω) ∈ F)
    (l : List Ω[A⁄k]) (hl : l.length ≤ n) : regularWord γ l ∈ F := by
  let M : AddSubgroup (πpath x y → ℂ) := {
    carrier := {f | f γ ∈ F}
    zero_mem' := zero_mem F
    add_mem' := fun hx hy => F.add_mem hx hy
    neg_mem' := fun hx => F.neg_mem hx }
  exact regularPathFn_mem M (fun a _ ha => F.mul_mem (hx a) ha) (fun a _ ha => F.mul_mem (hy a) ha)
    hω n h l hl

open Path.Homotopic.Quotient

private lemma comm_term (F : IntermediateField qbar ℂ) (p : πpath x y)
    (l : List Ω[A⁄k])
    (hx : ∀ γ : πpath x x, ∀ w, w.length ≤ l.length + 2 → regularWord γ w ∈ F)
    (hy : ∀ γ : πpath y y, ∀ w, w.length ≤ l.length + 2 → regularWord γ w ∈ F)
    (hp : ∀ w, w.length ≤ l.length → regularWord p w ∈ F)
    (γ : πpath x x) (a b) :
    regularWord p (a::l) * regularWord γ [b] -
      regularWord γ [a] * regularWord p (l ++ [b]) ∈ F := by
  let δ := p.symm.trans (γ.trans p)
  let w := (a::l) ++ [b]
  have len : w.length = l.length + 2 := by simp [w]
  have eq : γ.trans p = p.trans δ := by rw [← trans_assoc, trans_symm, refl_trans]
  have ea : regularWord γ [a] = regularWord δ [a] := by
    have : regularWord (γ.trans p) [a] = regularWord (p.trans δ) [a] := by rw [eq]
    rwa [single_trans, single_trans, add_comm, add_right_inj] at this
  have h₁ : regularWord (γ.trans p) w - regularWord p w -
      regularWord p (a::l) * regularWord γ [b] ∈ F := by
    rw [trans, Finset.sum_range_succ, List.take_length, List.drop_length, nil, mul_one,
      add_sub_cancel_right, len, Finset.sum_range_succ,
      show w.take (l.length+1) = a::l by simp [w],
      show w.drop (l.length+1) = [b] by simp [w],
      add_sub_cancel_right]
    refine sum_mem fun i hi => ?_
    rw [Finset.mem_range] at hi
    exact mul_mem (hp _ (by rw [List.length_take]; omega))
      (hx _ _ (by rw [List.length_drop]; omega))
  have h₂ : regularWord (p.trans δ) w - regularWord p w -
      regularWord γ [a] * regularWord p (l ++ [b]) ∈ F := by
    rw [trans, Finset.sum_range_succ', List.take_zero, List.drop_zero, nil, one_mul,
      add_sub_cancel_right, len, Finset.sum_range_succ',
      show w.take 1 = [a] from rfl, show w.drop 1 = l ++ [b] from rfl,
      ea, add_sub_cancel_right]
    exact sum_mem fun i _ => mul_mem (hy _ _ (by rw [List.length_take]; omega))
      (hp _ (by rw [List.length_drop]; omega))
  rw [eq] at h₁
  simpa using sub_mem h₂ h₁

private lemma proportional {ι : Type*} (F : IntermediateField qbar ℂ)
    {f g : ι → ℂ} (hf : ∀ i, f i ∈ F) (hg : ∀ i, g i ∈ F)
    {u v : ℂ} (hu : u ∉ F) (h : ∀ i, u * g i - f i * v ∈ F) :
    ∃ c : ℂ, ∀ i, c * f i = g i := by
  have key (z) (hz : z ∈ F) (h : u * z ∈ F) : z = 0 := by
    by_contra hn
    exact hu ((mul_div_cancel_right₀ u hn) ▸ div_mem h hz)
  by_cases hf' : ∀ i, f i = 0
  · exact ⟨0, fun i => (zero_mul _).trans (key _ (hg i) (by simpa [hf'] using h i)).symm⟩
  obtain ⟨j,hj⟩ := not_forall.mp hf'
  refine ⟨g j / f j, fun i => ?_⟩
  rw [div_mul_eq_mul_div, div_eq_iff hj, ← sub_eq_zero]
  refine key _ (sub_mem (mul_mem (hg j) (hf i)) (mul_mem (hg i) (hf j))) ?_
  convert sub_mem (mul_mem (h j) (hf i)) (mul_mem (h i) (hf j)) using 1
  ring

open TensorProduct

/-- Open-path recovery by commutators. -/
theorem mem_of_loops [Perfect] [SmoothCurve k A] [ConnectedSpace (Sol ι A)]
    (F : IntermediateField qbar ℂ)
    (hr : 2 ≤ Module.finrank ℂ (LoopChar x)) (p : πpath x y)
    (w : List Ω[A⁄k])
    (hx : ∀ γ : πpath x x, ∀ l, l.length ≤ w.length+1 → regularWord γ l ∈ F)
    (hy : ∀ γ : πpath y y, ∀ l, l.length ≤ w.length+1 → regularWord γ l ∈ F) :
    regularWord p w ∈ F := by
  induction w using WellFounded.induction (measure List.length).wf with
  | h w ih =>
    cases w with
    | nil => rw [nil]; exact one_mem _
    | cons a l =>
      rw [List.length_cons] at hx hy
      have hp (u) (hu : u.length ≤ l.length) : regularWord p u ∈ F :=
        ih u (Nat.lt_succ_of_le hu)
          (fun γ v h => hx γ v (by omega)) (fun γ v h => hy γ v (by omega))
      by_contra bad
      let := ι.toAlgebra
      obtain ⟨e,he⟩ := Perfect.equiv_exists x
      let f := e (1 ⊗ₜ[k] classOf k A a)
      refine not_le_of_gt (show 1 < _ from hr) (finrank_le_one f fun g => ?_)
      obtain ⟨g,rfl⟩ := e.surjective g
      induction g with
      | add g h hg hh =>
        obtain ⟨u,hu⟩ := hg
        obtain ⟨v,hv⟩ := hh
        exact ⟨u+v, by rw [add_smul, hu, hv, map_add]⟩
      | tmul z r =>
        obtain ⟨b,rfl⟩ := classOf_surjective k A r
        obtain ⟨c,hc⟩ := proportional F
          (fun γ => hx γ [a] (by simp)) (fun γ => hx γ [b] (by simp)) bad
          (fun γ => comm_term F p l hx hy hp γ a b)
        have heq : c • f = e (1 ⊗ₜ[k] classOf k A b) := by
          ext γ
          simp only [f, LoopChar.smul_apply, he, hc]
        exact ⟨z * c, by rw [mul_smul, heq, ← map_smul, smul_tmul', smul_eq_mul, mul_one]⟩

end regularWord

open Topology

/-- A component inclusion is surjective on path classes. -/
lemma paths_component {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (hf : IsEmbedding f) (z : Y) (hz : Set.range f = pathComponent z) :
    ConnectedSpace X ∧ ∀ x y, Function.Surjective (fun γ : πpath x y => γ.map f) := by
  constructor
  · rw [hf.toHomeomorph.connectedSpace_iff, ← isConnected_iff_connectedSpace, hz]
    exact isPathConnected_pathComponent.isConnected
  intro x y
  rintro ⟨p⟩
  have h : Joined z (f x) := (Set.ext_iff.mp hz _).mp (Set.mem_range_self _)
  have hall (t) : p t ∈ Set.range f := by
    rw [hz]
    exact h.trans ⟨(p.subpath 0 t).cast p.source.symm rfl⟩
  choose q hq using hall
  let r : Path x y := ⟨⟨q, hf.continuous_iff.mpr (p.continuous.congr (fun t => (hq t).symm))⟩,
    hf.injective ((hq 0).trans p.source), hf.injective ((hq 1).trans p.target)⟩
  exact ⟨.mk r, congrArg (fun q => Path.Homotopic.Quotient.mk q) (Path.ext (funext hq))⟩

lemma restrict_algebraic {A B : Type} [CommRing A] [CommRing B]
    [Algebra qbar A] [Algebra qbar B] [Algebra A B] [IsScalarTower qbar A B]
    (s : A) [IsLocalization.Away s B] {y : Sol (algebraMap qbar ℂ) B}
    (hy : ∀ a, y.restrict A a ∈ qbar) (b : B) : y b ∈ qbar := by
  obtain ⟨⟨a,t⟩,h⟩ := IsLocalization.surj (Submonoid.powers s) b
  change b * _ = _ at h
  have h' := congrArg y h
  rw [map_mul] at h'
  rw [(eq_div_iff ((IsLocalization.map_units B t).map y).ne_zero).mpr h']
  exact div_mem (hy _) (hy _)

attribute [local instance] analyticCurve
local notation "ι" => algebraMap qbar ℂ

theorem exists_cover_of_period [CurveTopo] [CurveConn] [CurveComponents]
    [IteratedComparison] {z} (hz : z ∈ periods) :
    ∃ L : Line qbar, 2 ≤ (L.poles ι).card ∧ ∃ B : Cover L, GeoConn qbar B ∧
      ∃ x y : Sol ι B, (∀ a, x a ∈ qbar) ∧ (∀ a, y a ∈ qbar) ∧
        ∃ (p : πpath x y), ∃ w, z = regularWord p w := by
  classical
  obtain ⟨A,_,_,_,x,y,hx,hy,p,w,rfl⟩ := (IteratedComparison.mem_periods_iff z).mp hz
  -- Connected component.
  obtain ⟨e,-,he⟩ := CurveComponents.cut x
  let C := Localization.Away e
  have hr : Set.range (Sol.restrict A (B := C)) = pathComponent x := by
    rw [Sol.range_restrict_away e]
    ext y
    exact isUnit_iff_ne_zero.trans (he y)
  obtain ⟨hc,hp⟩ := paths_component (Sol.restrictC A)
    (Sol.isOpenEmbedding_restrict_away C e).isEmbedding x hr
  obtain ⟨u,rfl⟩ := (Set.ext_iff.mp hr x).mpr (Joined.refl x)
  obtain ⟨v,rfl⟩ := (Set.ext_iff.mp hr y).mpr ⟨Quotient.out p⟩
  obtain ⟨p,rfl⟩ := hp u v p
  erw [regularWord.restrict p]
  -- Finite projection.
  obtain ⟨P,hP⟩ := exists_projection_through ι {u,v}
  obtain ⟨x,rfl⟩ := hP u (by simp)
  obtain ⟨y,rfl⟩ := hP v (by simp)
  obtain ⟨p,rfl⟩ := P.surjective_path ι x y p
  erw [regularWord.restrict p]
  exact ⟨P.L,P.two_le_poles ι,P.B,
    (CurveConn.iff_connected _ ι).mpr ((P.connected_iff ι).mpr hc),x,y,
    restrict_algebraic P.s (restrict_algebraic e hx),
    restrict_algebraic P.s (restrict_algebraic e hy),
    p,_,rfl⟩

theorem OrdinaryLoopField.assemblyStep [CurveTopo] [CurveConn] [CurveComponents]
    [Perfect] [FreeCover] [IteratedComparison] : OrdinaryLoopField where
  upper := regularWord.mem_periodField
  lower F h := by
    refine IntermediateField.adjoin_le_iff.mpr (fun z hz => ?_)
    obtain ⟨L,hL,B,hB,x,y,hx,hy,p,w,rfl⟩ := exists_cover_of_period hz
    have := hB.connected ι
    obtain ⟨β,_,⟨b⟩,-⟩ := FreeCover.basis_card B ι
    have hr : 2 ≤ Module.finrank ℂ (LoopChar x) := by
      rw [b.finrank_loopChar]
      exact hL.trans b.card_poles_le
    have loop (z : Sol ι B) (hz : ∀ a, z a ∈ qbar) (γ : πpath z z)
        (l : List Ω[B⁄qbar]) : regularWord γ l ∈ F := by
      obtain ⟨α,_,ω,hω,hh⟩ := h L hL B hB z hz l.length
      have hz' (a) : z a ∈ F := F.algebraMap_mem ⟨_,hz a⟩
      exact regularWord.mem_of_spanning F hz' hz' γ hω _ (hh γ) l le_rfl
    exact regularWord.mem_of_loops F hr p w
      (fun γ l _ => loop x hx γ l) (fun γ l _ => loop y hy γ l)

end OAI.NumberTheory.Transcendence.Curves
