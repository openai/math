module

public import OAI.NumberTheory.Langlands.AG.QC.ChartExtend
public import OAI.NumberTheory.Langlands.AG.AffineLocus
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Local clearing of denominators
-/

public section

open CategoryTheory Filter

namespace OAI.NumberTheory.Langlands

section

variable {R S M N : Type} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  {f : M →ₛₗ[algebraMap R S] N}

lemma IsBC.clear_localization (h : IsBC f) (a : R) [IsLocalization.Away a S] :
    (∀ v : N, ∃ (m : ℕ) (u : M), f u = algebraMap R S (a^m) • v) ∧
    (∀ u : M, f u = 0 → ∃ m : ℕ, a^m • u = 0) := by
  let := Module.compHom N (algebraMap R S)
  let : IsScalarTower R S N := .of_algebraMap_smul (fun _ _ ↦ rfl)
  let g := ofSL f
  have : IsLocalizedModule (Submonoid.powers a) g :=
    (isLocalizedModule_iff_isBaseChange _ S _).mpr (isBC_toSL_iff.mp h)
  constructor
  · intro v
    obtain ⟨⟨u, _, m, rfl⟩, hu⟩ := IsLocalizedModule.surj (Submonoid.powers a) g v
    exact ⟨m, u, hu.symm⟩
  · intro u hu
    obtain ⟨⟨_, m, rfl⟩, hg⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers a)
      (show g u = g 0 by rw [map_zero]; exact hu)
    exact ⟨m, hg.trans (smul_zero _)⟩

end

namespace AG.QC

open Space

variable {k : Type} [CommRing k] {X Y : Space k} {L : Line X}
  {A B : CommAlgCat.{0} k} {x : X A}

lemma toAway_clear {M : QC X} {a : A} {y : X (AwayAlg a)} (h : X.map (toAway a) x = y) :
    (∀ v : M.obj y, ∃ (m : ℕ) (u : M.obj x), M.map _ h u = toAway a (a^m) • v) ∧
    (∀ u : M.obj x, M.map _ h u = 0 → ∃ m : ℕ, a^m • u = 0) :=
  IsBC.clear_localization (S := AwayAlg a) (M.isBC _ h) a

variable {j : Y ⟶ X} {a : A} {M : QC X}

/-- On the affine point `x`, the open immersion is D(a). -/
structure BasicAt (j : Y ⟶ X) (x : X A) (a : A) : Prop where
  openImm : OpenImm j
  mem (p) : point x p ∈ Set.range (ptMap j) ↔ a ∉ p.asIdeal

lemma basicAt_frame (hj : OpenImm j) {s : L.sheaf.Sec}
    (hr : Set.range (ptMap j) = s.nonvanishing) (e : L.Frame x) :
    BasicAt j x (e.coeff (s.eval x)) :=
  ⟨hj, fun _ ↦ by rw [hr, s.point_mem_nonvanishing_frame e]⟩

namespace BasicAt

lemma lift (h : BasicAt j x a) :
    ∃ y, X.map (toAway a) x = j.app y := by
  have hp p : point (X.map (toAway a) x) p ∈ Set.range (ptMap j) := by
    rw [point_map, h.mem, mem_primeMap]
    exact isUnit_iff_primes.mp (isUnit_toAway a) p
  exact (h.openImm.exists_lift_point _ hp).imp fun _ ↦ Eq.symm

lemma unit (h : BasicAt j x a) {φ : A ⟶ B} {y : Y B}
    (e : X.map φ x = j.app y) : IsUnit (φ a) := by
  apply isUnit_iff_primes.mpr
  intro p
  rw [← mem_primeMap, ← h.mem, ← point_map, e]
  exact ⟨point y p, rfl⟩

lemma matches_of_lift (h : BasicAt j x a) {y} {e : X.map (toAway a) x = j.app y}
    {s : ((pull j).obj M).Sec} {u : M.obj x}
    (hu : M.map _ e u = s.eval y) : Matches s u := by
  intro B φ z ez
  obtain ⟨ψ, rfl⟩ := exists_liftAway a φ (h.unit ez)
  rw [X.map_comp, e] at ez
  have ey : Y.map ψ y = z :=
    have := h.openImm.mono
    app_injective j ((j.naturality ψ y).trans ez)
  have h' : M.map ψ ez (M.map _ e u) = s.eval z := by
    rw [hu]
    exact s.naturality ψ ey
  rw [M.map_map] at h'
  exact h'

lemma kill (h : BasicAt j x a) {u : M.obj x} (hu : Matches (j := j) 0 u) :
    ∃ m : ℕ, a^m • u = 0 := by
  obtain ⟨y, e⟩ := h.lift
  exact (toAway_clear e).2 u (hu _ y e)

open scoped TensorProduct

lemma extend (h : BasicAt j x a) (s : ((pull j).obj M).Sec) :
    ∃ m : ℕ, ∀ (N : QC X) (t : N.Sec), (∃ v, t.eval x = a^m • v) →
      ∃ u : (M.tensor N).obj x, Matches (s.tensor (t.pull j)) u := by
  obtain ⟨y, e⟩ := h.lift
  obtain ⟨m, u, hu⟩ := (toAway_clear (M := M) e).1 (s.eval y)
  refine ⟨m, ?_⟩
  rintro N t ⟨v, hv⟩
  refine ⟨tmul u v, h.matches_of_lift (e := e) ?_⟩
  change (M.tensor N).map _ e (u ⊗ₜ[A] v) = tmul (M := M) (x := j.app y) (s.eval y) (t.eval (j.app y))
  rw [tensor_map_tmul, hu, ← t.naturality _ e, hv, N.map_smul']
  exact TensorProduct.smul_tmul ..

end BasicAt

lemma framed_chart [IsScheme X] (L : Line X) (p : X.Pt) :
    ∃ c : Chart X, p ∈ c.range ∧ Nonempty (L.Frame c.x) := by
  obtain ⟨A, x, hx, q, rfl⟩ := IsScheme.exists_chart p
  obtain ⟨m, d, hm⟩ := L.exists_pair_notMem x _ q.isPrime.ne_top
  obtain ⟨q', rfl⟩ := exists_primeMap_toAway hm
  exact ⟨⟨_, _, hx.away (d m)⟩, ⟨q', point_map ..⟩,
    ⟨(L.isFrame_map_of_pair m d _ rfl (isUnit_toAway _)).frame⟩⟩

lemma framed_cover [IsScheme X] [CompactSpace X.Pt] (L : Line X) :
    ∃ (n : ℕ) (c : Fin n → Chart X),
      (∀ p, ∃ i, p ∈ (c i).range) ∧ ∀ i, Nonempty (L.Frame (c i).x) := by
  choose c hc he using framed_chart L
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ (fun p ↦ (c p).isOpen_range)
    (fun p _ ↦ Set.mem_iUnion.mpr ⟨p, hc p⟩)
  let e := (Fintype.equivFin s).symm
  refine ⟨_, fun i ↦ c (e i), fun p ↦ ?_, fun _ ↦ he _⟩
  obtain ⟨q, hq, hp⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ p))
  exact ⟨e.symm ⟨q, hq⟩, by simpa using hp⟩

end AG.QC
end OAI.NumberTheory.Langlands
