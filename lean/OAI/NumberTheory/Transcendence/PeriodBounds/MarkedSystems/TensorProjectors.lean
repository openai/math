module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HorizontalFlags
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ConstantRank
import OAI.NumberTheory.Transcendence.IteratedPeriods.FiltrationProjectors

/-!
# Projectors on tensor constructions — for the solution modules

Uses/adapts earlier work particularly RSys, Hodge, and
IteratedPeriods.FiltrationProjectors and the related closure arguments.
-/

noncomputable section
public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Groups Matrix Module

variable {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]

namespace Panel

open Filter _root_.Topology
open scoped Matrix.Norms.Operator

variable {X : Panel p H n} {i : ℤ} {r : Matrix n n H.A}

open GeometricPeriods (Tin)
open scoped Kronecker

variable {m : Type} [DecidableEq m] [Fintype m]
  {Y : Panel p H m} {r' : Matrix m m H.A}

private lemma Projector.projects (h : X.Projector i r) (s : H.Mark) :
    MumfordTate.Spec.Projects (r.map (H.eval s)) (X.drape s i) := by
  rw [← h.range]
  refine ⟨fun u => ⟨u,rfl⟩, ?_⟩
  have e : IsIdempotentElem (r.map (H.eval s)) :=
    h.idem.map (H.eval s).mapMatrix
  rintro _ ⟨u,rfl⟩
  rw [mulVecLin_apply, mulVec_mulVec, e.eq]

private lemma projector_of_projects [Tin]
    (h : ∀ s, MumfordTate.Spec.Projects (r.map (H.eval s)) (X.drape s i)) : X.Projector i r where
  idem := Hall.eval_matrix_ext fun s => by
    rw [Matrix.map_mul]
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec]
    exact (h s).fix _ ((h s).mem _)
  flag s := (X.flag_iff_drape ..).mpr <| le_antisymm
    (fun v hv => ⟨v,(h s).fix _ hv⟩) (by rintro _ ⟨v,rfl⟩; exact (h s).mem v)

section

variable [Tin]

theorem Projector.sum (h : X.Projector i r) (k : Y.Projector i r') :
    (X.sum Y).Projector i (fromBlocks r 0 0 r') :=
  projector_of_projects fun s => by
    rw [sum_drape, map_sumBlock]
    exact IteratedPeriods.FiltrationProjectors.fromBlocks_sumSub (h.projects s) (k.projects s)

theorem Projector.dual (h : X.Projector (1 - i) r) :
    X.dual.Projector i (1 - rᵀ) :=
  projector_of_projects fun s => by
    have e : (1 - rᵀ).map (H.eval s) = 1 - (r.map (H.eval s))ᵀ := by
      simp [sub_eq_add_neg, map_plus, map_minus, transpose_map]
    rw [dual_drape, e]
    exact IteratedPeriods.FiltrationProjectors.transpose_complement_dotPerp (h.projects s)

lemma Projector.of_dual_dual (h : X.dual.dual.Projector i r) :
    X.Projector i r :=
  projector_of_projects fun s => by
    have := h.projects s
    rw [dual_drape, dual_drape, dotPerp_dotPerp, sub_sub_cancel] at this
    exact this

end

theorem Projector.bounds {r : ℤ → Matrix n n H.A}
    (h : ∀ i, X.Projector i (r i)) :
    ∃ l u : ℤ, l ≤ u ∧ ∀ s, X.drape s l = ⊤ ∧ X.drape s u = ⊥ := by
  obtain ⟨l,hl⟩ := (X.fiber H.zero).opposed.topF
  obtain ⟨u,hu⟩ := (X.fiber H.zero).opposed.botF
  refine ⟨min l u, u, min_le_right .., fun s => ⟨?_,?_⟩⟩
  · have e : X.drape s l = ⊤ := Submodule.eq_of_le_of_finrank_eq le_top (by
      rw [rank_drape, (h l).rank_F s H.zero, hl])
    exact top_unique (e.ge.trans (X.anti_drape _ (min_le_left ..)))
  · exact (Submodule.eq_of_le_of_finrank_eq bot_le (by
      rw [rank_drape, (h u).rank_F s H.zero, hu])).symm

-- Adapted from OAI.NumberTheory.Transcendence.IteratedPeriods.J Closure.
theorem Projector.tensor [Tin] (i : ℤ)
    {r : ℤ → Matrix n n H.A} {r' : ℤ → Matrix m m H.A}
    (h : ∀ j, X.Projector j (r j)) (k : ∀ j, Y.Projector j (r' j))
    {l u : ℤ} (hlu : l ≤ u) (hb : ∀ s, X.drape s l = ⊤ ∧ X.drape s u = ⊥) :
    (X.tensor Y).Projector i
      (∑ j ∈ Finset.range (u - l).toNat,
        (r (l + j) - r (l + (j + 1 : ℕ))) ⊗ₖ r' (i - (l + j))) := by
  apply projector_of_projects
  intro s
  have add (S : Finset ℕ) (a : ℕ → Matrix (n × m) (n × m) H.A) :
      (∑ j ∈ S, a j).map (H.eval s) = ∑ j ∈ S, (a j).map (H.eval s) :=
    map_sum (H.eval s).mapMatrix a S
  rw [tensor_drape, add]
  have sub (a b : Matrix n n H.A) :
      (a - b).map (H.eval s) = a.map (H.eval s) - b.map (H.eval s) :=
    _root_.map_sub (H.eval s).mapMatrix a b
  simp only [map_kron, sub]
  exact OAI.NumberTheory.Transcendence.IteratedPeriods.FiltrationProjectors.sum_kronecker_convSub (A := fun j => (r j).map (H.eval s))
    (B := fun j => (r' j).map (H.eval s)) hlu
    (X.anti_drape _) (Y.anti_drape _) (hb s).1 (hb s).2
    (fun _ _ => (h _).projects s) (fun _ _ => (k _).projects s)

theorem Projector.powers [Tin] (t i : ℤ) :
    (Panel.powers p H n t).Projector i (if i ≤ -t then 1 else 0) :=
  projector_of_projects fun s => by
    rw [drape, Panel.powers_toRail, HodgeSystem.powers_fiber, MHS.step_F, stepF]
    split
    · rw [OrderIso.map_top, Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)]
      exact ⟨fun _ => trivial, fun _ _ => one_mulVec _⟩
    · rw [OrderIso.map_bot, Matrix.map_zero _ (_root_.map_zero _)]
      exact ⟨fun _ => zero_mulVec _, fun _ h => (zero_mulVec _).trans (Eq.symm h)⟩

section
variable [Tin] [Clarity]

omit [Tin] in
lemma Map.strict_epi (f : X.Map Y) (e : f.Epi) (s i) :
    (X.drape s i).map (f.dR.map (H.eval s)).mulVecLin = Y.drape s i := by
  rw [f.strict, LinearMap.range_eq_top.mpr ((f.dR_surj _).mp e), top_inf_eq]

theorem Projector.epi (h : X.Projector i r) (f : X.Map Y) (e : f.Epi)
    (k : ∀ s t, finrank ℂ ((Y.fiber s).F i) = finrank ℂ ((Y.fiber t).F i)) :
    ∃ b : Matrix n m H.A, Y.Projector i (f.dR * r * b) := by
  let a := f.dR * r
  have rg (s : H.Mark) : (a.map (H.eval s)).mulVecLin.range = Y.drape s i := by
    rw [show a = f.dR * r from rfl, Matrix.map_mul, mat_range_mul, h.range, f.strict_epi e]
  have rk (s : H.Mark) :
      (a.map (H.eval s)).rank = finrank ℂ ((Y.fiber H.zero).F i) := by
    rw [← k s, ← rank_drape, ← rg]; rfl
  obtain ⟨b,e⟩ := Polish.split rk
  refine ⟨b, projector_of_projects fun s => ?_⟩
  rw [← rg]
  refine ⟨fun v => ?_, ?_⟩
  · change ((a * b).map (H.eval s)) *ᵥ v ∈ _
    rw [show (a * b).map (H.eval s) = _ from Matrix.map_mul]
    exact mat_range_mul_le _ (b.map (H.eval s)) ⟨v,rfl⟩
  · rintro _ ⟨v,rfl⟩
    change ((a * b).map _) *ᵥ _ = _
    rw [mulVecLin_apply, mulVec_mulVec, ← Matrix.map_mul, e]

theorem Projector.mono (h : Y.Projector i r') (f : X.Map Y) (e : f.Mono)
    (k : ∀ s t, finrank ℂ ((X.dual.fiber s).F (1-i)) =
      finrank ℂ ((X.dual.fiber t).F (1-i))) :
    ∃ a, X.Projector i a := by
  rw [← sub_sub_cancel 1 i] at h
  obtain ⟨_,hb⟩ := h.dual.epi f.dual (Map.epi_dual.mpr e) k
  exact ⟨_,hb.dual.of_dual_dual⟩

end
end Panel
end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
