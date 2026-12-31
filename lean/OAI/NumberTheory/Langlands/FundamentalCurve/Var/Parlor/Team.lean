module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Near

/-!
# Simultaneous monotone recovery
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var
open scoped Ac NNReal Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D} {g : Gallery D}
variable {m d : Machine D.P} {E : N}
variable {T : Rule m E} {X : M.Sq m.A.pos} {z : M.Rect m.A.pos Unit}
variable {k total : ℝ}
variable {L Q : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice Q] [Ranked Q] [CutOK Q]

variable {ι : Type} [Fintype ι]
variable [MetricSpace Q] [RankMetric Q] {P : Parlor g V ι E Q}
variable {Y : M.Sq ι} {B : Book g ι m}
variable {A R : ℝ}
variable {income : ℝ → M.Probe ι → ℝ}

variable {ε δ : ℝ} [SurfaceTheorem]


namespace Parlor
variable [PriceTheorem] [GrowthTheorem]
variable (a : V.Resident) (p : M.PSD Y)
include a p

lemma gather (he : 0 < ε) (B : Book g ι m) (s : Finset Q) (hs : ∀ u ∈ s, P.Clear u) :
    ∃ d, ∃ B' : Book g ι d, (∃ i, B.Into B' i) ∧ ∀ u ∈ s, ∃ T, P.Touch Y B' T u ε := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_,B,⟨.refl _,fun _ => rfl⟩,by simp⟩
  | @insert u s _ ih =>
    obtain ⟨_,C,U,h⟩ := (hs u (Finset.mem_insert_self ..)).touch a p he
    obtain ⟨_,H,⟨k,hk⟩,t⟩ := ih (fun u hu => hs u (Finset.mem_insert_of_mem hu))
    obtain ⟨_,B',⟨i,hi⟩,⟨j,hj⟩⟩ := H.joint C
    refine ⟨_,B',⟨_,hk.trans hi⟩,fun v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact ⟨_,h.extend p hj⟩
    · obtain ⟨_,hu⟩ := t v hv
      exact ⟨_,hu.extend p hi⟩

private lemma knot {u : Q} (s : Finset Q)
    (hs : ∀ v ∈ s, P.Clear v) (le : ∀ v ∈ s, u ≤ v) (he : 0 < ε) :
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ {m : Machine D.P} {B : Book g ι m} {T} {f : Q → Rule m E},
      P.Touch Y B T u δ →
      (∀ v ∈ s, P.Touch Y B (f v) v δ) →
      P.Touch Y B (T ⊓ s.inf f) u ε := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    filter_upwards [eventually_le_nhds he] with δ d m B T f h _
    simpa using h.widen d
  | @insert v s _ ih =>
    have hv := Finset.mem_insert_self v s
    obtain ⟨η,pη,k⟩ := Touch.fuse a p (le v hv) (hs v hv) he
    specialize ih (fun v h => hs v (Finset.mem_insert_of_mem h))
      (fun v h => le v (Finset.mem_insert_of_mem h)) pη
    filter_upwards [ih,eventually_le_nhds pη] with δ ih d m B T f h t
    rw [Finset.inf_insert,inf_comm (f v), ← inf_assoc]
    exact k (ih h (fun v h => t v (Finset.mem_insert_of_mem h))) ((t v hv).widen d)

/-- Finite-family monotone recovery below a fixed cap. -/
lemma crew {c : Q} (hc : P.Clear c) (s : Finset Q)
    (hs : ∀ u ∈ s, P.Clear u) (le : ∀ u ∈ s, u ≤ c)
    (cap : ∀ η : ℝ, 0 < η → P.Touch Y B T c η)
    (he : 0 < ε) :
    ∃ d, ∃ B' : Book g ι d, ∃ i, B.Into B' i ∧ ∃ f : Q → Rule d E,
      Monotone f ∧ (∀ u, f u ≤ T.extend i) ∧
      ∀ u ∈ s, P.Touch Y B' (f u) u ε := by
  classical

  let above u := s.filter (u ≤ ·)
  have w : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ u : ↥s,
      ∀ {m : Machine D.P} {B : Book g ι m} {T} {f : Q → Rule m E},
      P.Touch Y B T c δ →
      (∀ v ∈ s, P.Touch Y B (f v) v δ) →
      P.Touch Y B ((above u).inf f ⊓ T) u ε := by
    rw [eventually_all]
    intro u
    obtain ⟨η,pη,k⟩ := Touch.fuse a p (le u u.prop) hc he
    have q := knot (u := u.val) a p (above u)
      (fun v hv => hs v (Finset.mem_filter.mp hv).1)
      (fun v hv => (Finset.mem_filter.mp hv).2) pη
    filter_upwards [q,eventually_le_nhds pη] with δ q d m B T f h t
    refine k ?_ (h.widen d)
    have h := q (t u u.prop) (fun v hv => t v (Finset.mem_filter.mp hv).1)
    rwa [inf_eq_right.mpr (Finset.inf_le (Finset.mem_filter.mpr ⟨u.prop,le_rfl⟩))] at h
  obtain ⟨δ,pos,w⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)).and
    (mem_nhdsWithin_of_mem_nhds w)).exists
  obtain ⟨_,B',⟨i,hi⟩,r⟩ := gather a p pos B s hs
  choose! f hf using r
  refine ⟨_,B',i,hi,fun u => (above u).inf f ⊓ T.extend i, ?_,fun _ => inf_le_right,
    fun u hu => w ⟨u,hu⟩ ((cap _ pos).extend p hi) hf⟩

  intro u v huv
  exact inf_le_inf_right _ (Finset.le_inf fun z hz => by
    obtain ⟨hz,e⟩ := Finset.mem_filter.mp hz
    exact Finset.inf_le (Finset.mem_filter.mpr ⟨hz,huv.trans e⟩))

end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
