module

public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Subtitles
public import OAI.NumberTheory.Langlands.LatticeModifications.Delta
public import OAI.NumberTheory.Langlands.LatticeModifications.Ops
import OAI.NumberTheory.Langlands.LatticeModifications.Assembly.Aggregated
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Blended capture

On static paid slots: aggregate comparison of assemblies for given mask.
`Blend` is the usable certificate; `has_blend` builds it.
Inputs on Era and a.e. row: revenue **and** actual assembly. The latter
will come by completeness/climb in applications. Also need convergence
of revenue across rows, and agreement of the kernels under the screening;
no uniformity over masks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

set_option autoImplicit false

open Filter
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {C : Ac.{0}} {D : I → Ac.{0}}
  [Abel C] [Measured C] [∀ i, Abel (D i)] [∀ i, Measured (D i)] [Serre.Available.{0}]

variable {p : Screen U C D} {X Y : C} {x y : ∀ i, D i} {Z : Type}
  [GeneralizedBooleanAlgebra Z]

structure Blend (a : Title p X x) (Ω : Z) (K : Z → Sb X)
    (k : ∀ i, Z → Sb (x i)) where
  delta : Title p (collect Ω K).obj (fun i => (collect Ω (k i)).obj)
  masks : ∀ z, a.Glyph (K z) (fun i => k i z)
  lines : ∀ z, a.Line delta ((collect Ω K).β z) (fun i => (collect Ω (k i)).β z)
  era : ∃ μ, Assembly Ω K μ (collect Ω K).β
  rows : ∀ᶠ i in U.f, LengthComplete (D i) ∧ ∃ μ, Assembly Ω (k i) μ (collect Ω (k i)).β
  aggregate : ∃ μ, Assembly Ω (fun z => (U.ranked D).sub a.aggregate (fun i => k i z)) μ
    (fun z => (U.ranked D).map a.aggregate delta.aggregate (fun i => (collect Ω (k i)).β z))

variable [LengthComplete C] {a : Title p X x} {Ω : Z} {K : Z → Sb X} {k : ∀ i, Z → Sb (x i)}

theorem has_blend [LengthComplete (U.ranked D).cat] {μ : Z → ℝ} {ν : I → Z → ℝ}
    (revenue : Revenue K μ) (era : Assembly Ω K μ (collect Ω K).β)
    (rows : ∀ᶠ i in U.f, LengthComplete (D i) ∧ Revenue (k i) (ν i) ∧
      Assembly Ω (k i) (ν i) (collect Ω (k i)).β)
    (cost : Tendsto (fun i => ν i Ω) U.f (𝓝 (μ Ω)))
    (masks : ∀ z, a.Glyph (K z) (fun i => k i z)) :
    Nonempty (Blend a Ω K k) := by
  let P := U.ranked D
  let d i := (collect Ω (k i)).obj
  have cv : Tendsto (fun i => len _ (d i)) U.f (𝓝 (μ Ω)) := by
    refine cost.congr' ?_
    filter_upwards [rows] with i h
    exact h.2.2.attains.symm
  have ok : P.ok d := by
    obtain ⟨r, hr⟩ := exists_gt (μ Ω)
    exact ⟨r, cv.eventually (ge_mem_nhds hr)⟩
  let M := P.obj d ok
  let b z := P.map a.aggregate M (fun i => (collect Ω (k i)).β z)
  have complete :
      Assembly Ω (fun z => P.sub a.aggregate (fun i => k i z)) μ b := by
    refine Assembly.of_aggregate (V := a.aggregate) (X := M) (K := k) (ν := ν)
      (β := fun i => (collect Ω (k i)).β) ?_ ?_ ?_
    · filter_upwards [rows] with i h
      exact ⟨h.2.2, h.2.1.toResolves, h.1⟩
    · exact tendsto_nhds_unique (U.ranked_transfers D M) cv
    · exact (revenue_across p.scales a.iso masks).mp revenue
  obtain ⟨e, h⟩ := era.iso_across complete p.scales a.iso masks
  refine ⟨⟨⟨ok, e⟩, masks, h, ⟨μ, era⟩, ?_, ⟨μ, complete⟩⟩⟩
  filter_upwards [rows] with i r
  exact ⟨r.1, _, r.2.2⟩

namespace Blend

variable {b : Title p Y y} {L : Z → Sb Y} {l : ∀ i, Z → Sb (y i)}
variable (A : Blend a Ω K k) (B : Blend b Ω L l) {f : Mor X Y} {g : ∀ i, Mor (x i) (y i)}

include A B

omit [LengthComplete C] in
theorem sends (mf : a.Line b f g)
    (maps : ∀ᶠ i in U.f, ∀ z, (g i).push (k i z) ≤ l i z) :
    ∀ z, f.push (K z) ≤ L z := fun z =>
  (mf.push (A.masks z)).le (B.masks z) (maps.mono fun _ h => h z)

theorem line_act (mf : a.Line b f g)
    (maps : ∀ᶠ i in U.f, ∀ z, (g i).push (k i z) ≤ l i z) :
    A.delta.Line B.delta
      (act (collect Ω K).β (collect Ω L).β f)
      (fun i => act (collect Ω (k i)).β (collect Ω (l i)).β (g i)) := by
  obtain ⟨_, agg⟩ := A.aggregate
  apply agg.square_across A.lines B.lines _ _ mf
  · obtain ⟨_, m⟩ := A.era
    obtain ⟨_, n⟩ := B.era
    exact fun z => (m.comm n (A.sends B mf maps) z).symm
  · intro z
    erw [← ULPlan.map_seq, ← ULPlan.map_seq]
    apply ULPlan.map_congr_ae
    filter_upwards [A.rows, B.rows, maps] with i h k e
    let := h.1
    obtain ⟨_, m⟩ := h.2
    obtain ⟨_, n⟩ := k.2
    exact (m.comm n e z).symm

end Blend

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
