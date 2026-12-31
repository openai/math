module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Trial
public import OAI.NumberTheory.Langlands.LatticeModifications.Patrol

/-!
# Service guarantee of a wall sampler

Universal (independent of potential) Haar-lists. We prove secant guarantee
for real-valued stopped tapes, and give here also the implication for
extended-valued potentials and sampling over many plaques.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {J D : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]

/-- Weight used in tallying the Haar count. -/
def PlaqueRoot.weight {P : Plaques J D} (vol : Subgroup J → ℝ) (r : PlaqueRoot P) : ℝ :=
  P.μ r.S / vol r.K

namespace Sampling

/-- A wall-sampling task. -/
structure Booth (P : Plaques J D) (X : Type) where
  ball : X → ℝ → Set X
  /-- Good location at the stated depth. -/
  safe : P.Stone → X → ℝ → Prop
  /-- Eligible potential at label and stop. -/
  tape : P.Stone → ℝ → (X → ℝ) → Prop

namespace Booth

variable {P : Plaques J D} {X : Type} [SMul J X] (B : Booth P X)

/-- The list succeeds for the whole class. -/
structure Served (ξ c d j : ℝ) (L : Patrol P X) : Prop where
  safe : ∀ a r, ∀ x ∈ L.trial r, ∀ g ∈ (L.plaque r).occ a,
    B.safe a (g • x) c
  finds (a b u) (eligible : B.tape a b u) (low : ∃ x, u x + ξ < b) :
    L.Finds B.ball ξ c d j a u

/-- There is a list with within-budget Haar count. -/
def Sold (wt : PlaqueRoot P → ℝ) (r : ℕ) (I ξ ε c d j : ℝ) : Prop :=
  ∃ L : Patrol P X, j ^ r * L.total wt ≤ (1 + ε) * I ∧ B.Served ξ c d j L


/-- Hit in the full sense of sampling theorem. At the selected occurrence,
a transported center is well-located, and the value, slope, and subsequent
growth tests hold. Includes robustness under any transversal choice for viewing
the patrol. -/
def Hit (L : Patrol P X) (a : P.Stone) (c d j high : ℝ) (u : X → EReal) : Prop :=
  L.Hits a fun g x => B.safe a (g • x) c ∧
    Tested c d j high (fun t => sInf (u '' B.ball (g • x) t))

variable {B} {ξ c d j : ℝ} {L : Patrol P X}
open Set

lemma Served.hit (h : B.Served ξ c d j L)
    (hcd : c < d) {a : P.Stone} {u : X → EReal} {high m : ℝ}
    (ball : ∀ x, AntitoneOn (B.ball x) (Ici c))
    (ne : ∀ x t, (B.ball x t).Nonempty)
    (eligible : B.tape a high (clip high ∘ u))
    (bounded : ∀ x, (m : EReal) ≤ u x)
    (concave : ∀ x, B.safe a x c → ∀ b,
      ConcaveOn ℝ (Ici c) (fun t => sInf ((clip b ∘ u) '' B.ball x t)))
    (low : ∃ x, u x < (high - ξ : ℝ)) :
    B.Hit L a c d j high u := by
  obtain ⟨x,hx⟩ := low
  have hc : (clip high ∘ u) x + ξ < high :=
    lt_sub_iff_add_lt.mp (EReal.coe_lt_coe_iff.mp
      ((clip_le_self ((EReal.bot_lt_coe _).trans_le (bounded _)).ne').trans_lt hx))

  intro e he
  obtain ⟨r,g,hg,hg',z,hz,hl,hs⟩ := h.finds _ _ _ eligible ⟨x,hc⟩ e he
  have safe := h.safe a r z hz g hg'
  refine ⟨r,g,hg,hg',z,hz,safe,
    Tested.of_inf_secant bounded (ball _) (ne _) (concave _ safe) hcd le_rfl ⟨hl.trans ?_,hs⟩⟩
  have bd : BddBelow (range (clip high ∘ u)) := by
    rw [← image_univ]; exact bddBelow_clip bounded _
  exact (add_le_add_left (ciInf_le bd x) ξ).trans_lt hc

/-- The global floor, over the chosen family of plaques. -/
def globalFloor {ι : Type*} (stop : EReal) (u : ι → X → EReal) : EReal :=
  min stop (⨅ i, ⨅ x, u i x)

/-- Hit guarantee over any family of plaques. Simultaneously allows
unbounded potentials, extended values, and localization. The hypotheses on
potentials are: eligibility of their truncations below stop (including any
localization requirement) and availability of concavity on safe rays; these
will follow from arc hypotheses at an ordinary wall. -/
lemma Served.hit_family {ι : Type*} (h : B.Served ξ c d j L)
    (hξ : 0 < ξ) (hcd : c < d)
    (ball : ∀ x, AntitoneOn (B.ball x) (Ici c))
    (ne : ∀ x t, (B.ball x t).Nonempty)
    (a : ι → P.Stone) (stop : EReal) (u : ι → X → EReal)
    (eligible : ∀ b : ℝ, (b : EReal) < stop → ∀ i,
      B.tape (a i) b (clip b ∘ u i))
    (concave : ∀ i x, B.safe (a i) x c → ∀ b,
      ConcaveOn ℝ (Ici c) (fun t => sInf ((clip b ∘ u i) '' B.ball x t)))

    {F ξ' : ℝ} (hF : globalFloor stop u = F) (hm : ξ < ξ')
    (room : ↑(F + ξ') < stop) :
    ∃ i, B.Hit L (a i) c d j (F + ξ') (u i) := by
  have hl : globalFloor stop u < ↑(F + ξ' - ξ) := by
    rw [hF]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
  rw [globalFloor,min_lt_iff] at hl
  rcases hl with hl|hl
  · exact (room.not_ge (hl.le.trans (EReal.coe_le_coe_iff.mpr (by linarith)))).elim
  obtain ⟨i,hi⟩ := iInf_lt_iff.mp hl
  have hb (x) : (F:EReal) ≤ u i x :=
    hF ▸ min_le_of_right_le ((iInf_le _ i).trans (iInf_le (u i) x))
  exact ⟨i,h.hit hcd ball ne (eligible _ room _) hb (concave i) (iInf_lt_iff.mp hi)⟩


variable (B)

open Filter Topology

/-- Sellable at cost I means secant sampler theorem.
`V` is the condition of being in the value group. -/
def Sellable (V : ℝ → Prop) (wt : PlaqueRoot P → ℝ) (r : ℕ) (I : ℝ) : Prop :=
  ∀ ξ > 0, ∀ ε > 0, ∀ c₀ : ℝ,
    ∃ c d, c₀ < c ∧ c < d ∧ V c ∧ V d ∧
      ∀ᶠ j in 𝓝[>] (0 : ℝ), B.Sold wt r I ξ ε c d j

end Booth
end Sampling
end OAI.NumberTheory.Langlands.LatticeModifications
