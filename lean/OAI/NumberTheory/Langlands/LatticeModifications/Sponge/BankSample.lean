module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.OverSample
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Ignition

/-! A gate estimate from ignitions on rows of a single exemplar.
No switching or movement needed on these rows. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply Cuisine Tide Emission Filter
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {I : Type} {L : Theme I} {e : Years K L}
variable {U : UFrame I} {m : L.Records} {X Y : Batch (e.machine m).N}
variable {J : Type} {W : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
variable (π : (W.bind V).Reindex U)

local notation "B" => rowBatch π e m
local notation "Ma" => rowMachine π e m
local notation "Lm" => rowLamp π e m
local notation "M" => e.machine m
local notation "Lx" => e.lamp m

lemma rows_fit (h : (plank U Lx).ok (glow Lx X)) :
    ∀ᶠ j in W.f, (plank (V j) (Lm j)).ok (glow (Lm j) (B X j)) :=
  island_ok (H := (fun i => (e i).lamp.H)) (X := glow Lx X) π h

lemma rows_lined (h : Lined U Lx (fusion M X Y)) :
    ∀ᶠ j in W.f, Lined (V j) (Lm j) (fusion (Ma j) (B X j) (B Y j)) := by
  filter_upwards [rows_fit π h.fit, rows_fit π h.fitY, rows_fit π h.fitZ,
    slice_eventually π h.iso] with j a b c d
  exact ⟨a,b,c,d⟩

variable [Serre.Available.{0}]

lemma sample_fire
    {D : Sb (meal U Lx (X.mul Y))}
    {D' : ∀ j, Sb (meal (V j) (Lm j) ((B X j).mul (B Y j)))}
    {t δ : ℝ}
    (br : ∀ᶠ i in U.f, (Lx i).Bright)
    (l : Lined U Lx (fusion M X Y))
    (hp : 0 < t * len _ (meal U Lx Y))
    (c : Settles (fun i => (e i).lamp.H) π (glow Lx (X.mul Y)) D D')
    (g : ∀ᶠ j in W.f, Ignites (fusion (Ma j) (B X j) (B Y j)) (D' j)
      (t * len _ (meal (V j) (Lm j) (B Y j))) δ) :
    Physical X Y D t δ := by
  refine sample_phys π tendsto_const_nhds tendsto_const_nhds l c ?_
  filter_upwards [g, slice_eventually π br, rows_lined π l,
    ((sample_len π l.fitY).const_mul t).eventually (lt_mem_nhds hp)] with j f b k pos
  exact f.cushion b k pos

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
