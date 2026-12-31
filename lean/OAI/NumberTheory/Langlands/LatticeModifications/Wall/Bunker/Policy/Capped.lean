module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Arrows

/-!
# Synchronizing clipped perturbations
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG
variable {R : Roster} {S : Shape R}
variable {B : Bunker S}
variable {i j : B.I} {f : (B.M i).Transplant (B.M j)}

namespace Policy

variable (p : B.Policy)
include p
variable {n : ℕ} {α : Type*} [Finite α]

lemma capped [ChartDimAPI R.k] [GD.TileAPI R.k] [ProperDescent R.k]
    (P : α → B.Line i)
    (rat : ∀ k, RealCoeff.Rational (P k))
    (plus : ∀ k, P k ∈ (B.M i).special.gd.positive)
    {b} (hb : B.Jamb i b)
    (less : ∀ k, P k - B.toll i b ∈ (B.M i).special.gd.weak)
    (hn : B.dim < n) {u : ℝ} (pos : 0 < u) :
    ∃ j, ∃ f ∈ B.moves i j, ∃ (a : Fin n → α → B.Site → ℝ) (g : Fin n → B.Site → ℝ),
      (∀ t, B.Jamb j (g t)) ∧
      (∀ t k, 0 ≤ a t k ∧ a t k ≤ b ∧ B.Bow j (EPicR.pull f.map (P k)) (a t k) (g t)) ∧
      (∀ s, u ≤ b s → ∃ t, 0 < g t s) := by
  obtain ⟨l,f,hf,a,e,d,cov⟩ := p.darts hn (half_pos pos) P rat plus
  let m t k := a t k ⊓ b
  have lat t k : B.Latch (m t k) := p.latch_inf (d t k).gate.latch hb.latch
  have lat' t k : B.Latch (e t k ⊓ (b - m t k)) :=
    p.latch_inf (d t k).jamb.latch (p.latch_sub hb.latch (lat t k) inf_le_right)
  choose g hg posg using fun t => p.latch_conj (lat' t)
  have iff (t s) : 0 < g t s ↔ ∀ k, 0 < e t k s ∧ a t k s < b s := by
    rw [posg]
    exact forall_congr' fun k => by
      change 0 < min _ (b s - min (a t k s) (b s)) ↔ _
      simp
  have := p.neBot
  obtain ⟨j,⟨z,hz⟩,jg,jm⟩ := ((B.eventually_below l).and
    ((eventually_all.mpr fun t => p.eventually_jamb (hg t)).and
    (eventually_all.mpr fun t => eventually_all.mpr fun k =>
      p.eventually_jamb (lat t k)))).exists
  have h := p.comp hz hf
  refine ⟨_,_,h,m,g,jg,?_,?_⟩
  · intro t k
    refine ⟨(lat t k).nonneg,inf_le_right,?_⟩
    have bow := p.bow_move (d t k).toBow hz
    rw [← lines_comp] at bow
    refine p.bow_clip (p.jamb_above (d t k).gate (below hz)) bow
      (hb.has.above (below h)) ?_ (jm t k) (jg t) ?_
    · rw [← p.toll_pull h hb.has, ← map_sub]
      exact GD.weak_pull _ (less k)
    · intro s hs
      obtain ⟨x,y⟩ := (iff t s).mp hs k
      exact ⟨x,y.le⟩
  · intro s hs
    obtain ⟨t,w⟩ := cov s
    exact ⟨t,(iff t s).mpr fun k =>
      ⟨w k,((d t k).small s).trans_lt ((half_lt_self pos).trans_le hs)⟩⟩


end Policy
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
