module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Desk.Stocked
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Issue
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.LaneOps

/-!
# Reading the destination
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
open Literal Logic.Langlands.Pulse Real


private lemma target {o : Arena} {L : Mill} {d : Shot}
    (w : L.Works) (gb : o.start.Good) (gc : o.right.Good)
    (st : d.start = .low) (v : d.Valid L.K) (plus : (L.K.frob d.p) ^ d.j ∈ L.D.H)
    (z : o.z = delay d) :
    d.On (o.start.shape L.D .low) (o.right.shape L.D .high) ∧
    0 < d.area (o.start.shape L.D .low) (o.right.shape L.D .high) := by
  let u := forward o.start o.right d
  have a : u.Aligned L := ⟨⟨st,rfl,v,rfl⟩,plus⟩
  refine ⟨a.toLegal.on gb gc,a.pos w gb gc ?_⟩
  change |(0 - -o.z) - delay d| / (1/10) < 1
  rw [z]; simp

namespace Desk

open Analysis.Langlands

variable [Scope] [Clock] {M : Mission} {d : ℕ} {t : ∀ [Tick], Ticket}
  {shallow : Prop} {κ : HR} {k : ℝ} {L : ∀ [Tick], Stage M} {P : ∀ [Tick], ℝ}
  {S : ∀ [Tick], Sheet M} {A : ∀ [Tick], Alphabet}
  {a : ∀ [Tick], Setup S t.bonus.V A}

variable (s : Desk d t shallow κ k L P a)
include s

variable {bot : ∀ [Tick], Bot L.toMill}

private lemma target' (g : Aim (t.arena M d) L.toMill t.shot) :
    Often (t.shot.On (L.X .low (t.arena M d).start) (L.X .high (t.arena M d).right)) ∧
    Often (0 < t.shot.area (L.X .low (t.arena M d).start) (L.X .high (t.arena M d).right)) := by
  constructor <;> pulse [s.paper.world.works, s.round.placed_left.good, s.round.placed_right.good,
    g.side, g.shot, g.district, g.eq] with w x y v h p e
  · exact (target w x y v h p e).1
  · exact (target w x y v h p e).2

private lemma cash (n : Often (M.value d t.p t.j ≠ 0)) (g : Aim (t.arena M d) L.toMill t.shot)
    (p : Passes L.C (kit d t L a bot) t.shot κ) : Landed M d t κ := by
  obtain ⟨on,area⟩ := s.target' g
  obtain ⟨δ,tiny,h⟩ := p
  have hp : Often (M.good t.shot.p) := by pulse [n] with n; exact (M.of_value_ne n).1
  have hj : Often (0 < t.shot.j) := by pulse [s.round.valid] with v; exact v.shot.1
  obtain ⟨z,nn,thin,le⟩ := s.data.recorded s.round.placed_left.toWindow
    s.round.placed_right.toWindow s.round.record g.side hp hj on area
  refine ⟨z, (tiny_ink s.round.term).mp ?_,thin⟩
  rw [show ink (z/t.m) = ink (a.amp^2*z) by
    apply ink_congr; pulse [s.amp,s.round.m_pos] with e p; rw [e,t.scale p]]
  apply (tiny.add s.waived_fee).mono
  refine leO_of_le ?_ (le.trans (add_le_add (sub_le_comm.mp h) le_rfl))
  apply ink_nonneg; pulse [nn] with q; positivity

lemma redeem (pressure : Pressure) (w : Contest M d t shallow κ) (v : s.Access)
    (tilted : ∀ {bot : ∀ [Tick], Bot L.toMill}, Engine bot → shallow →
      ∃ _ : ∀ [Tick], AddCommGroup A, Tilt L.C (kit d t L a bot) s.charge) :
    Landed M d t κ := by
  by_cases z : Often (M.value d t.p t.j = 0)
  · exact s.round.trivial_case z
  have n := often_not.mpr z
  have g := s.round.aim s.paper.world n
  obtain ⟨bot,e⟩ := pressure L.toMill s.paper.world.works
  exact s.cash n g (w (s.round.clear s.paper.world) g s.tracks (s.stocked e v) s.fine (tilted e))

end Desk
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
