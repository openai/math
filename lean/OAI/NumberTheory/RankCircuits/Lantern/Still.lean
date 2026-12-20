module
-- OAI.NumberTheory.EllipticRank changes: tight Boxed
public import OAI.NumberTheory.RankCircuits.Lantern.Passive
public import OAI.NumberTheory.RankCircuits.Harp.Gentle
public import OAI.NumberTheory.RankCircuits.Carillon.Depot
public import OAI.NumberTheory.RankCircuits.Mac.Contracts
public import OAI.NumberTheory.RankCircuits.Hearth.Rewire

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Harp
open NSA Igneous

theorem play_contains_shift {E : EC.Env} (u : Line E) {a b} (h : play u a b ≠ 0) :
    ∃ s : Stroke E, a = actorShift s b := by
  standardize with h
  classical
  rw [Rack.play_eq,Spectral.Shift.row] at h
  obtain ⟨x,_,k⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split at k
  next e => exact ⟨fun _ => x, e⟩
  next => contradiction

end Harp

namespace Archive
open NSA Growth ScaleSeq Igneous Square Ramp Tunnel Arena.Pt
open scoped Rack
set_option linter.unusedSectionVars false

variable (z : Archive) [z.Ukulele] [z.Printer]
variable {B C : Obj.{0}}
open Hearth

open Harp

theorem cooling : z.harp.Cooling :=
  fun _ _ w u => z.mutual_prox (z.mute_dense _) (z.mute_dense _) w u

variable [z.Weld]

theorem sound_mt (u : Line z.E) (h : Vivid u) : z.sound u z.mt = z.mt := by
  refine z.driveActor_enact (x:=z.mtCast) h.audition ?_
  intro a b k
  obtain ⟨s,rfl⟩ := play_contains_shift u k
  exact z.mtCast_shift ..

theorem dense_mt (s) : z.harp.dense s z.mt = 0 :=
  z.range_zero _ (fun i _ => z.sound_mt _ (.note i))

theorem depot [z.PrinterOK] : z.harp.Depot z.seed :=
  ⟨z.mt,by rtrop [z.seed_distance],fun _ _ => z.dense_mt _⟩

theorem gentle_enact (x : z.Cast) :
    z.Gentle (z.enact x) := by
  apply gentle_of_diagonal
  intro A h d
  refine z.driveActor_enact h ?_
  intro a b k
  by_cases e : a = b
  · rw [e]
  · exact (k (d a b e)).elim

theorem gentle_seed : z.Gentle z.seed := z.gentle_enact z.seedCast

theorem Node.gentle {z : Archive} [z.Ukulele] [z.Printer] [z.Weld] {p} {X} (h : z.Node p X) : z.Gentle X :=
  fun u k m => h.aut _ (fun _ _ => z.silent (z.mute_dense _) k) (z.gentle_seed u k m)

theorem fixed_seed_boxed (p : HPerm (Actor z.E)) (h : Hearth.Boxed p) :
    z.permActor p z.seed = z.seed := by
  obtain ⟨t,f,b,s,k⟩ := h
  refine z.permActor_enact (x:=z.seedCast) p fun a => ?_
  rw [seedCast_apply,seedCast_apply,k,t]
  exact z.penSeed_eq b s _ _

theorem recyclable : z.harp.Recyclable z.seed := by
  apply Instrument.BoxTransport.recyclable
  exact fun p h => ⟨z.permActor p, z.fixed_seed_boxed p h,
    fun a b => z.note_transport a b _ (z.k.audition_pm p)⟩

end Archive
end OAI.NumberTheory.RankCircuits
