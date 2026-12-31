module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pad.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.Scenery
import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Refill
import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Gentle

/-!
# Bumps can be chosen before specializing

The same bump for a loose Year test works over every station
qualified as below. For synchronization through `Pattern`
we can use any records stocked by the chosen deck.
For example the bump doesn't need to know what specialization width the record will be used at.

This matters for picking common horizontal cuts (Era perspective).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pad

open Supply PIT Filter

variable {I : Type} {U : UFrame I}

structure Pattern (d : Deck U) (f : Face) (s : Station I) : Prop where
  u : s.U = U
  face : s.F = f
  pad : s.pad = 0
  trim : s.trim = RoleSpare U
  batch : s.batch = 5
  kit : s.K =ᶠ[U.f] d.kit

open Classical in
/-- Common bump, depending only on deck, face and actual widths test. -/
def common (d : Deck U) (f : Face) (x : Qty) (A : I → Tokens) (n : I → Marker) : I → Tokens :=
  if h : ∃ D s, Pattern d f s ∧ Frame s x A D n then h.choose else A

variable {d : Deck U} {f : Face} {s t : Station I} {x : Qty} {A : I → Tokens} {n : I → Marker}

theorem pattern {S : Theme I} {x : S.Records} (h : x.decks d f) :
    Pattern d f (x.station U f) :=
  ⟨rfl, rfl, rfl, rfl, rfl, Roster.Decks.kit h⟩

theorem Pattern.sync (a : Pattern d f s) (b : Pattern d f t) : Sync s t where
  u := a.u.trans b.u.symm
  face := a.face.trans b.face.symm
  pad := a.pad.trans b.pad.symm
  trim := a.trim.trans b.trim.symm
  batch := a.batch.trans b.batch.symm
  kit := by rw [a.u]; exact a.kit.trans b.kit.symm

theorem Broad.frame_common [Bursary.LoanBank]
    (h : Broad s x A n) (hs : s.Adjusted) (p : Pattern d f s) :
    Frame s x A (common d f x A n) n := by
  obtain ⟨D, fD⟩ := h.frame hs
  have e : ∃ D s, Pattern d f s ∧ Frame s x A D n := ⟨D, s, p, fD⟩
  rw [common, dite_eq_left e]
  obtain ⟨t, q, w⟩ := e.choose_spec
  exact (q.sync p).frame w

/-- Stronger choice: at fixed limiting width, reading annual words *pointwise*.
Thus independent of such choices as marker and activations.
On any broad test it gives a frame. -/
def daily (d : Deck U) (f : Face) (x : Qty) : I → Tokens → Tokens :=
  Classical.epsilon fun j =>
    ∀ (s : Station I), Pattern d f s → ∀ A n, Broad s x A n → Frame s x A (fun i => j i (A i)) n

theorem Broad.frame_daily (h : Broad s x A n) (hs : s.Adjusted) (p : Pattern d f s) :
    Frame s x A (fun i => daily d f x i (A i)) n := by
  refine Classical.epsilon_spec
    (p := fun j : I → Tokens → Tokens =>
      ∀ (t : Station I), Pattern d f t → ∀ B m, Broad t x B m → Frame t x B (fun i => j i (B i)) m)
    ?_ s p A n h
  obtain ⟨c, hc⟩ := Bursary.exists_refill hs
  refine ⟨fun i u => c i u (x - u.width), fun t q B m b => (p.sync q).frame ?_⟩
  have a := (q.sync p).broad b
  have j := hc a.spare a.toGentle.need_tendsto
  refine ⟨a, j.ordinary hs a.toGentle a.plain, j.toTender, j.fits a.toGentle, ?_⟩
  filter_upwards [j.steps, j.white] with i step pos using ⟨step.1, pos⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pad
