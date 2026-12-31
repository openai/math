module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Spools

/-!
# Unary grammar doesn't consult the station's `starts` field
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply Cuisine Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I}

open Tide

/-- Station unchanged except `starts`. Convenient when changing face
by `onSlots` versus regenerating a station on the restricted face. -/
def Restarts (s t : Station I) : Prop := { s with starts := t.starts } = t

theorem Restarts.refl (s : Station I) : Restarts s s := rfl

variable {t : Station I} (h : Restarts s t)
include h

theorem Restarts.symm : Restarts t s :=
  (congrArg (fun v : Station I => ({v with starts := s.starts} : Station I)) h).symm

variable {X Y : Batch M.N} {p : Lamps M} {x : Qty}
variable {u : I → Qty} {m : I → Marker} {c : ℝ}

theorem Restarts.swell (e : Swell M s x X u m c) : Swell M t x X u m c := by
  rw [← h]
  obtain ⟨⟨⟨a,b,z⟩, ⟨d,r⟩, f, g⟩, w, k⟩ := e
  exact ⟨⟨⟨a,b,z⟩, ⟨d,r⟩, f, g⟩, w, k⟩

theorem Restarts.swell_iff : Swell M s x X u m c ↔ Swell M t x X u m c :=
  ⟨h.swell, h.symm.swell⟩

theorem Restarts.swarm (e : Swarm s x X) : Swarm t x X := by
  rw [← h]
  obtain ⟨⟨⟨y, ⟨a,b,z,d⟩, r⟩, k, l⟩, w, g⟩ := e
  exact ⟨⟨⟨y, ⟨a,b,z,d⟩, r⟩, k, l⟩, w, g⟩

theorem Restarts.spray {A} (e : Spray s x A) : Spray t x A := by
  rw [← h]
  obtain ⟨a,b,z,d,r,k,l⟩ := e
  exact ⟨a,b,z,d,r,k,l⟩

theorem Restarts.hardy {f : Tape M X Y} (e : Hardy s p f) : Hardy t p f := by
  rw [← h]
  obtain ⟨A,a,b⟩ := e
  exact ⟨A,a, fun k => b (Restarts.spray (by rfl) k)⟩

theorem Restarts.spools {r} (e : Spools s p x r X Y) : Spools t p x r X Y := by
  induction e with
  | edge f a b n k u =>
    refine .edge f (h.swarm a) (h.swarm b) ?_ (h.hardy k) ?_
    · rw [← h]; exact n
    · rw [← h]; exact u
  | symm _ ih => exact ih.symm
  | trans _ _ ih jk => exact ih.trans jk

theorem Restarts.spindle (e : Spindle s p x) : Spindle t p x := by
  intro X Y u v m n c a b r hz
  exact h.spools (e (h.symm.swell a) (h.symm.swell b) (by rw [← h] at hz; exact hz))

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
