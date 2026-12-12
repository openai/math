module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.Probes
import OAI.NumberTheory.Transcendence.Modularity.Galois.Basic

/-! # Diamond inertia

Consequence of weak compatibility and type identification.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local GLq

/-- A hit on the diamond test forces the prescribed trace and determinant
on unit Artin elements. -/
theorem Entry.Attached.dia [Weighted] [Packets] [GLq.Theory]
    {p q : Nat.Primes} {ρ : Res p} {e : Entry} {r : GR GQ (OBar p)}
    (hr : e.Attached ρ r) (hρ : ρ.Good) (hne : q ≠ p) {a b : XT q}
    (hh : (Probe.dia a b).Hits p e) (x : ℤ_[q]ˣ) {g} (hg : IsArt q (uq q x) g) :
    oToC p ((r.loc q).tr g) = a (rf q x) + b (rf q x) ∧
    oToC p ((r.loc q).det g).val = a (rf q x) * b (rf q x) := by
  obtain ⟨α,β,hp,ha,hb⟩ := (Probe.dia_hits ..).mp hh
  rw [← show α (uq q x) = a (rf q x) from DFunLike.congr_fun ha x,
      ← show β (uq q x) = b (rf q x) from DFunLike.congr_fun hb x]
  have hc := hr.compat hρ hne
  have ht := hc.trace hp hg
  have hd := hc.det_param hp hg
  rw [GR.tr_map] at ht
  rw [GR.det_map] at hd
  exact ⟨ht,hd⟩

end OAI.NumberTheory.Transcendence.Modularity
