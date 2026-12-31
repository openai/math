module

public import OAI.NumberTheory.Langlands.LatticeModifications.OakLift
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkRange

/-! # Carrying paths across a clutch-key pair -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space isoJet

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
  {X Y : Space k} {A B : CommAlgCat.{0} k} {a : ℕ} {t l m : ℕ∞}

omit [Finite E] in
lemma MarkRange.span (r : MarkRange w a t l) :
    (w.length : ℕ∞) + w.length + a + a ≤ t :=
  le_trans (by exact_mod_cast (by omega : w.length + w.length + a + a ≤
    2 * (a + w.length)+1)) r.path

omit [Finite E] in
lemma MarkRange.room (r : MarkRange w a t l) : (a : ℕ∞) + a ≤ t :=
  (add_le_add_left le_add_self _).trans r.span

namespace oak.Fits

variable {c : isoJet p k n E l A} {j : isoJet p k n E t A}
    (h : Fits σ a c j) (r : MarkRange w a t l)

include h r
def trail : isoJet p k n E (w.length + (w.length : ℕ∞)) A :=
  (isoJet.F p k n _ 1 σ).app (h.stem r.span)

lemma src_trail :
    (src ..).app (h.trail r) = (latSpace.F p k n 1 σ).app ((src ..).app c) := by
  rw [trail,← Space.comp_app,F_src,Space.comp_app,src_stem]

lemma tgt_trail :
    (tgt ..).app (h.trail r) = (latSpace.F p k n 1 σ).app (h.tip r.room) := by
  rw [trail,← Space.comp_app,F_tgt,Space.comp_app,h.tgt_stem r.room]

lemma transport_trail {x b} (g : Lifts c j x b) (q : chain p k w A) (u) :
    transport (h.trail r) q u = (chain.ghostAc ..).act ((ghostGauge.F p k n 1 σ).app x) q := by
  simp only [trail,h.stem_eq r.span g.key,F_ofGauge,transport_ofGauge]

lemma can_trail {q : chain p k w A}
    (hq : q.src = (latSpace.F p k n 1 σ).app ((src ..).app c)) :
    CanTransport (h.trail r) q :=
  canTransport ((h.src_trail r).trans hq.symm) le_rfl

lemma map_trail (φ : A ⟶ B) : (isoJet ..).map φ (h.trail r) = (h.map φ).trail r := by
  rw [trail, ← Hom.naturality, stem_map]
  rfl

end oak.Fits
end OAI.NumberTheory.Langlands.LatticeModifications
