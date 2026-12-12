module

public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Pattern
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Stream
public import OAI.NumberTheory.Transcendence.Schanuel.Recenter.Basic
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Permutation

/-!
# Recording positive states

A point of the state space underlies a Late state, and if it is positively capped
we may also recenter it on a young register. Along a transmission,
we read this as a state in `StateLimit`.

Distances inside `StateLimit` already correspond to macroscopic
normalization: squared distances have been divided by log k.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Transmission

open StateSpace CAT Circuit

variable [Recenter.Laws]

section

variable {ι : Type} {w : Presentation.ThermalScale ι} {E : ThermalSystem w} {P : Pattern w}
  {B : Broadcast} {A : StateSpace}
  (T : Transmission E P B A)
  {X Y : Type} [Alphabet X] [AddCommGroup X] [Alphabet Y] [AddCommGroup Y]
  {u : ℝ}

def record (x : A X) : StateLimit E (P.block X) :=
  T.toLink.glow (T.recenter.send x)

lemma dist_record {x y : A X} (hx : Caps 0 u x) (hy : Caps 0 u y) :
    dist (T.record x) (T.record y) * √(Real.log P.k) = dist x y :=
  (T.toLink.dist_glow _ _).trans (T.recenter.dist_send hx hy)

lemma dist_record_sq {x y : A X} (hx : Caps 0 u x) (hy : Caps 0 u y) :
    dist (T.record x) (T.record y) ^ 2 = (Real.log P.k)⁻¹ * dist x y ^ 2 := by
  rw [← div_eq_inv_mul, eq_div_iff P.log_pos.ne', ← T.dist_record hx hy, mul_pow,
    Real.sq_sqrt P.log_pos.le]

lemma record_anchor (X : Type) [Alphabet X] [AddCommGroup X] {t : ℝ} (ht : 0 ≤ t) :
    T.record (A.anchor X t) = StateLimit.pure E (P.ghz E X 0 t) := by
  rw [record, T.recenter.send_anchor X ht, T.toLink.glow_still_ghz ht]

lemma record_pack {x : A X} {y : A Y} (hx : Caps 0 u x) (hy : Caps 0 u y) :
    T.record (x ⊠ y) = run (P.zip X Y) (T.record x ⊠ T.record y) := by
  unfold record
  rw [T.recenter.send_pack hx hy, T.toLink.glow_pack]

lemma record_run [Facts] {x : A X} (hx : Caps 0 u x) (e : X ≃+ Y) :
    T.record (run e.toEquiv x) = run (P.embed e.toEquiv) (T.record x) := by
  unfold record
  rw [T.recenter.send_run hx, T.toLink.glow_run]

lemma record_chord [Facts] {x y : A X} (hx : Caps 0 u x) (hy : Caps 0 u y) (t : unitInterval) :
    T.record (chord x y t) = chord (T.record x) (T.record y) t := by
  unfold record
  rw [T.recenter.send_chord hx hy, T.toLink.glow_chord]

lemma wholo_record {s : Set ℂ} {f : ℂ → A X} (hf : WHolo f s)
    (hc : ∀ z ∈ s, Caps 0 u (f z)) :
    WHolo (fun z => T.record (f z)) s :=
  (T.recenter.wholo_send hf hc).map T.toLink.wMap_glow

lemma dist_run_record_le {x : A X} {y : A Y} (hx : Caps 0 u x) (hy : Caps 0 u y) (f : X ≃ Y) :
    dist (run (P.embed f) (T.record x)) (T.record y) * √(Real.log P.k) ≤
      dist (run f x) y + 2*u*√(width ↥(Set.range fun p : X × X => f (p.1+p.2)-f p.1-f p.2)) := by
  unfold record
  rw [← T.toLink.glow_run, T.toLink.dist_glow]
  exact T.recenter.run_estimate hx hy f

end

open Calibration Presentation

variable {p : Plan} {n : ℕ} {E : ThermalSystem (p.sky n)} {B : Broadcast} {A : StateSpace}
    (T : Transmission E (p.pattern n) B A)

/-- Natural for relabelings, even after reading the record on concrete bands. -/
lemma readout_record_run [Facts] (X : ℕ → Type) [∀ k, Alphabet (X k)]
    [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)] [∀ k, Nonempty (X k)]
    [AddCommGroup (X n)] {u : ℝ} {x : A (X n)} (hx : Caps 0 u x) (e : X n ≃+ X n) :
    run (p.readout X n) (T.record (run e.toEquiv x)) =
      run (MatrixIso.perm (fun b => Equiv.arrowCongr (.refl (Site b)) e.toEquiv))
        (run (p.readout X n) (T.record x)) := by
  rw [T.record_run hx, ← run_seq, ← run_seq]
  rw [Pattern.embed, Plan.readout, MatrixIso.perm_seq, MatrixIso.perm_seq]
  rfl

end OAI.NumberTheory.Transcendence.Schanuel.Transmission
