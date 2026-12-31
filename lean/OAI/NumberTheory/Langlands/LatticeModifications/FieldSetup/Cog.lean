module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tooth
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Slab

/-!
Step properties of trajectory families and slabs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Digit

lemma Slab.Cover.selector {p : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι]
    {w : ι → Slab} (hw : Cover p w) (j : ℝ) :
    ∃ z : ℝ → ι × ℤ, StepOn z (slit p) ∧ ∀ u, (w (z u).1).Hit p (z u).2 (u+j) := by
  choose z hz using fun u => (hw.tile (u + j)).exists
  have h : StepOn (fun u i => (after p (w i).start (u+j), after p (w i).stop (u+j))) (slit p) :=
    StepOn.pi fun _ => (step_after_add ..).pair (step_after_add ..)
  refine ⟨z, h.of_fiber (fun u _ v _ e => ?_), hz⟩
  refine (hw.tile (v+j)).unique ?_ (hz v)
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj (congrFun e (z u).1)
  exact hit_iff.mpr (e₁ ▸ e₂ ▸ hit_iff.mp (hz u))

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (d : S.Dial) (b : Option S.clock.Aux)

namespace Coil

lemma step_amplitudes (j) :
    StepOn (fun u (z : S.clock.Panel → (FrameC p)ˣ) => amplitude d z b (u+j)) (slit p) := by
  have h : StepOn (fun u (t : S.Tooth b) =>
      (after p (d.time t) (u+j),after p shutter (u+j))) (slit p) :=
    StepOn.pi fun _ => (step_after_add ..).pair (step_after_add ..)
  refine h.of_fiber (fun u _ v _ e => ?_)
  ext1 z
  rw [amplitude_eq,amplitude_eq]
  refine Finset.prod_congr rfl fun t _ => ?_
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj (congrFun e t)
  rw [single,single,e₁,e₂]

lemma step_amplitude (z : S.clock.Panel → (FrameC p)ˣ) (j) :
    StepOn (fun u => amplitude d z b (u+j)) (slit p) :=
  (step_amplitudes d b j).map (· z)

end Coil

lemma Dial.step_swing (p : Nat.Primes) (j) :
    StepOn (fun u => d.swing b p (u+j)) (slit p) :=
  (StepOn.pi (F := fun u (t : S.Tooth b) =>
    (d.mult t : ℤ) * (after p (d.time t) (u+j) - after p shutter (u+j))) fun t =>
      (step_after_add ..).map₂ (step_after_add ..)
        (fun k k' => (d.mult t : ℤ) * (k - k'))).map (fun f => ∑ t, f t)

namespace Scope.Plate

variable {l : S.Scope p} {a : S.QuakeShape} {s : Bool}

open Matrix.GeneralLinearGroup

lemma step_paths (j) :
    StepOn (fun u (X : l.Plate a s) => (X.path d b j).M u) (slit p) := by
  have h := Coil.step_amplitudes (p := p) d b j
  cases b with
  | none =>
    exact h.map₂ (Cursor.step_main (a.arr s) p d j) (fun A c (X : l.Plate a s) =>
      Fr.rat X.mainRat * scalar _ (A X.z) * X.mainAt c)
  | some i =>
    exact h.map₂ (Cursor.step_aux p d i j) (fun A c (X : l.Plate a s) =>
      scalar _ (A X.z) * X.auxAt i c)

lemma step_path (X : l.Plate a s) (j) :
    StepOn (X.path d b j).M (slit p) :=
  (step_paths d b j).map (· X)

end Scope.Plate
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
