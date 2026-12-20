module

public import OAI.NumberTheory.ShaFiniteness.FS.Supported
public import OAI.NumberTheory.ShaFiniteness.Tape.Spec
public import OAI.NumberTheory.ShaFiniteness.Tape.Cuts

/-!
# Spectator stability for rational operators
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Tape

open Op Stage Obj

variable {D : Script} {S : Square D} {t : Tape S} [t.Register]
    {f : D.R} {U : t.Cut}

lemma Sp.stable (h : t.Sp U) (hf : f.Rat D.n) (hp : f.Pure) :
    t.Stable f U := by
  obtain ⟨x,hx,hg,hg'⟩ := hf
  have e := t.act_scalar_bijective hg.rat (scalar_scalar _) (scalar_ne_zero hx)
  have hle := h hg' ((pure_scalar _).mul hp)
  unfold Stable at *
  rw [t.act_mul hg.rat ⟨x,hx,hg,hg'⟩, Hom.mul_map, Hom.gc,
    (h hg (pure_scalar _)).hom.comap_eq e.1] at hle
  exact hle

lemma Sp.spec (h : t.Sp U) : SpecAction.Stable D.n t.act U :=
  fun _ => h.stable

lemma Sp.stable_of_supported (h : t.Sp U) (hf : f.Rat D.n)
    {H : Set Gate} (hs : f.Supported H)
    (hg : ∀ g ∈ H, t.Stable (gate g) U) :
    t.Stable f U :=
  h.spec.supported t.specAction hf hs hg

end OAI.NumberTheory.ShaFiniteness.Tape
