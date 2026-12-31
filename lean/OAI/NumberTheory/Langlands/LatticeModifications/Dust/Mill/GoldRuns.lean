module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Mill.Gold
import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Mixer.MixerSplit
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts

/-!
# Dominance for actual mill multipliers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust.Mill
open scoped Ac

variable {α ι : Type} [DecidableEq α] {F : Finset α} {H : Finset (Finset α)}

section
open RotorSet
variable {N : Ac.{0}} [Tensor N] {m : Mill N α} {rank : N → ℝ} {j : ι → Finset α}

lemma Valid.duos_runs (h : m.Valid F) (hl : m.Light rank F) (sub : H ⊆ F.powerset)
    (hj : Function.Injective j) (hm : ∀ i, j i ∈ H) :
    (m.duos H j).Runs rank (fun i => m.duo {j i} (j i)) where
  one := hl _ sub
  single i := hl _ (Finset.singleton_subset_iff.mpr (sub (hm i)))
  split := fun i => Mirror.Mixer.split_book (fun H i => m.r.turn H (j i))
    h.rotor.strong sub (fun _ _ _ d => h.rotor.carries d sub) hj hm
      i _ (.refl _) (carries_aid _)

private lemma proj_carries {A B D P Q : N} {x : Mor A (P ⊗ₒ A)} {y : Mor B (P ⊗ₒ B)}
    {f : Mor (A ⊗ₒ D) B}
    (h : Carries f (pad x D) y) (p : Mor P Q) :
    Carries f (pad (x ≫ₐ p ▷ₐ _) D) (y ≫ₐ p ▷ₐ _) := by
  unfold Carries at *
  rw [← Mor.seq_assoc, h]
  unfold pad
  strings

lemma Valid.solos_runs (h : m.Valid F) (hl : m.Light rank F) (sub : H ⊆ F.powerset)
    (hj : Function.Injective j) (hm : ∀ i, j i ∈ H) (k : ι → Bool) :
    (m.solos H j k).Runs rank (fun i => m.solo {j i} (j i) (k i)) where
  one := hl _ sub
  single i := hl _ (Finset.singleton_subset_iff.mpr (sub (hm i)))
  split := fun i => Mirror.Mixer.split_book (fun H i => m.turn H (j i) (k i))
    h.rotor.strong sub
    (fun i _ _ d hj => proj_carries (h.rotor.carries d sub hj) (m.proj _ (k i)))
      hj hm i _ (.refl _) (carries_aid _)

end

namespace Gold
variable {A : Mirror.Gear} {m : Mill A.N α} {j : Finset α}

private lemma dives {X : A.N} {x : Spigot X} (hx : A.c.rank x.carrier = 1) :
    A.c.Dives (tUnit _) ⊤ x :=
  ⟨hx, x.carrier, hx, (tLUnit _).symm, by rw [A.c.wr_top]; exact le_top⟩

lemma duo_beats (h : Gold A m F) (sub : H ⊆ F.powerset) (hj : j ∈ H)
    {x : Spigot (m.double j)} (hx : A.c.rank x.carrier = 1) :
    A.c.Beats (m.duo H j) x :=
  (h.duo_star sub hj).beats x (dives hx)

lemma solo_beats (h : Gold A m F) (sub : H ⊆ F.powerset) (hj : j ∈ H)
    (k) {x : Spigot (m.b.v j)} (hx : A.c.rank x.carrier = 1) :
    A.c.Beats (m.solo H j k) x :=
  (h.solo_star sub hj k).beats x (dives hx)

end Gold
end OAI.NumberTheory.Langlands.LatticeModifications.Dust.Mill
