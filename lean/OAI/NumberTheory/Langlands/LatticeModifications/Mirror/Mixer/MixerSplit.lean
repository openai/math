module

public import OAI.NumberTheory.Langlands.LatticeModifications.CubeBoard
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Mixers from books
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Mixer
open scoped Ac
open RotorSet

variable {N : Ac.{0}} [Tensor N]

private lemma flip {A B P : N} (e : IsoA A B) {x : Mor A (P ⊗ₒ A)} {y : Mor B (P ⊗ₒ B)}
    (h : Carries e.hom x y) :
    Carries e.inv y x :=
  h.cancel e.hom_isIso (by rw [e.hom_inv]; exact carries_aid x)

/-- Split off each axis of book carriers. -/
lemma split_book {ι α : Type} [DecidableEq α] {b : Book N α} {Y : ι → N}
    (t : ∀ H i, Mor (b.v H) (Y i ⊗ₒ b.v H))
    {j : ι → α} {F H : Finset α}
    (hb : b.Strong F) (sub : H ⊆ F)
    (hc : ∀ i {A B}, CatWords A B H → j i ∈ A →
      Carries (b.mul A B H) (pad (t A i) _) (t H i))
    (hj : Function.Injective j) (hm : ∀ i, j i ∈ H)
    (i) (x : Spigot (Y i)) (e : IsoA x.carrier (b.v {j i}))
    (he : Carries e.hom x.val (t {j i} i)) :
    Split ⟨_, t H⟩ i x := by
  let A := H \ {j i}
  have d : CatWords {j i} A H := cat_sdiff (Finset.singleton_subset_iff.mpr (hm i))
  let D := b.v A
  let q : IsoA (D ⊗ₒ x.carrier) (b.v H) :=
    ((IsoA.refl D).tensor e).trans (hb.mul_iso d.symm sub).iso
  have eq : q.hom = aid D ⊗ₐ e.hom ≫ₐ b.mul A {j i} H := rfl
  refine ⟨D, q.symm, flip q ?_, ?_⟩
  · apply (carries_carry _ (tBraid x.carrier D)).cancel (tBraid ..).hom_isIso
    have p := (he.tensor (aid D)).seq (hc i d (Finset.mem_singleton_self _))
    have : (tBraid ..).hom ≫ₐ q.hom = e.hom ⊗ₐ aid D ≫ₐ b.mul {j i} A H := by
      rw [eq, hb.braid d sub]
      strings
    rw [this]
    exact p
  · intro k hne
    refine ⟨t A k, flip q ?_⟩
    have hk : j k ∈ A :=
      Finset.mem_sdiff.mpr ⟨hm k, by simpa using hj.ne hne⟩
    rw [eq]
    exact ((carries_aid _).tensor e.hom).seq (hc k d.symm hk)

end OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Mixer
