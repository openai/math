module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Block
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Equality of carried cost data
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palet
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
  (G : Palet N C) {X Y Z : N}

open Mirror RotorSet

variable {D E F : N}

structure Same (f : Mor (X ⊗ₒ D) (Z ⊗ₒ D)) (g : Mor (X ⊗ₒ E) (Z ⊗ₒ E)) : Prop where
  rank : G.rank D = G.rank E
  cost (A : G.Cut X) (B : G.Cut Z) :
    G.cost (G.wr A D) f (G.wr B D) = G.cost (G.wr A E) g (G.wr B E)

section

variable {G} {f : Mor (X ⊗ₒ D) (Z ⊗ₒ D)} {g : Mor (X ⊗ₒ E) (Z ⊗ₒ E)}
  {j : Mor (X ⊗ₒ F) (Z ⊗ₒ F)}

lemma Same.symm (h : G.Same f g) : G.Same g f :=
  ⟨h.rank.symm, fun A B => (h.cost A B).symm⟩

lemma Same.trans (h : G.Same f g) (k : G.Same g j) : G.Same f j :=
  ⟨h.rank.trans k.rank, fun A B => (h.cost A B).trans (k.cost A B)⟩

end

lemma same_pad (x : Mor D (Y ⊗ₒ D)) (hE : G.rank E = 1) (f : Mor (X ⊗ₒ Y) Z) :
    G.Same (plug x f) (plug (pad x E) f) where
  rank := by rw [G.isRank.tensor, hE, mul_one]
  cost A B := by
    rw [← mul_one (G.cost ..), ← hE, ← G.cost_wr]
    apply (G.assoc_wr_wr ..).cost (G.assoc_wr_wr ..)
    unfold plug pad
    strings

lemma same_carries {x : Mor D (Y ⊗ₒ D)} {y : Mor E (Y ⊗ₒ E)}
    (e : IsoA D E) (h : Carries e.hom x y) (f : Mor (X ⊗ₒ Y) Z) :
    G.Same (plug x f) (plug y f) where
  rank := G.isRank.iso e
  cost A B := by
    apply (G.wl_wr A e.hom_isIso).cost (G.wl_wr B e.hom_isIso)
    unfold plug
    rw [← Mor.seq_assoc (X ◁ₐ e.hom), ← wl_seq, h]
    strings

lemma same_last (x : Mor D (Y ⊗ₒ D)) (hE : G.rank E = 1) (f : Mor (X ⊗ₒ Y) Z) :
    G.Same (plug x f) (plug (Mixer.last x E) f) :=
  (G.same_pad x hE f).trans (G.same_carries _ (carries_carry ..) f)

lemma same_mixer {ι : Type} {U : ι → N} {m : Mixer U} {x : ∀ j, Spigot (U j)}
    (h : m.Runs G.rank x) (j : ι) (f : Mor (X ⊗ₒ U j) Z) :
    G.Same (plug (x j).val f) (plug (m.send j) f) := by
  obtain ⟨E,e,w,_⟩ := h.split j
  have r := G.isRank.iso e
  rw [h.one, G.isRank.tensor, h.single, mul_one] at r
  exact (G.same_last _ r.symm f).trans (G.same_carries e w f).symm

lemma plug_proj {Y' : N} (x : Mor D (Y ⊗ₒ D)) (q : Mor Y Y')
    (f : Mor (X ⊗ₒ Y') Z) :
    plug x (X ◁ₐ q ≫ₐ f) = plug (x ≫ₐ q ▷ₐ D) f := by unfold plug; strings

lemma exists_pair (x y : Spigot Y) (hx : G.rank x.carrier = 1)
    (hy : G.rank y.carrier = 1) :
    ∃ z : Spigot (bip Y Y), G.rank z.carrier = 1 ∧
      ∀ {X Z : N} (f : Mor (X ⊗ₒ Y) Z),
        G.Same (plug x.val f) (plug z.val (X ◁ₐ bip.fst ≫ₐ f)) ∧
        G.Same (plug y.val f) (plug z.val (X ◁ₐ bip.snd ≫ₐ f)) := by
  let a := pad x.val y.carrier
  let b := Mixer.last y.val x.carrier
  let T := tRight (x.carrier ⊗ₒ y.carrier)
  let z : Spigot (bip Y Y) := ⟨_, bip.lift a b ≫ₐ (T.bipIso _ _).inv⟩
  have za : z.val ≫ₐ bip.fst ▷ₐ z.carrier = a := by
    change (_ ≫ₐ (T.bipIso _ _).inv) ≫ₐ T.map _ = _
    rw [Mor.seq_assoc, AF.bipIso_inv_fst, bip.lift_fst]
  have zb : z.val ≫ₐ bip.snd ▷ₐ z.carrier = b := by
    change (_ ≫ₐ (T.bipIso _ _).inv) ≫ₐ T.map _ = _
    rw [Mor.seq_assoc, AF.bipIso_inv_snd, bip.lift_snd]
  refine ⟨z, ?_, ?_⟩
  · change G.rank (_ ⊗ₒ _) = 1; rw [G.isRank.tensor, hx, hy, mul_one]
  · intro X Z f
    rw [plug_proj, plug_proj _ bip.snd, za, zb]
    exact ⟨G.same_pad _ hy _, G.same_last _ hx _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Palet
