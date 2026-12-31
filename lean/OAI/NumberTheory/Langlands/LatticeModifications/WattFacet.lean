module

public import OAI.NumberTheory.Langlands.LatticeModifications.Organ
public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial.Watt

/-!
# Diamond echoes after powering

A split sticker obeys an exact image identity in the star product.
The identity survives a compatible spectator factorisation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open scoped Ac
open Depths

section shuffle
variable {C : Ac} [Abel C] [SemTensor C] [TensorRightExact C]
  {A B D E : C}

private lemma shuffle (x : Sb A) (y : Sb B) (z : Sb D) (w : Sb E) :
    (tInterchange ..).hom.push ((x.tensor y).tensor (z.tensor w)) =
      (x.tensor z).tensor (y.tensor w) := by
  have h := congrArg Mor.range
    (tInterchange_nat x.incl y.incl z.incl w.incl)
  simpa only [Mor.range_seq, Mor.range_tensor, Sb.range_incl, (tInterchange ..).hom_epic.range, Mor.push_top]
    using h

end shuffle

section state
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C]
  {X Y Z A B D E F G : FB C}
  (f : Mor Z (X ⊗ₒ Y))
  (p : IsoA G (E ⊗ₒ F))
  (a : IsoA (X ⊗ₒ E) A)
  (b : IsoA (Y ⊗ₒ F) B)
  (d : IsoA (Z ⊗ₒ G) D)
  {W : ℝ}


private def amp (x : Sb (win W X)) : Sb (win W A) :=
  ((win W).map a.hom).push (x.tensor (⊤ : Sb (win W E)))

private lemma amp_down (s) (x : Sb (win W X)) :
    amp a ((tau s _).push x) = (tau s _).push (amp a x) := by
  unfold amp
  rw [← Mor.seq_push _ (tau s _), ← tau_nat, Mor.seq_push]
  change _ = Mor.push _ ((tau s (_ ⊗ₒ _)).push _)
  rw [tau_tensor_right, Sb.push_tensor, Mor.aid_push]

private def powered : Mor D (A ⊗ₒ B) :=
  d.inv ≫ₐ (f ⊗ₐ p.hom ≫ₐ (tInterchange ..).hom) ≫ₐ (a.hom ⊗ₐ b.hom)

private lemma powered_push (z : Sb (win W Z)) :
    ((win W).map (powered f p a b d)).push (amp d z) =
      (((win W).map a.hom) ⊗ₐ (win W).map b.hom).push
        ((tInterchange ..).hom.push
          ((((win W).map f).push z).tensor
            ((⊤ : Sb (win W E)).tensor (⊤ : Sb (win W F))))) := by
  unfold powered amp
  rw [← Mor.seq_push, ← AF.map_seq, ← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq, AF.map_seq,
    Mor.seq_push, AF.map_seq, Mor.seq_push]
  have e :
      ((win W).map (f ⊗ₐ p.hom)).push (z.tensor ⊤) =
        ((((win W).map f).push z).tensor
            ((⊤ : Sb (win W E)).tensor (⊤ : Sb (win W F)))) := by
    have ep : ((win W).map p.hom).Epic := ((win W).iso p).hom_epic
    change ((win W).map f ⊗ₐ (win W).map p.hom).push _ = _
    rw [Sb.push_tensor, Mor.push_top, ep.range,
      show (⊤ : Sb (win W E)).tensor (⊤ : Sb (win W F)) = ⊤ from speaker_top W F]
  rw [e]
  rfl

private def stereo (u : Sb (win W X ⊗ₒ win W Y)) : Sb (win W A ⊗ₒ win W B) :=
  (((win W).map a.hom) ⊗ₐ (win W).map b.hom).push
    ((tInterchange ..).hom.push
      (u.tensor ((⊤ : Sb (win W E)).tensor (⊤ : Sb (win W F)))))

private lemma stereo_tensor (x : Sb (win W X)) (y : Sb (win W Y)) :
    stereo a b (x.tensor y) = (amp a x).tensor (amp b y) := by
  rw [stereo, shuffle, Sb.push_tensor]
  rfl

private lemma stereo_down (s) (u : Sb (win W X ⊗ₒ win W Y)) :
    stereo a b ((tau s _).push u) = (tau s _).push (stereo a b u) := by
  unfold stereo
  rw [← Mor.seq_push _ (tau s _), ← tau_nat, Mor.seq_push,
    ← Mor.seq_push _ (tau s _), ← tau_nat, Mor.seq_push, tau_tensor_right s (win W X ⊗ₒ win W Y),
    Sb.push_tensor, Mor.aid_push]

variable [StarTensor C] [WindowTensor C]

private lemma stereo_facet {h : ℝ} (hh : 0 ≤ h) (hw : h ≤ W)
    (x : Sb (win W X)) (y : Sb (win W Y))
    (hx : Killed h x.obj) (hy : Killed h y.obj) :
    stereo a b (facet h x y) = facet h (amp a x) (amp b y) := by
  rw [← width_depress hx, ← width_depress hy, amp_down, amp_down,
    facet_depress hh hw, facet_depress hh hw, stereo_down, stereo_tensor]

lemma facet_push_iff (hw : 0 ≤ W) (x : Sb (win W X)) (y : Sb (win W Y)) (z : Sb (win W Z)) (h : ℝ) :
    ((win W).map f).push z = facet h x y ↔
      (prefArrow W f).push z = diamond h x y := by
  rw [← (facet_iso hw X Y).monic.push_injective.eq_iff, push_facet hw, ← Mor.seq_push, prefArrow]

lemma diamond_amp {h : ℝ} (hh : 0 ≤ h) (hw : h ≤ W)
    (x : Sb (win W X)) (y : Sb (win W Y)) (z : Sb (win W Z))
    (hx : Killed h x.obj) (hy : Killed h y.obj)
    (eq : (prefArrow W f).push z = diamond h x y) :
    (prefArrow W (d.inv ≫ₐ (f ⊗ₐ p.hom ≫ₐ (tInterchange ..).hom) ≫ₐ (a.hom ⊗ₐ b.hom))).push
      (((win W).map d.hom).push (speaker W G z)) =
      diamond h (((win W).map a.hom).push (speaker W E x))
        (((win W).map b.hom).push (speaker W F y)) := by
  rw [← facet_push_iff f (hh.trans hw)] at eq
  rw [← facet_push_iff _ (hh.trans hw)]
  change ((win W).map (powered f p a b d)).push (amp d z) = _
  rw [powered_push, eq]
  exact stereo_facet a b hh hw x y hx hy

end state

end OAI.NumberTheory.Langlands.LatticeModifications
