module

public import OAI.NumberTheory.Langlands.Zoom
public import OAI.CategoryTheory.Langlands.EpiGenerates.CoverNatural
public import OAI.NumberTheory.Langlands.StorageCountable
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Vibration of actor endofunctors

Given an active wire isomorphism, moving it to fresh spectator banks gives
eventually-natural isomorphisms after tensor by these wires, firstly on
wires, then by epi-generation on all objects.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ocarina

open CategoryTheory.Langlands

open Mor
open Filter hiding seq_assoc
open scoped Ac

section
variable {A B : Ac} [Abel A] [Abel B] {F G : AF A B}

private theorem over {X Y Z : A} {a : Mor X Y} {p : Mor Y Z} (ha : ExactA a p)
    (hp : p.Epic) (hF : F.RightExact) (hG : G.RightExact)
    (x : IsoA (F X) (G X)) (y : IsoA (F Y) (G Y))
    (e : F.map a ≫ₐ y.hom = x.hom ≫ₐ G.map a) :
    ∃ z : IsoA (F Z) (G Z), F.map p ≫ₐ z.hom = y.hom ≫ₐ G.map p := by
  have e' : G.map a ≫ₐ y.inv = x.inv ≫ₐ F.map a := by
    apply x.hom_epic.cancel.mp
    rw [← seq_assoc, ← e]
    simp
  obtain ⟨ex, f⟩ := hF ha hp
  obtain ⟨ex', g⟩ := hG ha hp
  let b := ex.desc f (y.hom ≫ₐ G.map p) (by rw [← seq_assoc, e, seq_assoc, ex'.seq_eq_zero, seq_zero])
  let c := ex'.desc g (y.inv ≫ₐ F.map p) (by rw [← seq_assoc, e', seq_assoc, ex.seq_eq_zero, seq_zero])

  have hb : F.map p ≫ₐ b = y.hom ≫ₐ G.map p := ex.seq_desc ..
  have hc : G.map p ≫ₐ c = y.inv ≫ₐ F.map p := ex'.seq_desc ..
  refine ⟨⟨b, c, f.cancel.mp ?_, g.cancel.mp ?_⟩, hb⟩
  · rw [← seq_assoc, hb, seq_assoc, hc]; simp
  · rw [← seq_assoc, hc, seq_assoc, hb]; simp

private theorem eventually_choose {I D : Type*} {l : Filter I} [l.NeBot] {p : I → D → Prop}
    (h : ∀ᶠ t in l, ∃ d, p t d) :
    ∃ f : I → D, ∀ᶠ t in l, p t (f t) := by
  classical
  obtain ⟨_, d₀, _⟩ := h.exists
  exact ⟨fun t => if ht : ∃ d, p t d then ht.choose else d₀,
    h.mono fun t ht => by dsimp only; rw [dite_eq_left ht]; exact ht.choose_spec⟩

-- Cf EpiGenerates.extend.
public theorem trill {ι : Sort*} {P : ι → A} (h : EpiGenerates P)
    (hF : F.RightExact) (hG : G.RightExact) {I : Type*} (l : Filter I) [l.NeBot]
    (u : I → ∀ i, IsoA (F (P i)) (G (P i)))
    (hu : ∀ ⦃i j⦄ (f : Mor (P i) (P j)),
      ∀ᶠ t in l, F.map f ≫ₐ (u t j).hom = (u t i).hom ≫ₐ G.map f) :
    ∃ z : I → ∀ X, IsoA (F X) (G X), ∀ ⦃X Y⦄ (f : Mor X Y),
      ∀ᶠ t in l, F.map f ≫ₐ (z t Y).hom = (z t X).hom ≫ₐ G.map f := by
  have key (X) : ∃ z : I → IsoA (F X) (G X), ∀ j (f : Mor (P j) X),
      ∀ᶠ t in l, F.map f ≫ₐ (z t).hom = (u t j).hom ≫ₐ G.map f := by
    obtain ⟨i,p,hp⟩ := h X
    obtain ⟨_,a,ha⟩ := h.rel p
    obtain ⟨z,hz⟩ := eventually_choose ((hu a).mono fun _ => over ha hp hF hG _ _)
    refine ⟨z, fun j f => ?_⟩
    obtain ⟨_,s,g,hs,e⟩ := h.refine f hp
    filter_upwards [hz, hu g, hu s] with t hz' hg hs'
    apply (hF.map_epic hs).cancel.mp
    rw [← seq_assoc, ← F.map_seq, e, F.map_seq, seq_assoc, hz',
      ← seq_assoc, hg, ← seq_assoc (F.map s), hs',
      seq_assoc, seq_assoc, ← G.map_seq, ← G.map_seq, e]
  choose z hz using key
  refine ⟨fun t X => z X t, fun {X Y} f => ?_⟩
  obtain ⟨_,p,hp⟩ := h X
  filter_upwards [hz _ _ (p ≫ₐ f), hz _ _ p] with t hf hp'
  apply (hF.map_epic hp).cancel.mp
  rw [← seq_assoc, ← F.map_seq, hf, ← seq_assoc (F.map p), hp', seq_assoc, G.map_seq]

end


variable {N C : Ac} [Tensor N] [Abel C] [Measured C]
  {F : AF N C} {A : Active F} {S : Store} {rank : N → ℝ}

public theorem vibrate (D : Stored S A) (w : A.Zoom rank) (h : EpiGenerates F)
    {x y : N} (i : IsoA (F x) (F y)) :
    ∃ z : S.Region → ∀ X, IsoA ((w.act.right x) X) ((w.act.right y) X),
      ∀ ⦃X Y⦄ (f : Mor X Y), ∀ᶠ t in S.tails,
        (w.act.right x).map f ≫ₐ (z t Y).hom = (z t X).hom ≫ₐ (w.act.right y).map f := by
  have : ∀ᶠ t in S.tails, ∃ m : S.Move, Disjoint t (S.act m ⊤) := by
    filter_upwards [S.eventually_tiny] with t ht
    obtain ⟨m, hm⟩ := S.bank_top.sdiff ht
    exact ⟨m, disjoint_sdiff_self_right.mono_right hm⟩
  obtain ⟨m, hm⟩ := eventually_choose this
  refine trill h (w.scales x).exact.rightExact (w.scales y).exact.rightExact _
    (fun t X => (w.zip.move X x).trans ((A.wlIso X (D.moveIso (m t) i)).trans (w.zip.move X y).symm)) ?_
  intro X Y f
  obtain ⟨r, hr, hf⟩ := D.exists_tiny f
  filter_upwards [hm, hr.eventually_le] with t hm' hrt
  have c := hf.commute (D.supports_move (m t) i.hom) (hm'.mono_left hrt)
  dsimp only [IsoA.trans]

  have sq (u : N) : (w.act.right u).map f ≫ₐ (w.zip.move Y u).hom =
      (w.zip.move X u).hom ≫ₐ A.wr f u := w.wr f u
  rw [← seq_assoc, sq]
  apply (w.zip.move Y y).hom_monic.cancel.mp
  simp [seq_assoc, sq]
  exact congrArg ((w.zip.move X x).hom ≫ₐ ·) c

end OAI.NumberTheory.Langlands.LatticeModifications.Ocarina
