module

public import OAI.NumberTheory.Langlands.LatticeModifications.Trundle
public import OAI.NumberTheory.Langlands.LatticeModifications.Solstice
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Glide

/-!
# Augmentation transport
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open PIT Supply Emission Lab _root_.CategoryTheory Probe

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I}
  {T : Theme I} {x : Years K T} {p : ∀ i, Lamp (x i).bench}
  {F G : Face} {a : ℚ} {m n : T.Records} {b : x.Buttons} {s : ℕ → ℕ}
  {t : Torches x p} {d : Deck U}


namespace Torches

def prints (t : Torches x p) (F : Face) (m n : T.Records) (s : ℕ → ℕ) (w : Fee) :
    (t.works F m s w).Revision (x.machine n).R :=
  (t.works F n s w).allow

lemma prints_spec (k : ∀ᶠ i in U.f, (t i).Aligns F (m i) (n i)) (w : Fee) :
    (t.works F m s w).Prints (m.station U F) (t.prints F m n s w) := by
  filter_upwards [k] with i e
  intro _ _ _ c
  exact e.reissue _ _ c.legal c.fits c.plain

variable [Serre.Available.{0}] [Service] [Forge.DialLaw] {r : ℝ}
  (h : t.Backed U F a m b s) (g : t.Backed U F a n b s)
  (k : Theme.Records.Augment U F m F n r)
  (aligns : ∀ᶠ i in U.f, (t i).Aligns F (m i) (n i))
  (i : (x.stage U).Includes F m F n)
include h g k aligns

lemma print_pair {σ : Type} [Finite σ] (f : σ → Fee) (live : ∀ v, (f v).Live F a) :
    ∃ D : σ → ℕ, ∃ A : Abacus (x.machine m) ℚ (Line ℚ D), ∃ B,
      A.Valid (t.bill U F a m) (Fee.stencil F f) 1 (.id _) ∧
      Abacus.Valid B (t.bill U F a n) (Fee.stencil F f) r⁻¹ (i.seeds _) ∧
      Slider (M := x.machine m) (R := (x.machine n).R) (t.bill U F a m) (t.bill U F a n)
        (.id _) (i.seeds _) A B := by
  have old := h.choose_spec.age
  have new := g.choose_spec.age
  obtain ⟨z,_,_,za,zb,twin⟩ := Forge.Factory.slider
    (M := x.machine m) (R := (x.machine n).R)
    (p := t.works F m s ∘ f) (q := fun j => t.prints F m n s (f j))
    (B := t.bill U F a m) (C := t.bill U F a n) (θ := dial f) (θ' := dial f)
    (φ := .id _) (f := i.seeds _)
    (h.choose_spec.factory h.life.peer live)
    (g.choose_spec.factory g.life.peer live).backs
    h.basic g.basic h.life.polished.toSetup (old.tester new k) (fun _ _ => rfl)
    (Playbill.skid (M := x.machine m) (R := (x.machine n).R) (C := t.bill U F a n)
      (.id _) h.life.polished.toSetup i.slated (.id _) (fun _ => rfl))
    (fun j => prints_spec aligns _) (fun _ _ => rfl)
    (k.scaled old new.sound) (inv_pos.mpr k.pos)
  refine ⟨_, _, _, ?_, ?_, twin⟩
  · rw [← stove (p := m)]
    exact za
  · rw [← stove (p := n)]
    exact zb
where
  stove {p : T.Records} :
      (t.bill U F a p).edict.stencil 0 (dial f) = Fee.stencil F f :=
    stencil_eq

variable [CanvasLaw] [CastLaw] [Test.RFLaw] [HarborCore] [OpenWater] [SwitchgearAPI] [LoginLaw]

lemma lift (z) :
    Lift (A := t.scene U F a m) (B := t.scene U F a n) z (i.seeds _) r := by
  have lit := h.choose_spec.lit
  obtain ⟨_,_,_,va,vb,s⟩ := print_pair h g k aligns i _ (fan_live lit.unary lit.pos)
  obtain ⟨w,_⟩ := pass_through h g i aligns
  have e := w.faired s h.basic g.basic (va.loaded h.life.polished.toSetup)
    (vb.loaded g.life.polished.toSetup) 1 r⁻¹
  rw [one_div, inv_inv] at e
  exact lift_pair h g va vb e z

end Torches

namespace Boost

variable [Serre.Available.{0}] [Service] [Forge.DialLaw] [CanvasLaw] [CastLaw] [Test.RFLaw] [HarborCore] [OpenWater] [SwitchgearAPI] [LoginLaw]
  [DayLaw] [BookLaw] [SealLaw]
  {t : Narrow x} {r : ℝ} (g : Boost U b s F a t m n r)
include g

lemma forth (c z : Seal.Mode) :
    BP.Fly c (railPath F) (t.gadget U F a m z) (t.gadget U F a n z)
      ((bareDepot K c).incl U x F m n) r := by
  obtain ⟨_,h⟩ := Torches.lift g.left g.right g.aug g.aligns g.includes z
  exact g.forth_step h

end Boost
end OAI.NumberTheory.Langlands.LatticeModifications.XP
