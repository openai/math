module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Pad.Step
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Pad.Lift
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Split

import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Closure
import OAI.ArithmeticGeometry.Langlands.ReampClosure
import OAI.CategoryTheory.Langlands.DensityClosure

/-!
# Assembly for stepped placement

First supply batteries at each component from a chosen passive
category there, with tags by source slots.
Then work at any amplification on the internal batteries from such choices.
For promotion to an Extension use `Placement.designation` below (even when
not going through these placement choices).
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Pad

open ArithmeticGeometry.Langlands
open Expand Slots
open scoped Ac

/-- With the matching and splitting assumption, supply
amplification at a component. Use batteries from N (slots for
all length-one wires), while providing for copies tagged by α. -/
theorem component
    {N G : Ac.{0}}
    [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
    [Tensor G] [Abel G] [Measured G] [TensorMeasured G] [QLinear G] [AllLengths G]
    (j : TFun N G) (length : ∀ X, len G (j X) = len N X)
    (α : Type)
    (qualifies : ∀ K : PackOn (book (Color N α)) G,
      K.Small (len G) →
      (∀ X, len N X = 1 → ∃ i, Nonempty (IsoA (j X) (K.bat i))) →
        Matches K ∧ Splits K) :
    ∃ (J : PackOn (book (Color N α)) N) (V : Amplified (J.after j)),
      (∀ v, Nonempty (IsoA (J.bat (single v)) v.1.1.1)) ∧
      J.Small (len N) ∧ HasCopies (J.after j) (tagged N) ∧
      (∀ X, len N X = 1 → ∃ i, Nonempty (IsoA (j X) ((J.after j).bat i))) ∧
      V.w.Sound := by
  obtain ⟨J, h, small, rich, copies⟩ := copies_pack N α
  have sm : (J.after j).Small (len G) := fun i => (length _).trans (small i)
  have contains (X) (hx : len N X = 1) : ∃ i, Nonempty (IsoA (j X) ((J.after j).bat i)) := by
    obtain ⟨i, ⟨e⟩⟩ := rich X hx
    exact ⟨i, ⟨j.iso e⟩⟩
  obtain ⟨V, d⟩ := supply sm
  exact ⟨J, V, h, small, copies.after j, contains,
    (V.sound_iff d).mpr ⟨inferInstance, qualifies _ sm contains⟩⟩

variable {M : Ac.{0}} [Tensor M] [Abel M] [Measured M] [TensorMeasured M]

section

variable {κ I : Type} (U : UFrame I) [Serre.Available.{0}]
  {S : I → Store.{0}} {B : ∀ i, ChartBook (S i)}
  {G : I → Ac.{0}} [∀ i, Abel (G i)] [∀ i, Tensor (G i)]
  [∀ i, Measured (G i)] [∀ i, TensorMeasured (G i)]
  {K : PackOn (book κ) M}
  {J : ∀ i, PackOn (B i) (G i)}
  {tag : ∀ i, Slot κ → (B i).Chart → Prop}

/-- At the internal batteries (any with copies tagged by original slots;
take components as above to use one slot for each original slot),
place source batteries. -/
theorem internal
    (h : ∀ i, (J i).Small (len _)) (copies : ∀ i, HasCopies (J i) (tag i))
    (F : TFun M (U.ranked G).cat) (faithful : F.toAF.Faithful)
    (A : Amplified K) [A.w.Sound]
    (V : Amplified (Step.pack (U := U) h)) [V.w.Sound]
    {r s : Set (Slot κ)} (d : Disjoint r s)
    {R} (hR : (U.store S).Bank R) (hc : (U.store S).Bank Rᶜ) :
    ∃ p : SplitPlacement (K.after F) (Step.pack h),
      p.placement.Into r R ∧ p.placement.Into s Rᶜ ∧
      ∀ x i, tag i x (p.chart (single x) i) := by
  obtain ⟨q, disj, r_ok, s_ok, tags⟩ :=
    (HasCopies.step U h copies).plan_into V.matches_sound (A.small_after F faithful) d hR hc
  obtain ⟨p, rfl, into⟩ := q.place_into disj
  exact ⟨p, into _ _ r_ok, into _ _ s_ok, tags⟩

end

variable {L : Ac.{0}} [Tensor L] [Abel L] [Measured L] [TensorMeasured L]
  {S T : Store.{0}} {B : ChartBook S} {C : ChartBook T}
  {K : PackOn B M} {J : PackOn C L} {F : TFun M L}

/-- Any placement with the two bank conditions gives a Hoist and designation
for the Bridge; also the second support promotion and exact formula. -/
theorem Placement.designation
    (p : Placement (K.after F) J) (A : Amplified K) [A.w.Sound] (V : Amplified J)
    {r s} (hr : S.Bank r) (hs : S.Bank s)
    {R} (hrR : p.Into r R) (hsR : p.Into s Rᶜ) :
    ∃ (m : Hoist A.w (V.w.pull F)) (d : m.Designation),
      d.seed r = R ∧ m.Into s (d.seed r)ᶜ ∧
      ∀ i {X Y} (f : Mor (K.bat i ⊗ₒ X) (K.bat i ⊗ₒ Y)),
        m.read (m.push.map (A.feed i f)) =
          V.feed (p.chart i) ((p.factor i).promote
            ((F.mul ..).hom ≫ₐ F.map f ≫ₐ (F.mul ..).inv)) := by
  have := reamp.{0}
  obtain ⟨m, h, into⟩ := p.hoist A V.toPacked
  obtain ⟨d, hd⟩ := m.designate _ _ (into _ _ hr hrR)
  exact ⟨m, d, hd, by rw [hd]; exact into _ _ hs hsR, @h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Pad
