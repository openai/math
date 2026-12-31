module

public import OAI.NumberTheory.Langlands.LatticeModifications.Strip
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Lookout
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Residents

/-!
# Purity and strips for marker lookouts

For a note, the campaign looks at all marks in the selector. We
make this selection homogeneous on two stickers; both raw readings
then are constant through the strip and equal to the selected prices.
The shallow depth needed is set before choosing the lookout.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Airspace

open Worth Wall Campaign Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {s : Spire l} {Ω : Set (Offset S.n F)}
  {a : Airspace s} {k : Mask S}

variable {hΩ : Ω.Nonempty} {P : Dome (l.imprint hΩ) a.fan}
  {n : ℕ} {j : ℝ} {d : P.Fees}

abbrev Quote (a : Airspace s) (Ω : Set (Offset S.n F)) :=
  l.Imprint Ω → a.scene.duo.Strings → ℝ

abbrev ScopeGlass (a : Airspace s) (Ω : Set (Offset S.n F)) :=
  Lookout a.scene.duo.Strings (l.Imprint Ω) (Poster l Swivel.B)

structure ReadsStrip (L : a.ScopeGlass Ω) (k : Mask S)
    (p : a.Quote Ω) (c : s.Pair → ℝ) : Prop where
  honest {b} : b ∈ L.watch → (ticketed l Ω k).Honest b.toPacket
  prime {b} : b ∈ L.watch → (ticketed l Ω k).Prime b.toPacket
  sel {b} : b ∈ L.watch → b.sel.Nonempty
  flat {b} : b ∈ L.watch → a.Flat p c (L.R/2) b

abbrev Tests (a : Airspace s) (Ω : Set (Offset S.n F)) :=
  a.scene.duo.Strings → Finset (Set (l.Imprint Ω))

abbrev Plaid (hΩ : Ω.Nonempty) (t : a.Tests Ω) : Prop :=
  letI := (l.imprint hΩ).action
  ∀ x, ∀ s ∈ t x, s ∈ (l.imprint hΩ).plaques.large

structure Aligns (k : Mask S) (t : a.Tests Ω) (L : a.ScopeGlass Ω) : Prop where
  honest {b} : b ∈ L.watch → (ticketed l Ω k).Honest b.toPacket
  pure {b} : b ∈ L.watch → (ticketed l Ω k).Pure (t b.x) b.toPacket
  sel {b} : b ∈ L.watch → b.sel.Nonempty

def CanAlign (hΩ : Ω.Nonempty) (k : Mask S) (good : a.ScopeGlass Ω → Prop) : Prop :=
  ∃ (t : a.Tests Ω) (r : ℝ), Plaid hΩ t ∧ ∀ L, r ≤ L.R → Aligns k t L → good L

lemma Aligns.mono {L : a.ScopeGlass Ω} {t t' : a.Tests Ω} (h : Aligns k t L)
    (sub : ∀ x, t' x ⊆ t x) :
    Aligns k t' L :=
  ⟨h.honest, fun b => ⟨(h.pure b).1,fun _ hs => (h.pure b).2 _ (sub _ hs)⟩, h.sel⟩

lemma CanAlign.and {g h : a.ScopeGlass Ω → Prop}
    (c : CanAlign hΩ k g) (d : CanAlign hΩ k h) :
    CanAlign hΩ k (fun L => g L ∧ h L) := by
  classical
  obtain ⟨t,r,u,f⟩ := c
  obtain ⟨t',r',u',f'⟩ := d
  refine ⟨fun x => t x ∪ t' x, max r r', ?_, ?_⟩
  · exact fun x _ hs => (Finset.mem_union.mp hs).elim (u x _) (u' x _)
  intro L le e
  obtain ⟨p,p'⟩ := max_le_iff.mp le
  exact ⟨f L p (e.mono fun _ => Finset.subset_union_left),
    f' L p' (e.mono fun _ => Finset.subset_union_right)⟩

lemma Card.moor {f} (h : a.Card P n) (ink : a.Inks P n d f) :
    a.CanAlign hΩ k (fun L =>
      ReadsStrip L k (a.post P n j d) (a.reading n k j f)) := by
  let := (l.imprint hΩ).action
  obtain ⟨r,plateau⟩ := h.stationary.level
  obtain ⟨t,u,eq⟩ := sticker_tests (a.sticker P n j d) (h.stationary.lc _ _)
  refine ⟨t,r*2,u,fun L le e => ⟨e.honest,fun b => (e.pure b).1,e.sel,fun b => ?_⟩⟩
  exact h.flat_note ink (plateau _ _ _ ((le_div_iff₀ zero_lt_two).mpr le))
    (e.honest b) (e.pure b).1 (fun _ hz _ hy =>
      eq _ _ _ fun _ hs => (e.pure b).2 _ hs _ hz _ hy)

end OAI.NumberTheory.Langlands.LatticeModifications.Airspace
