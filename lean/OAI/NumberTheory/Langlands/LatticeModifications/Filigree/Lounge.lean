module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Gem
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Root
public import OAI.NumberTheory.Langlands.LatticeModifications.RadialAPI

/-!
Interface to a geometry of fan charts for horizontal apertures.

* `Lounge.Ready` — assignment of a seal, supporting the whole fan (even
  subfans) at exact lens toll.
* `Lounge.Admits` — finite-detection stencil technology. The detector may
  consult a countable list chosen after the fan; its residues must be in
  a set chosen first.
* `Lounge.Radial` — strengthens Admits: use exact listed radial trajectories.
  The index set of the list is prime-independent!
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Wall MGL FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

structure Lounge (g : Rise l Unit) where
  weave : Brocade (g.shape g.base)
  W : ℝ → Set (stage g).Strings

abbrev Root (g : Rise l Unit) := l.RootDay (g.y ())

namespace Lounge

variable {g : Rise l Unit} (L : Lounge g)

abbrev Seal := L.weave.Seal (l.setting Unit)

/-- Function on pairs. -/
def toll (t : S.FanMap) (D : ℝ) (x : (peak g).Pair) :=
  t.toll l L.W D (fun _ => x.string false) x.label

lemma toll_sub {s t : S.FanMap} (h : s.Sub t) : L.toll s ≤ L.toll t :=
  fun D _ => h.toll_le _ _ D _ _

def Aligned (t : S.FanMap) (c : L.Seal) : Prop :=
  letI := (l.setting Unit).action
  ∀ s : S.FanMap, s.Sub t → ∀ {U}, s.Represents l U →
    ∀ (D : ℝ), 0 < D → ∀ (x : (stage g).Strings) d,
      L.weave.toll c (stage g) (Coil.beta p) (fun _ => rfl) U D x
        ((l.setting Unit).plaques.diagram (fun _ => d)) = s.toll l L.W D x d

lemma Aligned.sub {L : Lounge g} {t s} {c : L.Seal}
    (h : L.Aligned t c) (hst : s.Sub t) : L.Aligned s c :=
  fun _ h' => h _ (Set.Subset.trans h' hst)

def Ready : Prop := ∀ t, ∃ c, L.Aligned t c

def Admits (Y : Set (Root g)) : Prop :=
  ∀ t, ∃ M : Type, Countable M ∧ ∃ a : Gem g M, a.Cut (L.toll t) Y

end Lounge

variable {a : S.QuakeShape}
abbrev Inlay (a : S.QuakeShape) := Mosaic (a.arr false).word
abbrev Radii (m : Inlay a) := a.Radii false m
abbrev Draw (t : S.FanMap) (m : Inlay a) :=
  Fin t.n × m.Levels × m.Bases ℤ

section
variable {t : S.FanMap} {m : Inlay a}

/-- Radial pose for an index. -/
abbrev beamPose (r : Radii m) (l : S.Scope p) (h : Fin t.n → MGL S.n (Adele F)) (i : Draw t m) :=
  a.mint false l m i.2.1
    (r.base (h i.1) p l * m.sendBases (Int.castRingHom _) i.2.2)

theorem count_draw : Countable (Draw t m) := by
  have : Countable (Matrix (Fin S.n) (Fin S.n) ℤ) :=
    inferInstanceAs (Countable (Fin S.n → Fin S.n → ℤ))
  have : Countable (Mosaic.Mat S.n ℤ) :=
    Units.val_injective.countable
  infer_instance

end

namespace Lounge

variable {g : Rise l Unit} (L : Lounge g) (Y : Set (Root g))

def Radial (m : Inlay (g.y ())) (r : Radii m) : Prop :=
  ∀ (t : S.FanMap) (h : Fin t.n → MGL S.n (Adele F)),
    ∃ a : Gem g (Draw t m), a.Cut (L.toll t) Y ∧
      (∀ i, a.foot i = t.foot l i.1) ∧
      ∀ i, a.pose i = beamPose r l (t := t) h i

lemma Radial.admits {L : Lounge g} {Y m r} (h : L.Radial Y m r) : L.Admits Y := by
  intro t
  obtain ⟨a, ha, _⟩ := h t (fun _ => 1)
  exact ⟨_, count_draw (t := t) (m := m), a, ha⟩

end Lounge

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
