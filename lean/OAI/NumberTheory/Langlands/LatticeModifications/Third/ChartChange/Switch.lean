module

public import OAI.NumberTheory.Langlands.LatticeModifications.Third.ChartChange
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Toll

/-!
# Chart changes for exchange and identification

`switch`: change order by a quake (exchanging separated tags),
paying the toll in comparison of depths.
`identify`: keep the chosen side (the unused side doesn't matter).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Third

open FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}

namespace ChartChange

/-- Change side of a quake (e.g. adjacent exchange). -/
def switch (l : S.Scope p) (a : S.QuakeShape) (s u : Bool) :
    ChartChange (l := l) ⟨a, s⟩ ⟨a, u⟩ where
  exit := id
  via t x y := ∃ f : (quake a t).Pair, x = f.string s ∧ y = f.string u

variable {base : TagList l}

/-- It suffices to hypothesize openness (ordinary pair or
adjacent exchange with distinct tag ideals) at the base. -/
theorem switch_law {a : S.QuakeShape} (h : (quake a base).Open) (s u : Bool) :
    (switch l a s u).Law base where
  shift := by
    rintro t _ _ ⟨f, rfl, rfl⟩ j
    exact ⟨⟨fun i => (quake a t).shift j (f.string i), f.label, f.compat.shift j⟩, rfl, rfl⟩
  bound n := by
    use n
    rintro _ _ _ ⟨f, rfl, rfl⟩
    exact (pair_bound f u s).mp
  depth d hd := by
    obtain ⟨c, hc⟩ := h.toll
    refine ⟨d+c, add_pos_of_pos_of_nonneg hd hc.1, ?_⟩
    intro t ht
    refine ⟨ht.mono (le_add_of_nonneg_right hc.1), ?_, ?_⟩
    · have ht' : (quake a t).Toll c := hc.perturb rfl (lt_add_of_pos_left c hd) ht
      intro x
      obtain ⟨f, hf⟩ := (ht'.complete s).2 ⟨x, default⟩
      exact ⟨_, f, congrArg Scope.Quake.Site.string hf.symm, rfl⟩
    · rintro _ _ _ _ ⟨f, rfl, rfl⟩ ⟨g, rfl, rfl⟩
      exact hc.synch ht f g s u

/-- Regard the same order in a possibly different two-order shape. -/
def identify (a b : Chart l) : ChartChange a b where
  exit := id
  via _ := Scope.Quake.Ident

open Scope.Quake

theorem identify_law {a b : Chart l} (ho : a.shape.order a.side = b.shape.order b.side)
    (hs : a.shape.step = b.shape.step) : (identify a b).Law base where
  shift := by
    rintro _ _ _ ⟨hx, hy⟩ _
    exact ⟨fun i j e => congrArg _ (hx i j e), hy⟩
  bound n := by
    use n
    rintro _ _ _ ⟨hx, -⟩
    unfold Tags.String.Bounded
    rw [hx (Fin.last _) (Fin.last _) (word_length_eq ..)]
    exact id
  depth d hd := by
    refine ⟨d, hd, ?_⟩
    intro t ht
    have h : Scope.Quake.Same (quake a.shape t) a.side (quake b.shape t) b.side := ⟨ho, hs, rfl⟩
    refine ⟨ht, h.exists_ident, ?_⟩
    rintro x₀ y₀ x y ⟨l₀, f₀⟩ ⟨ll, f⟩ hh
    constructor
    · intro j
      have e := word_length_eq (quake b.shape t) (quake a.shape t) b.side a.side
      let i := Fin.cast (congrArg (· + 1) e) j
      rw [← l₀ i j rfl, ← ll i j rfl]
      exact hh.lat i
    · intro j
      rw [← f₀ j, ← f j]
      exact hh.aux j

end ChartChange

end OAI.NumberTheory.Langlands.LatticeModifications.Third
