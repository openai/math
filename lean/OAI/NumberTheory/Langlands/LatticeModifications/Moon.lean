module

public import OAI.NumberTheory.Langlands.LatticeModifications.Census
public import OAI.NumberTheory.Langlands.LatticeModifications.Sunset

/-! A common floor requirement above thresholds of all (unary) shapes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

variable {l : S.Scope p} {I : Type}

theorem Rise.finite_shapes (S : FieldSetup F) : Finite S.QuakeShape := by
  have : Finite (Step S.n S.Emb) := by
    refine Finite.of_injective (fun x => (x.factor, x.down,
      (⟨x.rank, Nat.lt_succ_of_le x.rank_le⟩ : Fin (S.n+1)))) ?_
    rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩
    simp
  refine Finite.of_injective
    (fun x => ((fun d => (⟨x.order d, x.nodup d⟩ : {l // List.Nodup l})), x.step)) ?_
  intro x y h
  have ho : x.order = y.order :=
    funext fun d => congrArg (fun z => (z.1 d).val) h
  have hs : x.step = y.step := congrArg Prod.snd h
  cases x; cases y; cases ho; cases hs; rfl

instance Rise.instFinite [Finite I] : Finite (Rise l I) := by
  have := Rise.finite_shapes S
  exact Finite.of_injective Rise.y (fun _ _ e => Rise.ext e)

namespace FieldSetup.Scope

/-- A single altitude that suffices in every angle of every unary quake. -/
def moon (l : S.Scope p) (μ : Threshold) : ℕ :=
  max 1 (⨆ g : Rise l Unit, ⨆ s, μ (g.shape s))

theorem one_le_moon (l : S.Scope p) (μ : Threshold) : 1 ≤ l.moon μ :=
  le_max_left ..

theorem le_moon (l : S.Scope p) (μ : Threshold) (g : Rise l Unit) (s) :
    μ (g.shape s) ≤ l.moon μ := by
  apply le_max_of_le_right
  refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) g)
  exact le_ciSup (Finite.bddAbove_range (fun x => μ (g.shape x))) s

theorem form_le_moon (l : S.Scope p) (μ : Threshold) (q : l.Quake) (h) :
    μ (q.form h) ≤ l.moon μ := l.le_moon μ (q.rise h) _

end FieldSetup.Scope

theorem Diadem.high {g : Rise l Unit} {D : Diadem g} {μ : Threshold}
    (h : l.moon μ ≤ D.floor) : D.High μ :=
  fun _ => (l.le_moon μ _ _).trans h

theorem Sunset.high {s : Sunset l} {μ : Threshold}
    (hm : l.moon μ ≤ s.floor) (q : l.Quake) (h) : (s.diadem q h).High μ :=
  Diadem.high hm

end OAI.NumberTheory.Langlands.LatticeModifications
