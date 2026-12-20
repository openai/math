module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Fold
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Coarse

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

open Analytic Filter NumberField

/-- Fixed-width packets at sharp excess. -/
def Cut (P : Setup F S) (ι : K →+* F) (D : ℝ) :=
  ∀ t : Wing, t.Narrow →
    ∀ g : ℝ, 1 ≤ g → ∀ w : ℝ, 4 * HR.rad K / exp w ≤ exp (-g) →
    ∃ x : Batch P K, t.Fly ι w x ∧
      t.deficit w x ≤ 4 * exp (-g) ∧
      t.cost x ≤ t.p * (rdLog K / 2) + D * (t.p * log (3/t.p) + g^6 / t.L)

namespace Studio

variable [Spectrum.WAPI] [IsGalois ℚ K] [IsTotallyComplex K]
  [Laws P] [Harvest P] [Gaussian P] [Destruction P]
variable {ι : K →+* F} {C : ℝ} (s : Studio P ι C)

def stretch (C : ℝ) (c : 1 ≤ C) :=
  (LP.solution.sharp (10000*C) (by cash)).choose

def cutRate (C : ℝ) (c : 1 ≤ C) := stretch C c + 11

omit [Spectrum.WAPI] in
theorem cutRate_pos (C : ℝ) (c : 1 ≤ C) : 1 ≤ cutRate C c :=
  (LP.solution.sharp (10000*C) (by cash)).choose_spec.1.trans
    (le_add_of_nonneg_right (by norm_num))

include s

private theorem sharp (k : Kite) (g : ℝ) (h : 1 ≤ g) :
    LP.Reach (k.region P ι)
      (k.starting K + stretch C s.abs * (k.base.p * log (3/k.base.p) + g^6 / k.base.L))
      (exp (-g)) := by
  have c := s.abs
  have cal := s.calibrate.1
  obtain ⟨D,d,q⟩ := s.gates
  exact (LP.solution.sharp (10000*C) (by cash)).choose_spec.2 _ _
    (by lcash only) (by lcash only) k.price _ _ _ k.starting_nonneg (k.lag_pos d)
    (k.seed q.seed d)
    (k.hard q c d le_rfl _ (fun _ _ => .inl ⟨cal,rfl⟩)) (k.soft q c d le_rfl cal) g h

theorem cut : Cut P ι (cutRate C s.abs) := by
  intro t n g h w big
  have small : exp (-g) ≤ 1 := by lcash only [h]
  have wide : 4 * HR.rad K ≤ exp w := by lcash only [small,big]
  have pos : 0 < 8 * rdLog K + 16*(w+1) := by lcash only [wide]
  obtain ⟨r,p,lo,err,spread⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ t.p/10000 ∧
      4*r ≤ exp (-g) ∧ r * (8 * rdLog K + 16*(w+1)) ≤ t.p := by
    refine ⟨min (t.p/10000) (min (exp (-g)/4) (t.p / _)), ?_,min_le_left ..,?_,
      (le_div_iff₀ pos).mp (min_le_of_right_le (min_le_right ..))⟩
    · exact lt_min (by lcash only) (lt_min (by positivity) (div_pos (by lcash only) pos))
    · cash only
  let k : Kite := ⟨t,n.left,n.short,r,p,lo⟩
  obtain ⟨u,hu,x,f,c,e⟩ := Kite.sink (s.sharp k g h) big small
  obtain ⟨narrow,xval,d⟩ := k.fold hu f wide
  refine ⟨x,narrow,d.trans ?_,xval.trans ?_⟩
  · change _ + 4*r ≤ _
    cash only [e,err]
  · apply (add_le_add c le_rfl).trans
    have bound : k.base.p ≤ k.base.p * log (3/k.base.p) := by lcash only [k.price]
    have tail : 0 ≤ g^6 / k.base.L := by positivity
    unfold Kite.starting cutRate
    dsimp only [k] at bound tail ⊢
    cash only [spread,bound,tail]

end Studio
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
