module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hum
public import OAI.NumberTheory.Langlands.LatticeModifications.Clarity
public import OAI.NumberTheory.Langlands.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.Tariff

import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Veil
import OAI.NumberTheory.Langlands.LatticeModifications.Judges

/-!
# Pricing context
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Drum

open CategoryTheory.Langlands
open Filter FieldSetup Rates Pin

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type*}
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, SemTensor (C i)]
  [∀ i, LocalCore (C i)] [∀ i, TailTensor (C i)]
  {Z : Finset ℕ} {U : UFrame I} {f : Fleet R p}
  {D : ∀ i, Vox R p (C i)}
  {r : Station I l y} {A : Badges} {B : Stand r.v Z} {d : Drum S I} {β : I → ℝ}

/-- Setup used in pricing. -/
structure Chorus (U : UFrame I) (f : Fleet R p)
    (D : ∀ i, Vox R p (C i))
    (r : Station I l y) (A : Badges) (B : Stand r.v Z)
    (d : Drum S I) (β : I → ℝ) : Prop where
  clarity : f.Clarity l
  ahead : ∀ q : l.Quake, q.Ahead
  member : ∀ i, f.has (D i)
  good : B.Good U r.v0.tariff
  drum : d.Valid r U A
  mem : d.slot ∈ Z
  large : BigMicro U (d.micro r)
  toll : ∀ᶠ i in U.f, ((r.v i).quake d.slot).Toll (r.v0.quake d.slot).toll
  pos : ∀ i, 0 < β i

namespace Chorus

variable (h : Chorus U f D r A B d β)


abbrev k : Z := ⟨_, h.mem⟩
abbrev X := B.atSlot h.k
include h

lemma ordered (s : Bool) : Ordered p (y d.slot) s (d.color s) :=
  ⟨h.drum.strict s, h.drum.spread s⟩

lemma growing : Tendsto (d.micro r) U.f (comap Micro.M atTop) :=
  tendsto_comap_iff.mpr h.large

lemma clear (n : d.Note A) :
    ∀ᶠ i in U.f,
    ∀ z ∈ B.cone, ∀ P, ⟨i,P⟩ ∈ B.jobs r A β z →
    (D i).ClearSong (d.chip r) (d.note r i P n) := by
  obtain ⟨m, hm⟩ := (h.good h.k).tier h.ahead h.toll
  obtain ⟨m', hm'⟩ := h.drum.compact
  filter_upwards [hm, hm', h.growing.eventually (h.clarity (d.chip r)
    (max m m') ‖d.color n‖)] with i hi hl hc z hz P hp
  have ht := hi _ ((B.goodCone.smul_mem (h.pos i) hz) h.k) _ (hp.2 h.k n.2)
  exact hc (h.member i) (d.site r i _ _) ((ht.mono (le_max_left ..)).bound _)
    (S.levels.subset (le_max_right ..) hl)
    (subset_closure (h.ordered n)) le_rfl _

lemma hums_zero [∀ i, Subsingleton (Eval (C i))] (rk_ : ∀ i, (D i).RankLaw) (n : d.Note A) :
    d.Hums U r D A B h.k β n B.cone 0 := by
  refine ⟨fun _ => 1, fun _ => one_pos, ?_⟩
  intro L _ ε hε

  filter_upwards [h.clear n] with i hi
  intro ι _ x z hz hx
  simp only [Pi.zero_apply,mul_zero]
  have := h.pos i
  refine (Seed.pays_red _ ?_ _).mono (by positivity) le_rfl le_rfl le_rfl (by positivity)
  exact fun j => ((rk_ i).rk_leaf _ _ 0 (hi _ (hz j) _ (hx j).1).1).ge

end Chorus
end OAI.NumberTheory.Langlands.LatticeModifications.Drum
