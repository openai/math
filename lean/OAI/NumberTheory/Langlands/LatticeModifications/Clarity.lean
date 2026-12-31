module

public import OAI.NumberTheory.Langlands.LatticeModifications.Feedback
public import OAI.NumberTheory.Langlands.LatticeModifications.SeedRadial
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Wool

import OAI.NumberTheory.Langlands.LatticeModifications.Micro.Giant
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-!
# Clarity of tiered songs

Uniform packaging for use in pricing, score translation, arch continuity,
and ordinary rank estimates.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open FieldSetup Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}

namespace Vox

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

def Clarity (D : Vox R p C) (l : S.Scope p) (x : Chip) (n : ℕ) (B : ℝ) (m : Micro) : Prop :=
  ∀ {q : l.Quake} {s : Bool} (y : q.Site s), y.string.Bounded n → y.label ∈ S.levels n →
  ∀ {t : S.clock.Color}, t ∈ closure {t | Ordered p q.shape s t} → ‖t‖ ≤ B →
  ∀ j, D.ClearSong x (y.songs t m j)

lemma Clarity.pair {D : Vox R p C} {l : S.Scope p} {x : Chip} {n : ℕ} {B : ℝ} {m : Micro}
    (h : D.Clarity l x n B m) {q : l.Quake} {y : q.Pair} (hy : y.Tier n)
    {s : Bool} {t : S.clock.Color} (ht : t ∈ closure {t | Ordered p q.shape s t}) (hb : ‖t‖ ≤ B)
    (j) :
    D.ClearSong x ((y.site s).songs t m j) :=
  h _ (hy.bound s) hy.label ht hb j

end Vox

namespace Fleet

open CategoryTheory.Langlands

def Clarity (f : Fleet R p) (l : S.Scope p) : Prop :=
  ∀ (x : Chip) (n : ℕ) (B : ℝ), ∀ᶠ m in comap Micro.M atTop,
    ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox R p C},
    f.has D → D.Clarity l x n B m

lemma Feedback.clarity {f : Fleet R p} (hf : f.Feedback)
    {l : S.Scope p} (hk : l.Kinematics) (hh : l.HeightLaws) :
    f.Clarity l := by
  intro x n B
  obtain ⟨C,hC,h⟩ := hh.site_bound B n (S.levels.isCompact n)
  filter_upwards [hf S.chassis x, Micro.giant, Micro.wrap hC] with m he hm hw
  intro _ _ _ _ _ _ _ _ D hd q s y hy hl t ht hb j
  have hclear : (y.songs t m j).Clear := fun r =>
    ⟨hk.song_sane y ht m j r, (h y hy hl hb _ _ _).mono (by
      growth unfold [Micro.coarse,Micro.bandwidth] [hm,hw])⟩
  exact ⟨(he hd).taut hclear,hclear⟩

end Fleet
end OAI.NumberTheory.Langlands.LatticeModifications
