module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Calibration
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Base
import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Reserve

/-!
# Tariffs at arithmetic sites
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Mandate Clearance

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {D : Domain S.clock} {s : PriceSheet D} {t : TariffCard}
  {P : Site l y} {L : Layout P}


namespace Mandate

/-- Enough domain data to obtain `Clear` at an eligible site. -/
structure Site.Blue (P : Site l y) (D : Domain S.clock) : Prop where
  hub : P.hub ∈ D.K
  speed i : D.σ ≤ P.s.w i

/-- Full reference widths meet domain controls. Alignment is a separate condition. -/
structure Layout.Red (L : Layout P) (D : Domain S.clock) : Prop where
  speed i : D.σ ≤ P.s.w i
  colors : ∀ c ∈ P.F, P.t.colors c ∈ D.K
  left : Load S.clock D.σ (fun i => P.t.colors i.val) L.hx
  right : Load S.clock D.σ (fun i => P.t.colors i.val) L.hy

lemma Layout.Red.blue (h : L.Red D) : P.Blue D :=
  ⟨h.colors _ P.i'.property,h.speed⟩

lemma Layout.Red.full (h : L.Red D) (d : D.Good)
    (aligned : P.span P.X L.wx = P.span P.Y L.wy) : L.Full D.μ :=
  ⟨d.μ_pos, aligned, fun k => h.left.full d.pos k (h.speed k)⟩

/-- Re-use at another overhead. -/
lemma Layout.Red.resize (h : L.Red D) (C) : ({L with C} : Layout P).Red D :=
  ⟨h.speed,h.colors,h.left,h.right⟩

lemma Layout.Red.restrict (h : L.Red D) {K} (hK : ∀ c ∈ P.F, P.t.colors c ∈ K) :
    L.Red {D with K} :=
  ⟨h.speed,hK,h.left,h.right⟩

end Mandate

namespace Clearance.PriceSheet.Offers

variable (o : s.Offers t)
include o

lemma clear (b : s.Good) (hp : P.Good) (h : P.Blue D) : P.Clear t.g := by
  obtain ⟨δ,dp,hd,m,-⟩ := b.buffer
  refine Site.Clear.mono ⟨b.pos,b.fuel _ _ h.hub h.speed, fun k => ?_⟩ o.le
  have lb : δ ≤ P.gap (S.clock.len P.hub) k := by
    apply (Domain.Buffered.one (A := P.s.q.arr false)
      hd h.hub p.prop.pos (hp.strict P.i'.property false)
      (hp.spread P.i'.property)).gap dp.le p.prop.pos
  rw [mul_assoc]
  exact m.trans_le (mul_le_mul_of_nonneg_left
    (mul_le_mul (h.speed k) lb dp.le (b.domain.pos.trans_le (h.speed k)).le)
    b.pos.le)

lemma good (b : s.Good) (hp : P.Good) (h : L.Red D) (e : t.C = L.C) : L.Good := by
  have pos : L.Positive :=
    ⟨h.left.width_pos b.domain.pos, h.right.width_pos b.domain.pos, e ▸ o.C_pos⟩
  have lb : (t.g : ℝ) ≤ 2 * t.g :=
    le_mul_of_one_le_left (Rat.cast_nonneg.mpr o.g_pos.le) (by norm_num)
  apply Layout.cover hp (o.clear b hp h.blue) pos
  · rw [← e]; exact lb.trans (o.wide_at (h.left.base _)).le
  · rw [← e]; exact lb.trans (o.wide_at (h.right.base _)).le

end Clearance.PriceSheet.Offers

end OAI.NumberTheory.Langlands.LatticeModifications
