module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match.Budget
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match.Win

/-!
# Overlap through a spectator grade
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {γ : ReturnGerm B.P} {C : B.R.N}
variable (p : Pair D γ) (s : Stage B D C)

variable [GermExactAPI]
variable (I : Set G) {E F : Set G}

theorem nested (he : MeasurableSet E) (hf : MeasurableSet F) (h : E ⊆ F) :
    R p s E ≤ R p s F := by
  rw [← inf_eq_left]
  unfold R
  rw [← p.r.inf _ (s.film_mem _ E) (s.film_mem _ F),
    ← s.film_inter _ he hf, inter_eq_left.mpr h]

theorem zone_mono (he : MeasurableSet E) (hf : MeasurableSet F) (h : E ⊆ F) (q) :
    zone p s q E ≤ zone p s q F :=
  (GermCylinderAPI.cyl_right ..).mono _ (nested p s he hf h)

variable (q : Probe B D)

theorem pot_mono (he : MeasurableSet E) (hf : MeasurableSet F) (h : E ⊆ F) :
    potential p s I q E ≤ potential p s I q F :=
  gap_mono_left (inf_le_inf_left _ (zone_mono p s he hf h q)) _

theorem zone_strip (F) :
    p.r.atWin p.b _ (s.strip 0 q.A q.Y F) = backdrop p s q ⊓ zone p s q F :=
  strip _ _ _ _ _

theorem decomp (he : MeasurableSet E) (hf : MeasurableSet F) (h : E ⊆ F) :
    backdrop p s q ⊓ zone p s q F =
      (backdrop p s q ⊓ zone p s q E) ⊔
        p.r.atWin p.b _ (s.strip 0 q.A q.Y (F \ E)) := by
  rw [← zone_strip, ← zone_strip, ← p.r.sup _ (strip_mem s q _) (strip_mem s q _),
    ← s.strip_union _ q.mem he (hf.diff he) (by grind),
    show E ∪ F \ E = F by grind]

theorem local_lower [SpCylAPI] (k : G) (r : R p s E ≤ R p s F) :
    cost p q k * (mass p s I F - mass p s I E) - p.d * (B.R.ofN q.A).rank ≤
      gap (spot p s I q ⊓ zone p s q F)
        (γ.left _ _ _ (p.r.atWin p.b _ (q.face k)) ⊔ zone p s q E) := by
  have dm : mass p s I F - mass p s I E =
      gap (L p s I ⊓ R p s F) (R p s E) := by
    rw [gap, inf_assoc, inf_eq_right.mpr r]
    rfl
  rw [dm, ← mul_one (p.d * _), ← s.unit, spot,
    p.l.rect _ q.mem (s.film_mem _ _), zone, inf_assoc,
    ← (GermCylinderAPI.cyl_right ..).inf]
  unfold cost Chart.atWin
  exact win _ _ _ _ p.l.good p.pos _ _ _

theorem grow [SpCylAPI] (he : MeasurableSet E) (hf : MeasurableSet F) (h : E ⊆ F)
    (k : G) {δ} (neu : Tight q (F \ E) k δ) :
    cost p q k * (mass p s I F - mass p s I E) ≤
      potential p s I q F - potential p s I q E +
        p.b * (vol (F \ E) * δ) + p.d * (B.R.ofN q.A).rank := by
  rw [← sub_le_iff_le_add]
  refine (local_lower p s I q k (nested p s he hf h)).trans ?_
  apply le_trans (bill _ _ _ _ _ _ (zone_mono p s he hf h q) (decomp p s q he hf h))
  unfold potential
  refine add_le_add le_rfl ((gap_anti_right (show margin s p.r p.b q (F \ E) k ≤ _
    from (p.r.rect _ (q.face_mem _) (s.film_mem _ _)).trans_le inf_le_left) _).trans
      ((gap_le_rdist ..).trans ?_))
  exact estimate s p.r p.wide q (hf.diff he) neu

theorem mass_all (hi : MeasurableSet I) : mass p s I univ = p.b * vol I := by
  rw [mass, R, s.film_all, p.r.top, inf_top_eq, L, p.l.rank _ (s.film_mem _ _),
    max_eq_left p.wide.le, s.film_size _ hi]

theorem mass_zero : mass p s I ∅ = 0 := by
  rw [mass, R, s.film_empty, p.r.bot, inf_bot_eq]
  exact (γ.depthValid _ _).rk_bot

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match
