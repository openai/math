module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dome.TradesFull.TradeFull
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Gale
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Spokes
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.License
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Booth.Delegates.Delegate

/-!
# Dome retail lemma
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

open Sampling Duo

variable {f : Fan S} {e : Season f F} {T : Trait S} {N : Precision S}

open AG Space

variable {D : Setting R} {P : Dome D f}


private lemma cap {waves G Φ δ d m v}
    (h : e.Active T N) (st : P.Stationary e) (rows : P.M.param.Rows)
    (k : P.Job waves e G Φ δ d m v) :
    ∃ l, ∀ x, v x ∈ Set.Icc l m := by
  obtain ⟨⟨w,j,b,p,u,-,-,wu,g⟩,g',-⟩ := k
  obtain ⟨c,hc⟩ := (Set.finite_range (fun i => rows.val i b)).bddAbove
  have eff : VDivR.Effective (c • VDivR.scalar _ - b) := by
    apply rows.effective
    intro i
    rw [map_sub,map_smul,smul_eq_mul,rows.val_scalar,mul_one]
    exact sub_nonneg.mpr (hc ⟨i,rfl⟩)
  let cost := c*e.L + |j| * e.radius
  obtain ⟨M,hM⟩ := wu.bound
  refine ⟨min m (M-cost), fun x => ?_⟩
  by_cases hx : x ∈ e.here
  · have upper := st.nonneg d x hx eff
    rw [map_sub,map_smul,st.scalar d x hx,smul_eq_mul] at upper
    obtain ⟨s,t⟩ := e.shortfall_bounds h.radius_pos.le hx
    have cheap : P.fare e d j b x ≤ cost := by
      unfold Dome.fare cost
      have := mul_le_mul (neg_le_abs j) t s (abs_nonneg _)
      linarith
    rw [g _ hx]
    have hv : (↑(min m (M-cost)) : EReal) ≤ u x - ↑(P.fare e d j b x) :=
      (EReal.coe_le_coe (min_le_right ..)).trans (by
        rw [EReal.coe_sub]
        exact EReal.sub_le_sub (hM _) (EReal.coe_le_coe cheap))
    have ne := ((EReal.bot_lt_coe _).trans_le hv).ne'
    exact ⟨(le_clip ne).mpr ⟨min_le_left ..,hv⟩,clip_le ne⟩
  · rw [g' _ hx]
    exact ⟨min_le_left ..,le_rfl⟩

private lemma raise {B : Booth D.plaques e.Pair} {wt n i j}
    (h : B.OpenForSale (VG F.K) wt n i) (le : i ≤ j) :
    B.OpenForSale (VG F.K) wt n j := by
  intro ξ hξ ε hε c₀
  obtain ⟨_,_,a,b,c,d,team,g⟩ := h ξ hξ ε hε c₀
  refine ⟨_,_,a,b,c,d,team,g.mono fun _ key => ?_⟩
  obtain ⟨_,f,p,s⟩ := key
  exact ⟨_,f,p.trans (mul_le_mul_of_nonneg_left le (by positivity)),s⟩

variable {O : Layer S} {Y : Deck O S.Rung}
  {r : Reading D O} {ct : Y.Activation r e.C}
  {cr : Y.Crest ct} {vert : Tariff Y D e.C}
  {j₀ : Layer.Map O P.O.toLayer}

variable [ReadingAPI] [MotionAPI] [TubeAPI] [HarborAPI]
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [ChartChow R.k] [NeZero O.level]

lemma retail
    (h : e.Active T N) (hc : BoxReady e.C)
    (button : ButtonAPI) (pair : ButtonPairAPI)
    (st : P.Stationary e) (rows : P.M.param.Rows)
    (lo : 1 ≤ (P.O.level : ℕ∞))
    (k : Special.Map j₀ Y.special P.M.special)
    (law : License R) [Licensed R law]
    {spar : Y.Spar}
    (cert : law.Certifies cr spar vert)
    (high : S.Altitude O.level)
    (valid : Y.Valid)
    (compatible : (stage e).Compatible ct spar)
    (win : Expected cr)
    (vertical : ∀ j b, ∃ V,
      vert (EPicR.pull k.gdMap (j • P.xi - P.M.cl b)) V ∧
      ∀ d (a : Cradle e), V d a.x a.vec = -P.fare e d j b a.site)
    {G Φ δ} {s : Y.special.gd.Pixel}
    (sel : Y.Selects s) (tile : s.gd.Tiled)
    (still : StillCenter s) (shelter : Sheltered ct s)
    {Z} (close : Y.Clings Z s)
    (zone : ∀ d (a : Cradle e), e.shortfall a.site ≤ 3 * e.radius / 4 →
      δ ≤ P.survey e d a.site Φ → ct.pt d a.x a.vec ∈ Z)
    (pos : EPicR.pull s.map (EPicR.pull k.gdMap G) ∈ s.gd.positive)
    {wt n i j} (hn : n = Nat.card S.Rung + Nat.card S.Rung)
    (tax : taxes Y r n s (EPicR.pull s.map (EPicR.pull k.gdMap G)) wt i)
    (le : i ≤ j) :
    (P.booth (fun w => P.M.special.hrz (-S.signed w)) e G Φ δ).OpenForSale
      (VG F.K) wt n j := by
  have market := Licensed.fair cr spar vert s Z _ cert high valid sel close still tile pos
    (stage e) (stage_valid h hc) compatible (stage_polars h hc button pair) n hn
  refine raise (Booth.Delegates.openForSale ?_ (market.openForSale tax)) le
  refine ⟨rfl,fun _ => trivial,?_⟩
  intro d m v job
  change P.Job _ _ _ _ _ _ _ _ at job
  obtain ⟨l,bound⟩ := cap h st rows job
  obtain ⟨⟨w,j,b,p,u,budget,hp,wave,g⟩,g',cheap⟩ := job
  obtain ⟨V,ok,fe⟩ := vertical j b
  refine ⟨⟨⟨l,by rintro _ ⟨x,rfl⟩; exact (bound x).1⟩,fun x => (bound x).2,?_,?_⟩,
    sumWave w,_,V,u,ok,stage_wind h hc win shelter hp wave,?_,?_⟩
  · intro x hv
    have hx : x ∈ e.here := by by_contra hh; exact hv.ne (g' x hh)
    obtain ⟨a,rfl⟩ := exists_cradle h hc hx
    exact ⟨_,_,a.has⟩
  · rintro _ _ _ ⟨a,rfl,rfl,rfl⟩ hv
    exact zone _ a (cheap _ hv).1 (cheap _ hv).2
  · rw [← k.pull_hrz lo,← map_add, ← map_sub,← map_sub]
    apply GD.weak_pull s.map
    apply GD.weak_pull k.gdMap
    rw [← add_sub_assoc]
    exact budget
  · rintro _ _ _ ⟨a,rfl,rfl,rfl⟩
    rw [g _ (a.here h),fe,EReal.coe_neg]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
