module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Stable.Invariance
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Canvas
public import OAI.NumberTheory.Langlands.Steam
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LensDimAPI.LensDim
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WeightAtlas
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LensCone
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LensReload
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Cross
import OAI.NumberTheory.Langlands.AG.Spread
import OAI.NumberTheory.Langlands.AG.Cup.Use
import OAI.NumberTheory.Langlands.AG.Cup.Factor
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.Grove

/-!
# Frame invariance of calibrated multiplicity

Expands the methods of LensSame & Grove from a single raw fiber to the entire effective point.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

lemma stab_le (b : Badge S (baseAlg R.k)) (a h) :
    b.stabilizer ≤ (b.act a h).stabilizer := by
  rintro j ⟨c, hc, e⟩
  exact ⟨a*c*a⁻¹, (h.mul hc).mul h.inv, by
    rw [Badge.act_mul _ _ _ (h.mul hc) h.inv, Badge.act_inv,
      Badge.act_mul _ _ _ h hc, ← e, Badge.act_smul]⟩

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  {l : ℕ} [NeZero l] {X Y : Space R.k}

def Same (r : Y ⟶ S.atlas l) : Prop :=
  ∀ c y y', S.wingNumber r c y = S.wingNumber r c y'

variable [ChartDimAPI R.k] [S.Canvas] [S.CrossingLaw] [WeightAtlasAPI R]

section
variable [ECyAPI R.k] [LensDimAPI R.k]

/-- Adapted from LensSame: over a thin piece, lens counting reduces to a
single wing number on that piece. -/
lemma over {G : GD Y} {r : Y ⟶ S.atlas l} {M : G.Map (S.gd l) r}
    (hm : Cup.Cart M) (bed : G.Bed (S.overhead l))
    (hyd : DimLE Y (S.overhead l)) (same : Same r)
    {H : GD X} {f : X ⟶ Y} (hx : Cup.Stage G H f)
    (hd : DimLE X (S.overhead l)) (hi : IrreducibleSpace X.Pt) :
    Same (f ≫ r) := by
  intro c x x'
  obtain ⟨F, hF⟩ := hx.cart
  have w := (S.whirLaw l).cart bed.charted hyd hm
  have wf := (S.whirLaw l).cart hx.charted hd (hF.trans hm)
  have hn := RatFin.of_comp wf.fin
  obtain ⟨A⟩ := actionable hF
  have ne : Nonempty (Rf f (f.app x)) := ⟨x, rfl⟩
  obtain ⟨Z, I, g, P, z, hP, hz, hg, hzd, hzi, ez, lens⟩ :=
    lensCone hx.charted bed.charted hx.proper hd hn A bed.fresh _ ne
  choose p hl he using lens
  have st : Cup.Stage G I g := ⟨hz, hg, _, hP⟩
  obtain ⟨u, hu⟩ := lensReload bed hx hd hi st hzd hzi
    ⟨_, ⟨ratPt z, rfl⟩, ratPt x, by rw [ptMap_ratPt, ptMap_ratPt, ez]⟩ c
  have wg := (S.whirLaw l).cart hz hzd (hP.trans hm)
  have := hn (f.app x)
  have eq (v) :
      Nat.card (Rf f (f.app x)) * S.wingNumber (f ≫ r) c v =
        S.wingNumber r (ECy.push g u) (f.app v) := by
    rw [(S.whirLaw l).push w hg wg]
    apply lensSum ez hl he (RatFin.of_comp wg.fin)
    · intro t _
      obtain ⟨_, e⟩ := WeightAtlasAPI.inspect ((g ≫ r).app z)
      obtain ⟨_, e'⟩ := WeightAtlasAPI.inspect ((g ≫ r).app t)
      obtain ⟨_, _, _, h₁, h₂, _⟩ := S.crossing_cart (hP.trans hm) hz hzd hzi z t _ _ e e'
      exact ⟨_, h₁, h₂⟩
    · intro i
      have eq : p i ≫ f ≫ r = g ≫ r := by rw [← Category.assoc, (hl i).over]
      rw [← hu _ (hl i).proper (hl i).over,
        (S.whirLaw _).push wf (hl i).proper (eq.symm ▸ wg), eq]
  have pos : 0 < Nat.card (Rf f (f.app x)) := Nat.card_pos
  apply mul_left_cancel₀ (show (Nat.card (Rf f (f.app x)) : ℚ) ≠ 0 from by positivity)
  rw [eq, eq]
  exact same ..

lemma reduce {G : GD Y} {r : Y ⟶ S.atlas l} {M : G.Map (S.gd l) r}
    (hm : Cup.Cart M) (bed : G.Bed (S.overhead l))
    (same : ∀ {T : Space R.k} {i : T ⟶ Y}, Cup.Thin G (S.overhead l) i →
      IrreducibleSpace T.Pt → Same (i ≫ r))
    {H : GD X} {f : X ⟶ Y} (hx : Cup.Stage G H f)
    (hd : DimLE X (S.overhead l)) (hi : IrreducibleSpace X.Pt) :
    Same (f ≫ r) := by
  obtain ⟨T, i, t, e, p, h⟩ := Cup.Stage.thin_image bed.charted hx hd
  have it := spread_irred t.closed.pt.isEmbedding.isInducing (by
    rw [e, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (continuous_ptMap _).continuousOn)
  have st := Cup.stage_restrict t.charted bed.charted bed.fresh.toAiry t.closed t.stable
  obtain ⟨_, hc⟩ := st.cart
  rw [← h, Category.assoc]
  exact over (hc.trans hm) (bed.lift t.charted hc) t.dim (same t it)
    (hx.of_factor st t.closed.mono h) hd hi

end

variable [S.BedAPI] [S.OrbitLaw] [R.Valid]

lemma thin {f : X ⟶ S.atlas l} (t : Cup.Thin (S.gd l) (S.overhead l) f)
    (hi : IrreducibleSpace X.Pt) : Same f := by
  intro c x x'
  obtain ⟨_, e⟩ := WeightAtlasAPI.inspect (f.app x)
  obtain ⟨_, e'⟩ := WeightAtlasAPI.inspect (f.app x')
  obtain ⟨b, hb⟩ := Shape.OrbitLaw.through t.charted t.dim t.closed t.stable x _ e
  have st := Shape.Stand.raw t
  obtain ⟨_, _, hc⟩ := st.cart
  obtain ⟨a, h, _, _, _, _, ha⟩ := S.crossing_cart hc t.charted t.dim hi x x' _ _ e e'
  have v := Shape.OrbitLaw.stabilizer b
  have hv : 0 < R.Haar.real b.stabilizer :=
    ENNReal.toReal_pos (v.2.measure_pos _ ⟨_, b.stabilizer.one_mem⟩).ne'
      v.1.measure_lt_top.ne
  have qp := (PQPProper.of_closedImm t.charted (S.bed _).charted t.closed).rep.domain
    (Shape.Canvas.pqp _)
  have moment (y) : S.wingNumber f c y = S.wingMoment f y c := by
    have k := (S.whirLaw _).chart st.whir qp.chart c y
    rw [Category.id_comp] at k
    exact k
  have es : b.stabilizer = (b.act a h).stabilizer :=
    (stab_le b a h).antisymm (by simpa only [Badge.act_inv] using stab_le (b.act a h) a⁻¹ h.inv)
  have hx := (S.weight l).formula t hi x b (by rw [Badge.low, hb, e]) c
  have hx' := (S.weight l).formula t hi x' (b.act a h) (by
    rw [Badge.low, Badge.act_data, hb, ha, e']) c
  rw [← es] at hx'
  rw [moment, moment]
  have := (div_left_inj' hv.ne').mp (hx.symm.trans hx')
  exact_mod_cast this

variable [ECyAPI R.k] [RiseAPI R] [Reading.Steam R.k]

-- As in Grove.
lemma twig {O : Layer S} [NeZero O.level] (ho : O.Valid)
    {f : X ⟶ O.sp} (hx : Cup.Thin O.spAct.gd (S.overhead O.level) f)
    (hi : IrreducibleSpace X.Pt) : Same (f ≫ O.spBase) := by
  have st := Shape.Stand.screen ho hx
  have t := st.closure_thin
  let j := ((S.atlas O.level).red (closure (Set.range (ptMap (f ≫ O.spBase))))).ι
  obtain ⟨a, e⟩ : ∃ a, a ≫ j = f ≫ O.spBase :=
    hx.charted.reduced.exists_red_lift _ subset_closure
  have ti := spread_irred t.closed.pt.isEmbedding.isInducing
    (by rw [range_red]; exact (st.eye hi).irred)
  have ma := Reading.twig ho hx t e
  obtain ⟨w, hw⟩ := ECyAPI.exists_profile t.charted t.dim (fun _ => 1)
  intro c x x'
  obtain ⟨r, rfl, _⟩ := ECy.positive_surj hx.charted hx.dim
    (ECy.pull_positive_steam t.charted hx.charted ma t.dim
      (z := w) (fun p hp => by rw [hw p hp]; norm_num)) hi c
  have pull := (S.whirLaw _).pull (Shape.Stand.raw t).whir hx.charted ma
  rw [e] at pull
  rw [← map_smul, pull, pull]
  exact thin t ti ..

public theorem stable [LensDimAPI R.k] : Stable S where
  raw {l} _ {_ _ f} hx hd hi := by
    have hz := reduce (Cup.Cart.refl _) (S.bed l)
      (fun t ti => by rw [Category.comp_id]; exact thin t ti) hx hd hi
    rw [Category.comp_id] at hz
    exact hz
  screen {O} _ ho {_ _ _} hx hd hi :=
    reduce O.equivariant_spBase.actor_cart ho.bed (fun t ti => twig ho t ti) hx hd hi

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
