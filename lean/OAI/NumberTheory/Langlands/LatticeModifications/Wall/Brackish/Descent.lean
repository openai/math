module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brackish.HingeTransfer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading.WeightAtlas.WheelCap
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Gutter
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Transport of cycles
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brackish

open Langlands

open Langlands.AG Space _root_.CategoryTheory

/-!
## Existence of transfers in low dimension

As `OAI.NumberTheory.Langlands.Glue`. Now working with cycles pushed from our specified
support, overlap compatibility will need the weight formula only
there. Importantly, the formula is only for badges; a badge is available
by low dimension (through_plus), for the stages used for mass and pencils.
-/

section

variable {R : Roster} {S : Shape R} {Y : Space R.k}

private lemma badge [ChartDimAPI R.k] [Gutters R] [S.OrbitLaw] [S.BedAPI]
    {l : ℕ} [NeZero l] (hy : Charted Y) (hd : DimLE Y (S.overhead l + 1))
    {g : Y ⟶ S.atlas l} (hs : (S.gd l).Stable (Set.range (ptMap g)))
    (y : Y R.home) :
    ∃ b : Badge S R.home, g.app y = b.low l := by
  have ha := (S.bed l).charted
  have hc : IsClosed (closure (Set.range (ptMap g))) := isClosed_closure
  obtain ⟨i, hi⟩ := Gutters.rise (g.app y)
  change (S.forget le_top).app i = g.app y at hi
  obtain ⟨b, hb⟩ := Shape.OrbitLaw.through_plus
    (ha.red hc.isLocallyClosed)
    ((Cup.Slim.closure_range_image hy ha g hd).dim_red ha hc)
    (ha.red_closed hc)
    (by rw [range_red]; exact hs.close ha (S.bed l).fresh.toAiry)
    (A := R.home) (VClosed.field R.k)
    i (fun p => by rw [hi, range_red]; exact subset_closure ⟨point y p, rfl⟩)
  rw [← hb] at hi
  exact ⟨b, hi.symm⟩

variable {O : Layer S} {P : O.spAct.gd.Pixel} {X T : Space R.k}
  {t : T ⟶ O.sp} {g : Y ⟶ S.atlas O.level} {a : T ⟶ Y}
  {f : X ⟶ P.space} {u : X ⟶ T} {n : ℤ}
  [ChowBM R.k] [Biv (Space R.k)] [ChartChow R.k]
  [ChartDimAPI R.k] [ECyAPI R.k]

-- Test a top coefficient on an overlap B, for various étale maps to T,
-- via a single function of the section value on O.
private lemma overlap_test
    (s : IsPullback t a O.spBase g) (echo : Reading.WeightAtlas.Echo a)
    (ht : Charted T) (dt : DimLE T n)
    (hx : Charted X) (hu : ClosedImm u) (e : u ≫ t = f ≫ P.inc) (z : ECy X n)
    {B : Space R.k} (hB : Charted B) (dB : DimLE B n)
    {p : B.Pt} (hp : HasDim p n) {x} (h : p ⤳ ratPt x) (c : B ⟶ Y) :
    ∃ v : O.sp R.home → ℚ, (∀ y, ratPt y ∉ P.set → v y = 0) ∧
      ∀ b : B ⟶ T, Etale b → b ≫ a = c →
        ECy.coeff p (ECy.pull b (ECy.push u z)) = v ((b ≫ t).app x) := by
  let ι := {b : B ⟶ T // Etale b ∧ b ≫ a = c}
  let ev (b : ι) := (b.val ≫ t).app x
  let coeff (b : ι) := ECy.coeff p (ECy.pull b.val (ECy.push u z))
  have fac : Function.FactorsThrough coeff ev := by
    rintro ⟨b, hb, eb⟩ ⟨b', hb', eb'⟩ he
    change ECy.coeff p (ECy.pull b _) = ECy.coeff p (ECy.pull b' _)
    -- If maps agree at x, they agree near x, hence near p.
    have same : b.app x = b'.app x :=
      s.app_ext he (by rw [← comp_app, ← comp_app, eb, eb'])
    obtain ⟨_, j, hj, hjx, eq⟩ := echo (eb.trans eb'.symm) same
    obtain ⟨q, rfl⟩ := h.mem_open hj.isOpen hjx
    have hq := hB.openImm hj
    obtain ⟨_, hr, er⟩ := ECy.coeff_pull hB hq hj.etale dB q
      ((hq.hasDim_etale hB hj.etale q).mp hp)
    apply mul_left_cancel₀ hr.ne'
    rw [← er, ← er, ← ECy.pull_comp hj.etale hb, ← ECy.pull_comp hj.etale hb', eq]

  refine ⟨Function.extend ev coeff 0, ?_, fun b hb eb => (fac.extend_apply 0 ⟨b, hb, eb⟩).symm⟩
  -- Support: zero wherever the section value at x misses P.
  intro y hy
  by_cases hy' : ∃ b, ev b = y
  · obtain ⟨⟨b, hb, eb⟩, rfl⟩ := hy'
    rw [fac.extend_apply]
    have miss : ptMap b p ∉ Set.range (ptMap u) := by
      rintro ⟨q, eq⟩
      apply hy
      exact (h.map (continuous_ptMap (b ≫ t))).mem_closed P.closed (by
        rw [ptMap_comp, ← eq, ← ptMap_comp, e, ptMap_comp]
        exact P.mem _)
    obtain ⟨_, -, ep⟩ := ECy.coeff_pull ht hB hb dt p hp
    change ECy.coeff p (ECy.pull b _) = 0
    rw [ep, ECy.coeff_push_of_notMem ht hx (.of_closedImm hx ht hu) dt
      (hx.dimLE_immersion ht (ChartDimAPI.closed_immersion hu) dt)
      ((hB.hasDim_etale ht hb p).mpr hp) miss, mul_zero]
  · exact Function.extend_apply' _ _ _ hy'

variable {D : Setting R} {r : Reading D O} {ν : D.Trace}

private lemma descent {M : Weights r P ν}
    (s : IsPullback t a O.spBase g) (echo : Reading.WeightAtlas.Echo a)
    (ht : Charted T) (dt : DimLE T n)
    (hx : Charted X) (hu : ClosedImm u) (e : u ≫ t = f ≫ P.inc) (z : ECy X n)
    (hy : Charted Y) (dy : DimLE Y n)
    (badge : ∀ y : Y R.home, ∃ b : Badge S R.home, g.app y = b.low O.level)
    (h : M.Wheel t g a) (hv : PQPChart h.v) (j : M.ch.J) :
    ∃ w, ECy.pull h.v w =
      ∑ i, M.ch.L j (M.w i) • ECy.pull (h.s i) (ECy.push u z) := by
  refine ECy.descend_single hy dy hv _ ?_
  let c := pb.fst h.v h.v ≫ h.v
  have square := pb.isPullback h.v h.v
  have hv' := hv.domain.rep hy h.v
  have h₁ := hv.base hv' square
  have h₂ := hv.base hv' square.flip
  have dB := h₁.dimLE hv.charted (hv.dimLE hy dy)
  refine ECy.ext_coeff h₁.charted dB fun p hp => ?_
  obtain ⟨x, sp⟩ := h₁.charted.exists_ratPt
    (isClosed_closure.isLocallyClosed (s := closure {p}))
    ⟨p, subset_closure rfl⟩
  obtain ⟨v, supp, ev⟩ := overlap_test s echo ht dt hx hu e z
    h₁.charted dB hp (specializes_iff_mem_closure.mpr sp) c
  obtain ⟨b, eb⟩ := badge (c.app x)
  -- Both overlap coefficients are the weighted sum against v in channel j.
  have side {k : pb h.v h.v ⟶ h.V} (hk : Etale k) (ek : k ≫ h.v = c) :
      ECy.coeff p (ECy.pull k (∑ i, M.ch.L j (M.w i) • ECy.pull (h.s i) (ECy.push u z))) =
        M.ch.L j (ν (r.table b.inspector fun y => v y)) := by
    have lift : M.q.app ((k ≫ h.l).app x) = b.low O.level := by
      rw [← comp_app, Category.assoc, h.sq.w, ← Category.assoc, ek]
      exact eb
    rw [map_sum, map_sum, M.component j b _ lift v supp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, ← ECy.pull_comp hk (h.etale i),
      ev _ (ChartedAPI.etale_comp hk (h.etale i)) (by rw [Category.assoc, h.over, ek]),
      Category.assoc, ← (h.lifted i).w, ← Category.assoc, comp_app (k ≫ h.l)]
  rw [side h₁.etale rfl, side h₂.etale square.w.symm]

variable [S.OrbitLaw] [Gutters R] [Reading.WeightAtlas.Sheer R.k]
  [S.BedAPI] [NeZero O.level] [Reading.Steam R.k] [RiseAPI R]

lemma Weights.transfers (M : Weights r P ν) (ho : O.Valid)
    (s : IsPullback t a O.spBase g)
    (hy : PerfectQP Y) (dy : DimLE Y n) (low : n ≤ S.overhead O.level + 1)
    (stable : (S.gd O.level).Stable (Set.range (ptMap g)))
    (hx : Charted X) (hu : ClosedImm u) (e : u ≫ t = f ≫ P.inc) (z : ECy X n) :
    ∃ w, M.Transfers f g (u ≫ a) z w := by
  have hc := (S.bed O.level).charted
  have ht := ho.bed.charted.pullback hy.charted hc s
  have ma := Reading.Steam.base hc ho.bed.charted ho.stem hy.charted s
  -- Form the wheel by base change.
  let l := pb.fst M.q g
  let v := pb.snd M.q g
  have sq := pb.isPullback M.q g
  have hv : PQPChart v := M.chart.base (hy.rep hc _) sq.flip
  have lifted (i) : ∃ b, IsPullback l b (M.σ i) t ∧ b ≫ a = v ∧ Etale b := by
    have w : (l ≫ M.σ i) ≫ O.spBase = v ≫ g := by
      rw [Category.assoc, M.over]; exact sq.w
    let b := s.lift _ _ w
    have over : b ≫ a = v := s.lift_snd ..
    refine ⟨b, IsPullback.of_bot ?_ (s.lift_fst _ _ w).symm s, over, ?_⟩
    · rw [M.over, over]; exact sq
    · exact (Reading.WeightAtlas.Sheer.cancel hv.charted ht hy.charted ma
        (by rw [over]; exact .of_etale hv.etale)).etale hv.domain
  choose b lifted over etale using lifted
  let h : M.Wheel t g a := ⟨_, l, v, sq, b, lifted, over, etale⟩
  choose w hw using descent s (Reading.WeightAtlas.Sheer.echo ht hy.charted ma)
    ht (Reading.Steam.dim hy.charted ht ma dy) hx hu e z hy.charted dy
    (badge hy.charted (dy.mono low) stable) h hv
  exact ⟨w, T, t, a, u, s, hu, e, rfl, h, hw⟩

end

/-!
## Transfer along a cut

The record transports to a new one on capping by an operation over Y.
Adapts `Reading.WeightAtlas.WheelCap` and `Edge`.
-/

section

-- Middle map in a base change of a composite.
private lemma middle {C : Type*} [Category* C] {X T Y X' T' Y' : C}
    {u : X ⟶ T} {a : T ⟶ Y} {b : X' ⟶ Y'} {a' : T' ⟶ Y'}
    {ix : X' ⟶ X} {it : T' ⟶ T} {iy : Y' ⟶ Y}
    (s : IsPullback b ix iy (u ≫ a)) (t : IsPullback a' it iy a) :
    ∃ u', IsPullback u' ix it u ∧ u' ≫ a' = b := by
  have e : b ≫ iy = (ix ≫ u) ≫ a := by rw [s.w, Category.assoc]
  refine ⟨_, IsPullback.of_right ?_ (t.lift_snd _ _ e) t, t.lift_fst ..⟩
  rwa [t.lift_fst]

variable {R : Roster} {S : Shape R} {O : Layer S} {D : Setting R}
  {r : Reading D O} {P : O.spAct.gd.Pixel} {ν : D.Trace}
  [ChowBM R.k] [Biv (Space R.k)] [ChartChow R.k]
  [ChartDimAPI R.k] [ECyAPI R.k]
  {Y Y' : Space R.k} {g : Y ⟶ S.atlas O.level} {iy : Y' ⟶ Y}
  {n m : ℤ} {α : Op iy} {M : Weights r P ν}

private lemma gauge_cut {T T' : Space R.k} {t : T ⟶ O.sp} {it : T' ⟶ T}
    {a : T ⟶ Y} {a' : T' ⟶ Y'} {z : ECy T n} {w}
    (h : M.Gauges t g a z w) (sa : IsPullback a' it iy a)
    (hy : Charted Y) (hy' : Charted Y') (dy' : DimLE Y' m)
    (ht : Charted T) (ht' : Charted T') (dt' : DimLE T' m)
    (hc : Charted (S.atlas O.level))
    (hi : PQPRep iy) (ha : α.HasDegree (n - m)) :
    M.Gauges (it ≫ t) (iy ≫ g) a' (ECy.cap (α.base sa) m z)
      (fun j => ECy.cap α m (w j)) := by
  obtain ⟨h, e⟩ := h
  have sv := pb.isPullback iy h.v
  let v' := pb.fst iy h.v
  let iv := pb.snd iy h.v
  choose b sb eb using fun i => middle (u := h.s i) (b := v') (ix := iv)
    (by rw [h.over]; exact sv) sa
  refine ⟨⟨_, _, v', sv.flip.paste_horiz h.sq, b,
    fun i => (sb i).flip.paste_horiz (h.lifted i), eb,
    fun i => ChartedAPI.etale_base (h.etale i) (sb i).flip⟩, fun j => ?_⟩

  -- Applying the cut to the equation now gives the new equation.
  have hv := M.chart.charted.pullback hy hc h.sq
  have hv' := hy'.pullback hv hy sv
  have et := ChartedAPI.etale_base M.chart.etale h.sq
  change ECy.pull (pb.fst _ _) _ = ∑ i, _ • ECy.pull (b i) _
  rw [ECy.pull_cap hy hy' hv hv' hi dy' ha et sv, e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : α.base ((sb i).paste_horiz sa) = α.base sv :=
    Op.base_congr _ (eb i) (h.over i)
  rw [map_smul, ECy.pull_cap ht ht' hv hv' (hi.base sa) dt' (ha.base sa)
    (h.etale i) (sb i), Op.base_base, eq]

variable [S.BedAPI] [NeZero O.level] [Reading.Steam R.k] [RiseAPI R]

lemma Weights.Transfers.cut {X X' : Space R.k} {f : X ⟶ P.space} {ix : X' ⟶ X}
    {p : X ⟶ Y} {p' : X' ⟶ Y'} {z : ECy X n} {w}
    (h : M.Transfers f g p z w) (ho : O.Valid) (sq : IsPullback p' ix iy p)
    (hx : Charted X) (hx' : Charted X') (dx' : DimLE X' m)
    (hy : Charted Y) (hy' : Charted Y') (dy' : DimLE Y' m)
    (hi : PQPRep iy) (ha : α.HasDegree (n - m)) :
    M.Transfers (ix ≫ f) (iy ≫ g) p' (ECy.cap (α.base sq) m z)
      (fun j => ECy.cap α m (w j)) := by
  obtain ⟨T, t, a, u, s, hu, e, rfl, gau⟩ := h
  have sa := pb.isPullback iy a
  have s' := sa.flip.paste_horiz s
  obtain ⟨u', su, rfl⟩ := middle sq sa
  refine ⟨_, _, _, _, s', ChartedAPI.closed_base hu su.flip,
    by rw [← Category.assoc, su.w, Category.assoc, e, Category.assoc], rfl, ?_⟩
  have hc := (S.bed O.level).charted
  have ht := ho.bed.charted.pullback hy hc s
  have ht' := ho.bed.charted.pullback hy' hc s'
  have dt' := Reading.Steam.dim hy' ht'
    (Reading.Steam.base hc ho.bed.charted ho.stem hy' s') dy'
  have cut := gauge_cut gau sa hy hy' dy' ht ht' dt' hc hi ha
  rw [ECy.cap_push ht ht' hx hx' (hi.base sa) dt' dx' (ha.base sa)
    (.of_closedImm hx ht hu) su, Op.base_base] at cut
  exact cut

end

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brackish
