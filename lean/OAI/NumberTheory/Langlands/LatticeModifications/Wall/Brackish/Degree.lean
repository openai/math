module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brackish.HingeTransfer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading.WeightAtlas.WheelCap
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Gutter
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Envelope
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brackish.Descent
import OAI.NumberTheory.Langlands.AG.Cup.Use
import OAI.NumberTheory.Langlands.AG.Cup.Factor
import OAI.NumberTheory.Langlands.AG.Space.External
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Scoped degree from scope weights
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brackish

open AG Space _root_.CategoryTheory

/-!
## Reading a price from a transfer

In low dimension, for any transfer one can reconstitute the price
from the transferred cycles on Y by using raw mass. As `Reading.WeightAtlas.Gauge`.
-/

section

variable {R : Roster} {S : Shape R} {O : Layer S} {D : Setting R}
  {X Y : Space R.k}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [NeZero O.level]

/-- Price expression, without yet knowing independence of orchard choice. -/
def price (r : Reading D O) (P : O.spAct.gd.Pixel) (ν : D.Trace)
    {ι : Type} [Fintype ι] (b : ι → Badge S R.home) (f : X ⟶ P.space)
    (z : ECy X (S.overhead O.level)) : ℝ :=
  ∑ i, ν (r.wingSample (b i) (f ≫ P.inc) z) / R.Haar.real (b i).stabilizer

variable
  {r : Reading D O} {P : O.spAct.gd.Pixel} {ν : D.Trace}
  {f : X ⟶ P.space}

lemma supported (z : ECy X (S.overhead O.level)) (y : O.sp R.home) (hy : ratPt y ∉ P.set) :
    S.gather ((f ≫ P.inc) ≫ O.spBase) (f ≫ P.inc) z y = 0 := by
  refine Shape.gather_miss ?_ z
  rintro ⟨x, rfl⟩
  exact hy (P.mem (ratPt (f.app x)))

variable [ChartDimAPI R.k] [S.BedAPI] [RiseAPI R]

section
omit [Orientation R.k] [Good (pt R.k)]

lemma pixel_stage (ho : O.Valid) (P : O.spAct.gd.Pixel) :
    Cup.Stage O.spAct.gd P.gd P.inc :=
  Cup.stage_red ho.bed.charted ho.bed.fresh.toAiry P.closed P.stable

lemma scope_thin (ho : O.Valid) (hx : Cup.Thin P.gd (S.overhead O.level) f) :
    Cup.Thin O.spAct.gd (S.overhead O.level) (f ≫ P.inc) := by
  have t := pixel_stage ho P
  obtain ⟨_, hc⟩ := t.cart
  have hc' := Cup.cart_restrict hx.charted (t.fresh ho.bed.fresh).toAiry hx.closed hx.stable
  exact ⟨hx.charted, hx.dim, hx.closed.comp (ho.bed.charted.red_closed P.closed),
    (hc'.trans hc).stable⟩

lemma scope_stand (ho : O.Valid) (hx : Cup.Thin P.gd (S.overhead O.level) f) :
    S.Stand ((f ≫ P.inc) ≫ O.spBase) :=
  Shape.Stand.screen ho (scope_thin ho hx)

omit [ChowBM R.k] [Biv (Space R.k)] [ChartChow R.k] [RiseAPI R] in
lemma Weights.lift (M : Weights r P ν) (b : Badge S R.home) :
    ∃ x, M.q.app x = b.low O.level :=
  M.chart.charted.exists_ratPt_lift (S.bed _).charted (M.surj (ratPt (b.low O.level)))

end

variable [S.Canvas] [Reading.Steam R.k]

lemma Weights.price_nonneg [ECyAPI R.k] (M : Weights r P ν) (ho : O.Valid)
    (hx : Cup.Thin P.gd (S.overhead O.level) f)
    {ι : Type} [Fintype ι] (b : ι → Badge S R.home)
    {z : ECy X (S.overhead O.level)} (hz : z.Effective) :
    0 ≤ price r P ν b f z := by
  refine Finset.sum_nonneg fun l _ => ?_
  obtain ⟨x, ex⟩ := M.lift (b l)
  let v (y) : ℝ := S.gather ((f ≫ P.inc) ≫ O.spBase) (f ≫ P.inc) z y
  change 0 ≤ ν (r.table (b l).inspector v) / _
  rw [M.formula (b l) x ex v (fun y h => by unfold v; rw [supported z y h, Rat.cast_zero]),
    div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [mul_assoc, ← div_eq_mul_inv]
  exact mul_nonneg (M.nonneg i)
    ((Reading.gather_grove ho (scope_thin ho hx) z _).2 _
      (by rw [← comp_app, M.over, ex]) hz)

variable {M : Weights r P ν} {g : Y ⟶ S.atlas O.level} {p : X ⟶ Y}
  {z : ECy X (S.overhead O.level)} {w : M.ch.J → ECy Y (S.overhead O.level)}

lemma Weights.Transfers.sample
    (h : M.Transfers f g p z w) (ho : O.Valid)
    (hx : Cup.Thin P.gd (S.overhead O.level) f)
    (hy : Cup.Thin (S.gd O.level) (S.overhead O.level) g)
    (b : Badge S R.home) :
    ν (r.wingSample b (f ≫ P.inc) z) =
      ∑ j, M.ch.c j * S.gather g g (w j) (b.low O.level) := by
  obtain ⟨x, ex⟩ := M.lift b
  refine M.reconstruct b x ex _ (supported (f := f) z)
    (fun j => S.gather g g (w j) (b.low O.level)) (fun j => ?_)
  -- Need gathered number on Y to be weighted sum gathered on X in channel j.
  obtain ⟨T, t, a, u, s, hu, e, rfl, wheel, gau⟩ := h
  have ht := Reading.lifted_thin ho s hy
  have wt := (Shape.Stand.screen ho ht).whir
  have push (y) :
      S.gather (t ≫ O.spBase) t (ECy.push u z) y =
        S.gather ((f ≫ P.inc) ≫ O.spBase) (f ≫ P.inc) z y := by
    rw [← e, Category.assoc]
    exact wt.gather_push (RatFin.of_comp wt.fin) (.of_closedImm hx.charted ht.charted hu)
      (by rw [← Category.assoc, e]; exact (scope_stand ho hx).whir) z y
  -- Read at the chosen chart point via the pullbacks appearing in gauge.
  have hv := M.chart.charted.pullback hy.charted (S.bed _).charted wheel.sq
  have me := MiniEtale.of_etale (ChartedAPI.etale_base M.chart.etale wheel.sq)
  have wy := (Shape.Stand.raw hy).whir
  have wv := wy.mini hv me
  have fin := wy.fin.base wheel.sq.flip
  rw [← ex, ← wy.gather_base wheel.sq.flip hv me, gau, ← wv.collected_apply fin, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, wv.collected_apply fin, ← push,
    ← wt.gather_base (wheel.lifted i).flip hv (.of_etale (wheel.etale i)),
    s.w, ← Category.assoc, wheel.over]

lemma Weights.Transfers.value
    (h : M.Transfers f g p z w) (ho : O.Valid)
    (hx : Cup.Thin P.gd (S.overhead O.level) f)
    (hy : Cup.Thin (S.gd O.level) (S.overhead O.level) g)
    {ι : Type} [Fintype ι] {b : ι → Badge S R.home} (c : Orchard.Cover b g) :
    price r P ν b f z =
      ∑ j, M.ch.c j * (S.rawDegree O.level).mass g (w j) := by
  simp only [price, h.sample ho hx hy, Shape.Canvas.mass hy c, div_eq_mul_inv,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

end

/-!
## A candidate mass assignment, given by the price

Adapts `Reading.Price`. Can now show independence of orchard choice:
transfer along the thin closure of the raw image; this gives a single
value good for any orchard covering, as each such also covers this closure.
-/

section

variable {R : Roster} {S : Shape R} {O : Layer S} {D : Setting R}
  {X Y : Space R.k}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [NeZero O.level]

def Pays (r : Reading D O) (P : O.spAct.gd.Pixel) (ν : D.Trace)
    (μ : Cup.Degree P.gd (S.overhead O.level)) : Prop :=
  ∀ {X : Space R.k} {f : X ⟶ P.space}, Cup.Thin P.gd (S.overhead O.level) f →
    ∀ {ι : Type} [Fintype ι] {b : ι → Badge S R.home},
      Orchard.Cover b ((f ≫ P.inc) ≫ O.spBase) → ∀ z,
      μ.mass f z = price r P ν b f z

variable
  {r : Reading D O} {P : O.spAct.gd.Pixel} {ν : D.Trace}
  {f : X ⟶ P.space} {μ : Cup.Degree P.gd (S.overhead O.level)}
  [ChartDimAPI R.k] [RiseAPI R] [S.BedAPI] [S.Canvas] [S.CanopyAPI]

section

variable [ECyAPI R.k] [Reading.Steam R.k]
  [S.OrbitLaw] [Gutters R] [Reading.WeightAtlas.Sheer R.k]

omit [S.CanopyAPI] in
lemma Weights.common_price (M : Weights r P ν) (ho : O.Valid)
    (hx : Cup.Thin P.gd (S.overhead O.level) f)
    (z : ECy X (S.overhead O.level)) :
    ∃ v, ∀ {ι : Type} [Fintype ι] {b : ι → Badge S R.home},
      Orchard.Cover b ((f ≫ P.inc) ≫ O.spBase) → price r P ν b f z = v := by
  let C := closure (Set.range (ptMap ((f ≫ P.inc) ≫ O.spBase)))
  let g := ((S.atlas O.level).red C).ι
  have hy := (scope_stand ho hx).closure_thin
  have qp := (Shape.Canvas.pqp (S := S) O.level).red
    (show IsClosed C from isClosed_closure).isLocallyClosed
  obtain ⟨p, ep⟩ : ∃ p, p ≫ g = (f ≫ P.inc) ≫ O.spBase :=
    hx.charted.reduced.exists_red_lift _ subset_closure
  have s := pb.isPullback O.spBase g
  let u := s.lift _ _ ep.symm
  have eu : u ≫ pb.fst O.spBase g = f ≫ P.inc := s.lift_fst ..
  have hu : ClosedImm u := by
    have : Mono (pb.fst O.spBase g) := (ChartedAPI.closed_base hy.closed s.flip).mono
    exact .of_comp (by rw [eu]; exact (scope_thin ho hx).closed)
      (.of_mono (pb.fst O.spBase g))
  obtain ⟨_, h⟩ := M.transfers ho s qp hy.dim (by omega) hy.stable hx.charted hu eu z
  exact ⟨_, fun {_} _ {_} c =>
    h.value ho hx hy ⟨c.toOrchard, by rw [range_red]; exact c.close⟩⟩

lemma Weights.pays (M : Weights r P ν) (ho : O.Valid) : ∃ μ, Pays r P ν μ := by
  have aux (X : Space R.k) (f : X ⟶ P.space) :
      ∃ m : ECy X (S.overhead O.level) →ₗ[ℚ] ℝ,
        Cup.Thin P.gd (S.overhead O.level) f →
        ∀ {ι : Type} [Fintype ι] {b : ι → Badge S R.home},
          Orchard.Cover b ((f ≫ P.inc) ≫ O.spBase) → ∀ z,
          m z = price r P ν b f z := by
    by_cases hx : Cup.Thin P.gd (S.overhead O.level) f
    · have stand := scope_stand ho hx
      obtain ⟨_, b, c⟩ := stand.cover
      refine ⟨∑ i, (R.Haar.real (b i).stabilizer)⁻¹ •
        (ν.restrictScalars ℚ).comp (r.sampleLin (b i) stand.whir), ?_⟩
      intro _ _ _ _ c' z
      obtain ⟨_, e⟩ := M.common_price ho hx z
      rw [e c', ← e c, price, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_eq_inv_mul]
      rfl
    · exact ⟨0, fun h => False.elim (hx h)⟩
  choose m hm using aux
  exact ⟨⟨fun f => m _ f⟩, fun {_ _} => hm _ _⟩

end

omit [S.CanopyAPI] in
lemma Pays.pushed_price (h : Pays r P ν μ) (ho : O.Valid)
    (hx : Cup.Thin P.gd (S.overhead O.level) f)
    {j : Y ⟶ X} (hj : PQPProper j)
    (hy : S.Stand (((j ≫ f) ≫ P.inc) ≫ O.spBase))
    {ι : Type} [Fintype ι] {b : ι → Badge S R.home}
    (c : Orchard.Cover b ((f ≫ P.inc) ≫ O.spBase)) (z) :
    μ.mass f (ECy.push j z) = price r P ν b (j ≫ f) z := by
  rw [h hx c, price, price, Category.assoc j f]
  rw [Category.assoc j f] at hy
  simp only [Reading.sample_push _ _ (scope_stand ho hx).whir hj hy.whir]

lemma Pays.push (h : Pays r P ν μ) (ho : O.Valid)
    (hx : Cup.Thin P.gd (S.overhead O.level) f)
    (j : Y ⟶ X) (hj : ClosedImm j)
    (hy : Cup.Thin P.gd (S.overhead O.level) (j ≫ f)) (z) :
    μ.mass f (ECy.push j z) = μ.mass (j ≫ f) z := by
  obtain ⟨_, _, c⟩ := (scope_stand ho hx).cover
  rw [h.pushed_price ho hx (.of_closedImm hy.charted hx.charted hj)
    (scope_stand ho hy) c]
  exact (h hy (by rw [Category.assoc j f, Category.assoc]; exact c.pre j) z).symm

lemma Weights.Transfers.mass [Reading.Steam R.k]
    {M : Weights r P ν} {g : Y ⟶ S.atlas O.level} {p : X ⟶ Y}
    {z : ECy X (S.overhead O.level)} {w}
    (h : M.Transfers f g p z w) (ho : O.Valid)
    (pay : Pays r P ν μ)
    (hx : Cup.Thin P.gd (S.overhead O.level) f)
    (hy : Cup.Thin (S.gd O.level) (S.overhead O.level) g) :
    μ.mass f z = ∑ j, M.ch.c j * (S.rawDegree O.level).mass g (w j) := by
  obtain ⟨_, _, c⟩ := (Shape.Stand.raw hy).cover
  refine Eq.trans (pay hx ?_ z) (h.value ho hx hy c)
  obtain ⟨_, _, _, _, s, -, e, rfl, -⟩ := h
  rw [← e, Category.assoc, s.w, ← Category.assoc]
  exact c.pre _

end

/-!
## Finishing the scoped degree

As `Reading.Rated`: use the raw envelope of a pencil, transfer to it;
then compare the two fibers using transfers after cutting. And as
`StageBill`, general stage formula follows via thin image.
-/

section

open Cup.Degree

variable {R : Roster} {S : Shape R} {O : Layer S} {D : Setting R}
  {r : Reading D O} {P : O.spAct.gd.Pixel} {ν : D.Trace}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [NeZero O.level] [ChartDimAPI R.k] [RiseAPI R] [S.BedAPI]
  {μ : Cup.Degree P.gd (S.overhead O.level)}

omit [Orientation R.k] [Good (pt R.k)] in
lemma fiber_inc (ho : O.Valid)
    {X Y : Space R.k} {f : X ⟶ P.space} {L : QC X} {s : L.Sec} {j : Y ⟶ X}
    (h : Fiber P.gd (S.overhead O.level) f s j) :
    Fiber O.spAct.gd (S.overhead O.level) (f ≫ P.inc) s j :=
  ⟨h.closed, h.range, by rw [← Category.assoc]; exact scope_thin ho h.thin⟩

variable [S.Canvas]

lemma finish [Cup.API R.k] (ho : O.Valid)
    (pay : Pays r P ν μ) (d : μ.Valid) :
    Scoped r P ν μ := by
  refine ⟨d, ?_⟩
  intro X H f hx hd ι _ b hb hc z
  obtain ⟨Y, g, t, e, j, rfl⟩ := Cup.Stage.thin_image d.charted hx hd
  have hp := Cup.proper_of_factor hx.proper t.closed.mono
    (show j ≫ g = _ from rfl)
  rw [d.laws.nil d hx hd t j rfl]
  refine pay.pushed_price ho t hp
    (Shape.Stand.screen_stage (hx.comp (pixel_stage ho P)) hd) (b := b) ⟨hb, ?_⟩ z
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, eq⟩ := e.le (Set.mem_range_self y)
  exact hc ⟨x, by rw [ptMap_comp, eq, Category.assoc, ptMap_comp g]⟩

variable [Cup.API R.k] [ECyAPI R.k] [Reading.Steam R.k] [S.CanopyAPI] [S.EnvelopeAPI]
  [S.OrbitLaw] [Gutters R] [Reading.WeightAtlas.Sheer R.k]
  [CycleAPI R.k] [FlatAPI R.k] [TotalChowAPI R.k] [CarrierAPI R.k]

public theorem Weights.scoped_degree (M : Weights r P ν) (ho : O.Valid) :
    ∃ μ, Scoped r P ν μ := by
  obtain ⟨μ, pay⟩ := M.pays ho
  have stage := pixel_stage ho P
  refine ⟨μ, finish ho pay
    ⟨stage.charted, stage.fresh ho.bed.fresh, ?_, pay.push ho, ?_⟩⟩
  · intro X f hx z hz
    obtain ⟨_, _, c⟩ := (scope_stand ho hx).cover
    rw [pay hx c]
    exact M.price_nonneg ho hx _ hz

  -- Pencil relation.
  intro p _ _ _ X X₀ X₁ f H hx hd hi q he hc k₀ k₁ ck₀ ck₁ z

  -- Put this pencil (inside P) in an envelope, just as for a pencil in O.
  have closed : ClosedImm (prod.lift (f ≫ P.inc) q) :=
    hc.comp (ChartedAPI.closed_base (ho.bed.charted.red_closed P.closed) (prod.map_fst_pb _ _))
  obtain ⟨Y, T, I, g, v, a, t, u, sheet, s, hu, hy, e, rfl, ends⟩ :=
    Shape.EnvelopeAPI.raw ho ⟨hx.comp stage, hd, hi, he, closed⟩
  obtain ⟨w, transfer⟩ := M.transfers ho s hy sheet.dim le_rfl sheet.stage.stable
    hx.charted hu e z

  -- Answer at either end reduces to raw.
  have value (i : Fin 2) {X' Y' : Space R.k} {k : X' ⟶ X} {j : Y' ⟶ Y} {b : X' ⟶ Y'}
      (high : Fiber P.gd (S.overhead O.level) f (coord ((u ≫ a) ≫ v) i) k)
      (low : Fiber (S.gd O.level) (S.overhead O.level) g (coord v i) j)
      (sq : IsPullback b k j (u ≫ a)) :
      μ.mass (k ≫ f) (ECy.cap (eulerAt (coord ((u ≫ a) ≫ v) i) k) _ z) =
        ∑ l, M.ch.c l * (S.rawDegree O.level).mass (j ≫ g)
          (ECy.cap (eulerAt (coord v i) j) _ (w l)) := by
    have rk := (ProjLine.O1 (pt R.k)).isLine.pull (v ≫ perfection.proj p _)
    have cut := transfer.cut ho sq hx.charted high.thin.charted high.thin.dim
      hy.charted low.thin.charted low.thin.dim
      (PQPProper.of_closedImm low.thin.charted hy.charted low.closed).rep
      (α := eulerAt (coord v i) j) (by
        rw [add_sub_cancel_left]
        exact eulerAt_degree rk _ low.closed.carries low.range.ge)
    rw [eulerAt_base rk _ low.closed.carries low.range.ge] at cut
    exact cut.mass ho pay high.thin low.thin
  obtain ⟨_, _, _, c₀, s₀⟩ := ends 0 (fiber_inc ho ck₀)
  obtain ⟨_, _, _, c₁, s₁⟩ := ends 1 (fiber_inc ho ck₁)
  rw [value 0 ck₀ c₀ s₀, value 1 ck₁ c₁ s₁]
  simp only [(S.weight _).valid.pencil p sheet.stage sheet.dim sheet.irred v
    sheet.invariant sheet.closed c₀ c₁]

end

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brackish
