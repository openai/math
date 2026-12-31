module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Stem.Wick
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Stem.Lands
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill.Filament

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Stem

open Langlands

/-! ## Span -/

@[expose] public noncomputable section

open Langlands.AG Space Wall Shape _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
  {σ : Type} {Y : Deck O σ} {s : Y.special.gd.Pixel} {d : ℕ} {H : Hasse s d}
  (p : Stem H) (t : Y.special.gd.Pixel)

abbrev span := pb t.inc p.sp

abbrev wide : p.span t ⟶ t.space := pb.fst ..

abbrev low : p.span t ⟶ p.Z := pb.snd ..

abbrev source : p.span t ⟶ p.X := p.low t ≫ p.i

lemma span_sq : IsPullback (p.wide t) (p.low t) t.inc p.sp := pb.isPullback ..

lemma access_path :
    p.source t ≫ p.enter = p.wide t ≫ t.inc ≫ Y.spIncl := by
  rw [source, Category.assoc, ← p.square.w, ← Category.assoc, ← (p.span_sq t).w,
    Category.assoc]

open GD.Pixel

variable {t} {u : Y.special.gd.Pixel}

def widen (h : u ≤ t) : p.span u ⟶ p.span t :=
  pb.lift (p.wide u ≫ narrow h) (p.low u) (p.span_sq u).w

lemma widen_sq (h : u ≤ t) :
    IsPullback (p.wide u) (p.widen h) (narrow h) (p.wide t) :=
  IsPullback.of_bot (p.span_sq u) rfl (p.span_sq t)

section
variable [ChartDimAPI R.k] (t)

lemma low_closed (hy : Y.Firm d) : ClosedImm (p.low t) :=
  ChartedAPI.closed_base (hy.sp.red_closed t.closed) (p.span_sq t)

lemma wide_chart (hy : Y.Firm d) : PQPChart (p.wide t) :=
  (p.chart_sp hy).base (hy.sp.red_proper t.closed).rep (p.span_sq t)

end

variable (m : Fin d)

abbrev reach : p.span (H.step m) ⟶ s.space :=
  p.wide _ ≫ H.elm m

def spoke {A} (x : p.span (H.step m) A) :
    H.L.val.Frame ((p.reach m).app x) :=
  p.face.wire.frame ((p.reach m).app x) ((p.source _).app x)
    (congrArg (fun f => Hom.app f x) (p.access_path _))

lemma spoke_natural {A B} (x : p.span (H.step m) A) (y : p.span (H.step m) B)
    (g : A ⟶ B) (e : (p.span _).map g x = y) :
    (p.spoke m x).map g ((p.reach m).naturality g x |>.symm.trans
      (congrArg (p.reach m).app e)) = p.spoke m y := by
  subst y
  exact p.face.wire.natural ((p.reach m).app x) ((p.source _).app x) _ _

def twig :
    (QC.pull (p.wide _)).obj (H.cut m.castSucc).L.sheaf.val ≅ QC.unit _ :=
  QC.isoOfEquiv (fun x => (p.spoke m x).coeffL) (by
    intro A B x y g e z
    rw [← p.spoke_natural m x y g e]
    exact (p.spoke m x).coeff_map g _ _)

def bud : (QC.unit (p.span (H.step m))).Sec :=
  ((H.cut m.castSucc).s.pull (p.wide _)).map (p.twig m).hom

lemma bud_eval {A} (x : p.span (H.step m) A) :
    (p.bud m).eval x = (show p.face.A ⟶ A from (p.source _).app x) (p.raw.S m) :=
  (p.face.wire.read m ((p.wide _).app x) ((p.source _).app x)
    (congrArg (fun f => Hom.app f x) (p.access_path _))).symm

end

/-! ## Sweep -/

@[expose] public noncomputable section

open Langlands.AG Space Wall Shape _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
  {σ : Type} {Y : Deck O σ} {s : Y.special.gd.Pixel} {d : ℕ} {H : Hasse s d}
  (p : Stem H)

open Bill Ground GD.Pixel
local notation "W" => S.Wing O.level
local notation "N" => S.overhead O.level + d

def key (i : ℕ) (t : Y.special.gd.Pixel) :
    p.span t ⟶ R.unitFlat (Coil W d i) :=
  p.source t ≫ p.raw.cut ≫ R.pick (kept W d i)

lemma key_peek (m : Fin d) :
    strand (p.bud m) = p.key m _ ≫ peek (prong W m) := by
  apply hom_ext
  intro A x
  change (⟨(),(p.bud m).eval x⟩ : Cord R.k A) = _
  rw [bud_eval]
  rfl

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]

def Obeys (q : ℚ) (i : ℕ) (t : Y.special.gd.Pixel) {r : ℤ}
    (z : ECy t.space r) : Prop :=
  ∀ x : pt R.k ⟶ p.span t, x ≫ p.low t = p.hereZ →
    Knot (p.key i t) x (ECy.eval (p.wide t) z) (fundamental _) q

variable
  [ChartDimAPI R.k] [ECyAPI R.k]
  [FlatAPI R.k] [CycleAPI R.k] [CarrierAPI R.k]
  [ChowModelAPI R.k] [ChowPointAPI R.k] [LocalDegreeAPI R.k] [Basis R.toGround]

lemma obeys_zero (hy : Y.Firm d) (h : p.Wick) (z : ECy s.space (N)) :
    p.Obeys ((p.vase hy h).budget (p.pane z)) 0 s z := by
  let q := (p.vase hy h).budget (p.pane z)
  have hk : Knot (p.i ≫ p.raw.cut) p.hereZ (p.pane z) (fundamental _) q :=
    ⟨p.iso hy h,rfl⟩
  have := ChartChowAPI.good (p.chart_sp hy).domain
  have := ChartChowAPI.good (p.wide_chart s hy).domain
  have a := Basis.ordinary (G := R.toGround) (Bulb.J W (Fin d))
  have := a.rep.source
  have pr : PQPProper s.inc := hy.sp.red_proper s.closed
  rw [pane, ECy.eval_push pr (p.chart_sp hy) (p.span_sq _)] at hk
  intro x hx
  have hu := knot_unpush (p.low_closed _ hy) x hx a.duality hk
  exact knot_pick hu _ (kept_all W d)

variable [TotalChowAPI R.k] [EulerOnAPI R.k]

lemma sweep_step (hy : Y.Firm d) (hH : H.Proper (S.overhead O.level)) {q}
    (m : Fin d) (z : ECy (H.step m).space (N - m.val)) (hz : p.Obeys q m _ z) :
    p.Obeys q (m.val + 1) _
      (ECy.cap (eulerAt (H.cut ⟨m.val, by omega⟩).s (narrow (hH.step_le m)))
        (N - (m.val + 1 : ℕ)) z) := by
  have sq := p.widen_sq (hH.step_le m)
  have c := closed_narrow hy.sp (hH.step_le m)
  have cn := ChartedAPI.closed_base c sq
  have v := p.wide_chart (H.step m) hy
  have vn := p.wide_chart (H.step (m.val+1)) hy
  have := ChartChowAPI.good v.domain
  have := ChartChowAPI.good vn.domain
  have h := (H.step m).space_charted hy.sp
  have hn := (H.step (m.val+1)).space_charted hy.sp
  have van : (H.cut ⟨m.val, by omega⟩).s.zeroSet = _ := hH.vanishing hy.sp m.isLt.le
  have iv : ((H.cut ⟨m.val, by omega⟩).s.pull (p.wide _)).zeroSet =
      Set.range (ptMap (p.widen (hH.step_le m))) := by
    rw [sq.flip.range_ptMap, QC.Sec.zeroSet_pull, van]
  have ev : (p.bud m).zeroSet = _ := (QC.Sec.zeroSet_iso _ _).trans iv
  have l := (H.cut ⟨m.val, by omega⟩).L.isLine
  have ed := eulerAt_degree l _ c.carries van.le
  have dm := hH.dim_step (show m.val+1 ≤ d from m.isLt)
  have deg : (N - m.val) - (N - (m.val+1:ℕ)) = ((1:ℕ):ℤ) := by omega
  intro x hx
  rw [ECy.eval_cap h hn (PQPProper.of_closedImm hn h c).rep dm (by rwa [deg]) v sq,
    ← Op.base_eval, eulerAt_base l _ c.carries van.le,
    ← eulerAt_iso (l.pull _) (QC.unit_isLine _) _ cn.carries iv.le (p.twig m)]
  have a := Basis.ordinary (G := R.toGround) (Coil W d m)
  have b := Basis.ordinary (G := R.toGround) (Coil W d (m.val+1))
  have := a.rep.source
  have := b.rep.source
  have key_next : p.key (m.val+1) (H.step _) =
      p.widen (hH.step_le m) ≫ p.key m _ ≫ R.pick (notch W d m) := by
    unfold key
    rw [← spool_next W m]
    rfl
  rw [key_next]
  exact knot_wire (spool W m _) b _ (p.key_peek m) cn vn.domain.charted.reduced ev.symm
    x rfl (hz _ hx)

lemma sweep (hy : Y.Firm d) (h : p.Wick) (hH : H.Proper (S.overhead O.level))
    (z : ECy s.space (N)) :
    p.Obeys ((p.vase hy h).budget (p.pane z)) d _ (hH.harvest z) := by
  let q := (p.vase hy h).budget (p.pane z)
  refine hH.harvest_induction z (fun i t _ _ y => p.Obeys q i t y) (p.obeys_zero hy h z) ?_
  rintro i hi y ih _ rfl
  exact p.sweep_step hy hH ⟨i,hi⟩ _ ih

end

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Stem
