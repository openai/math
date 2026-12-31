module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solara.RosReading
public import OAI.NumberTheory.Langlands.LatticeModifications.Solara.AtWidth.Window
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.LocalMarket.Local
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Bridge

/-!
# The horizontal coefficient

A rank salary on the Y slot gives, per cleared translated pulse,
the trace gap. Backing supplies records, including ones used
for reading the coefficient at the appointment.

To apply this to Exchange, we will use Reader on any submask
of the interior. Here we prove the needed sampling rule.
 -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solara

open Solo ArithmeticIntersections Arith Supply Wall AG AG.Space TraceCharge
set_option autoImplicit false
open _root_.Filter

private lemma normalize {f v : ℝ} (pos : 0 < f) (eq : f^2 = v) (r : ℂ) :
    r / f = -(f : ℂ) * (-r / v) := by
  subst v
  rw [Complex.ofReal_pow]
  have h : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pos.ne'
  field_simp

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} [Serre.Available.{0}] [Reamp.{0}]
  {I : Type} {U : UFrame I} {H : Plaza.Station W U}
  {D : Daylight S} {r : Reservoir} {c : Census}

section samples

open Plaza Set
open scoped _root_.Topology Pointwise

variable [DG.Db.Law] [HaveLocale]
    {p : H.Pulse} {mode : Seal.Mode} {e : H.spool} {y : H.Y mode e} {ψ : y.hall.cat → ℂ}
    {Ω R : Anchor.Plaque S} {L : Offset S.n k → ℂ}

lemma reader_of_samples
    (sub : (R : Set (Offset S.n k)) ⊆ interior (Ω : Set (Offset S.n k)))
    (cont : Continuous L)
    {A} (dense : interior (reverse H.P.l Ω : Set (Offset S.n k)) ⊆ closure A)
    (samples : ∀ x ∈ A, H.Recital D r p y ψ x⁻¹ (L x⁻¹)) :
    H.Reader D r p y ψ R L := by
  have d : (R : Set (Offset S.n k)) ⊆ (closure A)⁻¹ := by
    intro g hg
    change g⁻¹ ∈ closure A
    apply dense
    change g⁻¹ ∈ interior (Ω : Set (Offset S.n k))⁻¹
    have h : (interior (Ω : Set (Offset S.n k)))⁻¹ ⊆ (Ω : Set (Offset S.n k))⁻¹ :=
      preimage_mono interior_subset
    apply interior_maximal h isOpen_interior.inv
    change g⁻¹⁻¹ ∈ interior (Ω : Set (Offset S.n k))
    rw [inv_inv]
    exact sub hg
  have e := closure_minimal d isClosed_closure.inv
  refine ⟨cont.continuousOn, ?_⟩
  intro g hg V hV N
  have c : Continuous (fun x => (x⁻¹, L x⁻¹)) := continuous_inv.prodMk (cont.comp continuous_inv)
  have m : (fun x => (x⁻¹, L x⁻¹)) ⁻¹' V ∈ 𝓝 g⁻¹ :=
    c.continuousAt (by simpa only [inv_inv] using hV)
  have ag : g⁻¹ ∈ closure A := e hg
  obtain ⟨x, xm, xa⟩ := mem_closure_iff_nhds.mp ag _ m
  obtain ⟨q,hq,shift,b,d,hL,freq⟩ := samples x xa
  obtain ⟨s,hs,gs⟩ := (freq.and_eventually (eventually_gt_atTop N)).exists
  obtain ⟨t,ht,gt,big⟩ := (freq.and_eventually
    ((eventually_gt_atTop s).and (eventually_gt_atTop (N * s)))).exists
  exact ⟨x⁻¹, q, hq, shift, b, d, by rw [← hL]; exact xm, s,t,gs,gt,big,hs,ht⟩

end samples

omit [VelocityKit] in
lemma ordinary_root [DG.Db.Law] {mode : Seal.Mode} {e : H.spool} (y : H.Y mode e) :
    Oriel.Ordinary (show ySeed H from y.O.root) :=
  Oriel.ordinary_of_rankOne _ (.of_forall fun _ => Bench.rank_unit _)

variable [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
  [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
  [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R] [ChartChow H.R.k]
  [MarkProper H.R.p H.R.k H.R.n H.R.E]
variable [HaveLocale] [W.Installed] [Payroll W] [DG.Db.Law]

section hear

variable {ι : Type} {a : TracePair H ι}
    {i : ι} {s : Settings c a.Y} {mode : Seal.Mode}
    {C : Canvas (H.P.l.setting Unit)} {α : State H.g C}

omit [WTProgram H.R] [ChartChow H.R.k] [W.Installed] [Payroll W] [DG.Db.Law] in
lemma TracePair.continuous_coefficient :
    Continuous (a.coefficient C α i) :=
  ((a.segment i).continuous_reading C α).div_const _

omit [ChartChow H.R.k] in
lemma RankChange.recital
    (h : RankChange a D r i s mode C α)
    {e : H.spool} (y : H.Y mode e)
    {p : H.Pulse} (clear : (a.ticket i).station.Clear D r false p)
    {g} (shift : (a.segment i).v.ShiftsTo p.v g) :
    (a.ticket i).station.Recital D r (a.ticket i).pulse y (s.pay mode C α) g
      (a.coefficient C α i g) := by
  refine ⟨_, clear, shift,
    s.pay mode C α (((yScene H).gen mode).obj y.O.root),
    -(a.segment i).reading C α g / H.P.vol, ?_, ?_⟩
  · have eq : H.factor^2 = H.P.vol := Real.sq_sqrt (S.clock.vol_pos H.P.offset).le
    exact normalize H.factor_pos eq _
  · refine Eventually.frequently ((eventually_ge_atTop 0).mono fun t ht => ?_)
    obtain ⟨Z,record⟩ := h.record clear y.O.root ht
    have hZ := h.change clear (h.root y) ht record
    refine ⟨Z,record,?_⟩
    rw [show (a.ticket i).station.m = _ from Plaza.flare_mid (a.ticket i).station.salon]
    rw [← sub_eq_iff_eq_add']
    refine hZ.trans ?_
    rw [Segment.reading_eq _ _ _ shift, priceCode, neg_div, neg_div, neg_div]
    ring

/-- Earn a Reader on any submask of the interior. -/
lemma RankChange.reader
    (h : RankChange a D r i s mode C α)
    (val : a.Valid D r)
    {e : H.spool} (y : H.Y mode e)
    {R : Anchor.Plaque S}
    (sub : (R : Set (Offset S.n k)) ⊆ interior (a.Ω : Set (Offset S.n k))) :
    (a.ticket i).station.Reader D r (a.ticket i).pulse y (s.pay mode C α) R (a.coefficient C α i) := by
  refine reader_of_samples sub TracePair.continuous_coefficient (val.solvent i).pass ?_
  rintro g ⟨v,shift,o,clear⟩
  exact h.recital y clear shift

end hear

theorem rankChange [Oriel.BureauAPI] [Oriel.WhAPI]
    (market : Plaza.LocalMarket W r D)
    {ι : Type} {a : TracePair H ι} (val : a.Valid D r)
    (wy : AtWidth a a.Y D r c)
    (i : ι) (s : Settings c a.Y)
    {mode : Seal.Mode} (up : mode.up)
    (C : Canvas (H.P.l.setting Unit)) (α : State H.g C) :
    RankChange a D r i s mode C α := by
  have site := (val.solvent i).serves.toSite
  have record {p : H.Pulse} (clear : (a.ticket i).station.Clear D r false p)
      (w : ySeed H) {t} (hy : 0 ≤ t) :
      ∃ Z, yRecord H (a.ticket i).a p mode w t Z :=
    Oriel.WhAPI.exists_record (market.backed false site clear) up mode w t hy
  have token := wy.token s mode C α up
  have changeEq {p : H.Pulse} (clear : (a.ticket i).station.Clear D r false p)
      {w : ySeed H} (ord : Oriel.Ordinary w) {t} (hy : 0 ≤ t)
      {Z} (h : yRecord H (a.ticket i).a p mode w t Z) :
      s.pay mode C α Z - s.pay mode C α (((yScene H).gen mode).obj w) =
        priceCode (mid S) t / H.P.vol * note (a.segment i).request p.v C α := by
    obtain ⟨_,eq⟩ := h
    exact ((eq.carve (market.backed false site clear)).gap_eq token.takes).symm.trans
      (token.gap _ _ _ (wy.stock i) clear ord hy)
  refine
    { seeds := ?_
      root := ordinary_root
      record := record
      change := changeEq }
  · obtain ⟨_,clear⟩ := (val.solvent i).y
    have b := market.backed false site clear
    exact Oriel.ordinary_seed b

end OAI.NumberTheory.Langlands.LatticeModifications.Solara
