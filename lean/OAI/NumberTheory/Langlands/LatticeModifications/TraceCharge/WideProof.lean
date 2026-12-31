module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.SoloPlaque
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Proration
import OAI.NumberTheory.Langlands.BenchFare

/-! # The width law -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission Oriel _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab
set_option autoImplicit false


lemma calm_through {ι : Type} [Finite ι]
    {V : Lab.Venue (orthant ι)} (v : V.Staffed) {q}
    (h : V.Through (ic 1) q) :
    Calm (C := V.C.triCat) q := by
  have hz : ic 1 ∈ (orthant ι).tube := by rw [mem_tube, im_ic]; exact fun _ => one_pos
  obtain ⟨k, hk⟩ := h.bound
  refine calm (k := k) (V.P.price (ic 1)) (fun X => (hk X).trans_eq ?_)
  rw [v.bench.fare_eq hz]
  rfl

lemma cancel_slit (H vol : ℝ) {d : ℝ} (hd : 0 < d) (p n x y : ℂ)
    (h : (H : ℂ) * (x - y) = (d : ℂ) * (p * n)) :
    (H / vol) • x / (d : ℂ) - (H / vol) • y / (d : ℂ) = p / vol * n := by
  rw [← sub_div, ← smul_sub, Complex.real_smul, Complex.ofReal_div,
    div_mul_eq_mul_div, h, div_right_comm, mul_div_cancel_left₀,
    div_mul_eq_mul_div]
  exact_mod_cast hd.ne'

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}
  [Serre.Available.{0}] [Reamp.{0}] [W.Installed] [Payroll W]
  {D : Daylight S} {r : Reservoir} {c : Census}
  {s : Siting W}
  [ChowBM s.roster.k] [Biv (Space s.roster.k)]
  [Good (pt s.roster.k)] [AG.Orientation s.roster.k]
  [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
  [ChainOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [TileOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E]
  [WTProgram s.roster] [ChartChow s.roster.k]
  [HaveLocale] [DayLaw] [Solo.Desk W]
  [ReceptionAPI] [BookLaw] [SealLaw]
  (w : WidthPayor W D r c)
  (z : Visit s) (k : Caliber s.g c)
  (civil : Civil k.d.A (s.P.gauge (beta s.g) s.G))
  {mode : Seal.Mode}


include w civil

theorem widthLaw (op : Opera D r s) (up : mode.up)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :
    WidthLaw D r c s z k mode C α := by
  have pay := w.paysWidth (s.brief k) z.wide z.act mode
  have staff : (z.foyer.V mode).Staffed := z.staff mode
  have h : (z.foyer.V mode).Through (ic 1) (z.salary k mode C α) :=
    civil.backs _ C α pay staff
  refine ⟨h.isCharge, ?_⟩
  intro ι _ Q t v o paid x x' hx hx' same y hy δ hd _ _ _ _ hf hg vol
  have slit := slit_price (op.quest t paid z) up h.isCharge (calm_through staff h)
    hx hx' same hy hd hf hg
  refine cancel_slit _ vol hd.1 _ _ _ _ (slit.trans ?_)
  rw [Finset.mul_sum (a := priceCode _ _)]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => bonus w z k civil up (paid.paid i) hx hy C α)

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

