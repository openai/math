module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Reward
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Payor
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Thrift
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Festival
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Maker

/-!
# Annual payment for a Creator at rank
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza
open ArithmeticIntersections Arith Supply Emission Rush XP Moray Filigree Wall Solo AG AG.Space
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  [HaveLocale] {W : Palace S} [W.Installed] [Payroll W]
  {I J : Type} {U : UFrame I} {V : UFrame J}

variable [Palm.ThriftLaw] {D : Daylight S} {r : Reservoir} {c : Census}
  {P : Pulp W}
  [chow : ChowBM (P.l.roster Unit).k] [biv : Biv (Space (P.l.roster Unit).k)]
  [nice : Good (pt (P.l.roster Unit).k)] [ori : AG.Orientation (P.l.roster Unit).k]
  [mark : MarkActionLaws (P.l.roster Unit).p (P.l.roster Unit).k
    (P.l.roster Unit).n (P.l.roster Unit).E]
  [chain : ChainOrientation (P.l.roster Unit).p (P.l.roster Unit).k
    (P.l.roster Unit).n (P.l.roster Unit).E]
  [tile : TileOrientation (P.l.roster Unit).p (P.l.roster Unit).k
    (P.l.roster Unit).n (P.l.roster Unit).E]
  [wt : WTProgram (P.l.roster Unit)] [chart : ChartChow (P.l.roster Unit).k]
  {g : Rise P.l Unit} {z : g.Tags} {s : Salon g}
  {G : Face} {j : ℕ} {d : Diadem g} {k : Crown d}
  {b : U.Branch V} {w : J → ℝ} {i : P.SeatPad U}
  {K : Set S.clock.Color} {f : S.FanMap} {o : P.seat.Opals} {a : ℚ}

variable (pay : Payor W D r c)
    (brief : P.Brief z G j k c) (cover : P.CoversPanel G)
    (stock : s.Stock r) (festival : s.flare.Festival r)
    (far : b.Far w) (fits : (P.patch I).Fits ⊤ G P.face i)
    (pulse : P.Punch D r s.pantry K G j f o)
    (mem : a ∈ Set.Ioo 0 (s.pantry.rate D K))

include pay brief cover stock festival far fits pulse mem

/-- XP credit for the marker of the panel, at any lifts of axis widths. -/
theorem reward_credit (mode : Seal.Mode) {u} (lift : (P.gauge z G).Lifts u) :
    ∃ t, BP.Credit mode (railPath G) ((P.seat.lights o I).gadget U G a i.data mode)
      (some (s.flare.maker.correction (fun j => duo (u j) 0) (duo 0 (-1)))) t
      (reward P s z G j k mode b w i f) := by
  obtain ⟨σ, aligned⟩ := stock.valid.ready f
  have grant := pay.rankGrant brief far fits pulse aligned mem mode mode
  have useable := brief.cut.usable
  have valid := brief.valid cover
  have trade (n) := festival.ready.trade d.A σ n useable k.epoch
  have makes := festival.amber.makes d.A (P.gauge z G) σ useable k.epoch valid
  have coin : d.A.D.Coin (f.coin P.l) := ⟨f.clopen_coin P.l, f.fixed_coin P.l⟩
  obtain ⟨small, eq⟩ := is_fanChip f P.l
  unfold reward
  rw [← eq]
  exact grant.price_credit trade k.epoch.armed valid makes festival.tour.makerH lift coin small

omit cover festival [Palm.ThriftLaw] [HaveLocale]
  chow biv nice ori mark chain tile wt chart in
theorem reward_valid (mode : Seal.Mode) :
    BP.Valid mode (railPath G) ((P.seat.lights o I).gadget U G a i.data mode) := by
  obtain ⟨σ, aligned⟩ := stock.valid.ready f
  exact (pay.rankGrant brief far fits pulse aligned mem mode mode).valid

/-- Maker eligibility, allowing scaling of the income after reading. -/
theorem reward_maker (mode : Seal.Mode) (v : ℝ) :
    Exchange.Glacier.Maker (P.seat.lights o I) U G a i.data mode s.flare.m v
      (v • reward P s z G j k mode b w i f) := by
  obtain ⟨u, lift⟩ : ∃ u, (P.gauge z G).Lifts u :=
    Classical.axiomOfChoice (fun t => cover.surj z (Regalia.kronecker t))
  obtain ⟨t, ht⟩ := reward_credit pay brief cover stock festival far fits pulse mem mode lift
  exact ⟨_, _, _, _, _, festival.tour.makerM, ht, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
