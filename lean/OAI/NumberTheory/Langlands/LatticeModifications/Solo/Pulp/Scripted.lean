module

public import OAI.NumberTheory.Langlands.LatticeModifications.WispyReader
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.Screen

/-!
# Credential for the deployed Charge formulas

See `Scripted` below. This Prop is for one qualified socket (`Brief`);
the closure theorem gives it for all.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

open ArithmeticIntersections Arith Supply Emission Rush Wall _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab WT AG AG.Space _root_.Filter _root_.Topology _root_.CategoryTheory
open scoped AG.Concrete LatticeModifications.Concrete
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Serre.Available.{0}]
  {W : Palace S} [W.Installed] [Payroll W]
  (P : Pulp W) {g : Rise P.l Unit} (z : g.Tags)
  (G : Face) (j : ℕ) {d : Diadem g} (k : Crown d) (c : Census)
  [AG.Good (pt (P.l.roster Unit).k)]
  [MarkProper (P.l.roster Unit).p (P.l.roster Unit).k (P.l.roster Unit).n (P.l.roster Unit).E]
  [MarkActionLaws (P.l.roster Unit).p (P.l.roster Unit).k (P.l.roster Unit).n (P.l.roster Unit).E]
  [ReelBase (P.l.roster Unit)]

/-- The width wage at this actual deck is the bounty of the indicated
arithmetic Matinee. The two readings `price` (a creator through a smooth
plaque weight) and `wide` (a general Canvas state, one auxiliary exponent)
are given by compact charge exactly on this Matinee. -/
def Screened {H : ℝ} (h : 1 ≤ H) (e : Deck frame)
    (m : (P.script.theme Index).Records) : Prop :=
  P.Accredited z G j k c h e m ∧
  (∀ mode, (P.badge z G j k h e m).stand.Cinema mode S.clock.totalDim) ∧
  (∀ (i : (P.l.roster Unit).I) (n made chip mode Z),
    (P.widthWage z G j k mode h e m).price i n made Z chip =
      ∑ b ∈ Finset.Iic ((g.shape g.base).profile i).dim,
        MvPolynomial.eval 0
          (feature (Canvas.smooth _) ((charged (P.l.roster Unit)).sign d.A (P.gauge z G) i n b)
            ((P.badge z G j k h e m).matinee mode Z)
            (MarkCH.act _ (made b) (MarkCH.std _ chip)))) ∧
  (∀ (i : (P.l.roster Unit).I) (n b C α mode Z),
    (P.widthWage z G j k mode h e m).wide i n b C α Z =
      MvPolynomial.eval 0
        (feature C ((charged (P.l.roster Unit)).sign d.A (P.gauge z G) i n b)
          ((P.badge z G j k h e m).matinee mode Z) α))

variable [Reamp.{0}]

/-- Credential at width (arithmetic pose) together with the specialization
criterion for `price` at rank. For a specialization criterion at rank
for `wide` in our application, see also `TraceCharge.StampClosure` (on scores
summed over auxiliary exponents).

This socket has production, the ordnance and gauge are in compact range,
and all actual price venues indicated by `ActDeck` are screened.
`localWidth` is the terminal wage (required equation only at widths ≥ 1).
Thus the rank criterion genuinely reads the above prices (these widths are
eventually ≥ 1 by `Far`).
-/
def Scripted : Prop :=
  P.tape.Producer (W.fleet P.p) (c.emblem P.l) ∧
  Roomy d.A ∧ d.A.WTReady ∧ (P.gauge z G).Valid ∧
  (∀ i n b, WTProgram.State d.A (P.gauge z G) i n b) ∧
  (∀ {H : ℝ} (h : 1 ≤ H) {e m}
    (_ : P.ActDeck G e m (fun _ => H)), P.Screened z G j k c h e m) ∧
  (∀ {I J : Type} {U : UFrame I} {V : UFrame J} {q : U.Branch V} {w : J → ℝ} {a}
    (_ : q.Far w) (_ : (P.patch I).Fits ⊤ G P.face a),
    P.Receipt z G j k c q w a) ∧
  (∀ {H : ℝ} (_ : 1 ≤ H),
    P.ActDeck G {(P.terminal P.pol).card} (P.terminal P.pol).data (fun _ => H)) ∧
  (∀ {H : ℝ} (h : 1 ≤ H) (mode),
    (P.till z G j k mode).localWidth H =
      P.widthWage z G j k mode h {(P.terminal P.pol).card} (P.terminal P.pol).data)

variable [(P.l.roster Unit).Valid]
    [ChowPointAPI (P.l.roster Unit).k] [ProperCancel (Space (P.l.roster Unit).k)]
    [BookLaw] [SealLaw] [TillLaw] [Collapse.RateTheorem]
    [Desk W] {P z G j k c}

lemma Brief.scripted (basis : Launch (P.l.roster Unit))
    {D : Daylight S} {r : Reservoir} (pay : Payor W D r c)
    (prod : P.tape.Producer (W.fleet P.p) (c.emblem P.l))
    (E : P.Brief z G j k c) (cover : P.CoversPanel G) :
    P.Scripted z G j k c :=
  ⟨prod, E.roomy, E.ready, E.valid cover, E.state basis cover,
   fun h _ _ act =>
    let a := pay.accredited E h act
    ⟨a, a.cinema prod, a.price prod basis cover,
      fun i n b C α mode Z =>
       Concrete.show_value_wide basis E.ready (E.valid cover) (a.cinema prod mode) i n b C Z α⟩,
   fun far fit => pay.receipt E far fit,
   fun h => E.viable.duty.actDeck_terminal E.sub E.ne h,
   fun h mode => localWage mode h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp
