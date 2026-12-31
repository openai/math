module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Verdigris.Claim
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Procurement.Issue
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Invoice
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Spines
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Stamp.Shares.Deamp
import OAI.NumberTheory.Langlands.LatticeModifications.StitchingStation

/-!
# Assay comparison proof

Compare negatives by going through a donor suit. Amplified
distance in the coat is the same as there; and through a suit,
sharing with a raw donor representative amounts to matching
its development. Thus if the second seat shares with it, the first
does so iff we have the match in coat coordinates.

-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Verdigris

open ArithmeticIntersections Arith Supply Emission Stereo Cuisine Tide
open Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} {I : Type} {U : UFrame I}

open Stay Stamp
variable [Reamp.{0}]

private lemma imprint_like [Serre.Available.{0}] {A : Seat W} {m : entries A I}
    {z : Buoy I W.bg.N.op} (ok : (returns U A m z).Ok)
    {v w} (e : (returns U A m z).vote v = (returns U A m z).vote w) :
    Like U (imprint A m z v) (imprint A m z w) := by
  have h := (returns U A m z).resonance ok v w
  rw [e, dist_self] at h
  refine squeeze_zero (fun i => dist_nonneg) (fun i => ?_) h
  exact le_trans ((broadcast A m z i).shot.rdist_tag _ _).le
    (add_le_add (Mor.gap_pull ..) (Mor.gap_pull ..))

variable {P : Stay W}

private lemma suit_comp {B : Seat W} {f : P.seat.sys.Emb B.sys}
    {e : B.sys.Emb P.out.sys} (h : e.comp f = P.turn)
    (y : P.Suit) {X} (p : P.seat.dress.port.sys.pred X) :
    transport P y p = raise (B := P.toDonor.seat y) e (raise f p) := by
  obtain ⟨i, q, rfl⟩ := P.seat.dress.direct_full p
  rw [transport, raise, raise, ← h, WireSys.Amplifier.liftEmb_close,
    WireSys.Amplifier.liftEmb_close, WireSys.Amplifier.liftEmb_close]
  rfl

variable {J : Balcony P} {C : Coat P.seat J.seat}
  {m : entries P.seat I} {n : entries J.seat I} {z : Buoy I W.bg.N.op}

private lemma strike_compare (lit : C.Lit J) (y : P.Suit)
    {p : DomainLog P m z}
    {f : Bank P.seat m z} {g : Bank J.seat (matchTo m n) z} :
    let a := Shares P U m z f p
    let b := Shares J.stay U (matchTo m n) z g p
    let c := Strike U C m n z f g
    (b → (a ↔ c)) ∧ (c → (a ↔ b)) := by
  obtain ⟨e, l, r⟩ := lit
  have sg : Strike U C m n z f g ↔
      Like U (fun i => transport P y (f i)) (fun i => transport J.stay y (g i)) := by
    refine tendsto_congr' (.of_forall fun i => ?_)
    dsimp only
    rw [suit_comp l, suit_comp (P := J.stay) r]
    exact (WireSys.Emb.dist_app ..).symm
  dsimp only
  rw [sg, shares_suit y, shares_suit (P := J.stay) y]
  exact ⟨fun b => ⟨fun a => a.trans b.symm, fun c => c.trans b⟩,
    fun c => ⟨fun a => c.symm.trans a, fun b => c.trans b⟩⟩

open ArithmeticShtukas Choreo

variable [Serre.Available.{0}]

private lemma impressed {k : (returns U P.seat m z).Result} {v}
    (ok : (returns U P.seat m z).Ok)
    (eq : (returns U P.seat m z).vote v = k)
    (x : Scroll P.seat m z.toSticker) :
    Impressed U P.seat m z k x ↔
      Shares P U m z (imprint _ _ _ v) (convertRank P m z x) := by
  rw [shares_image]
  exact ⟨fun ⟨_, a, b⟩ => (imprint_like ok (eq.trans a.symm)).trans b, fun h => ⟨_, eq, h⟩⟩

variable [VelocityKit.{0}] {a : S.QuakeShape} {t : Terrain P.l fun _ => a}
  {θ : Tune P.l a} {j : ℚ} {Ω : Anchor.Plaque S}

private lemma prompt {k : (returns U P.seat m z).Result} {v}
    (ok : (returns U P.seat m z).Ok)
    (eq : (returns U P.seat m z).vote v = k)
    (test : ∀ p, Shares P U m z (imprint _ _ _ v) p ↔ Earned P t θ j U m z Ω p)
    (has : ∃ x, Like U (imprint _ _ _ v) (image P m z x)) :
    Prompt P t θ j U m z Ω k where
  achieves := by
    obtain ⟨x, hx⟩ := has
    exact ⟨x, (test _).mp ((shares_image (imprint _ _ _ v) x).mpr hx)⟩
  exact_test x := ((impressed ok eq x).trans (test _)).symm

private lemma contract (lit : C.Lit J) (s : P.Suit) {l} {c : ℝ}
    (ok : (returns U P.seat m z).Ok)
    (ok' : (returns U J.seat (matchTo m n) z).Ok)
    (exists_y : ∃ y, Draws J.stay t θ j U (matchTo m n) z.toSticker Ω y)
    (share : ∀ p, Earned P t θ j U m z Ω p →
      ∀ v, (returns U J.seat (matchTo m n) z).vote v = l →
      Shares J.stay U (matchTo m n) z (imprint _ _ _ v) p)
    (claim : 0 < c → ∀ v, (returns U J.seat (matchTo m n) z).vote v = l →
      ∀ p, Shares J.stay U (matchTo m n) z (imprint _ _ _ v) p ↔ Earned P t θ j U m z Ω p)
    (compare : ∀ {y}, Draws J.stay t θ j U (matchTo m n) z.toSticker Ω y →
      ∀ x, Draws P t θ j U m z.toSticker Ω x ↔ Consensus U C m n z.toSticker x y) :
    License J C t θ j U m n z c Ω l := by
  obtain ⟨v, hv⟩ := Table.surjective _ ok' l
  obtain ⟨y, hy⟩ := exists_y
  have paid : Earned P t θ j U m z Ω (convertRank J.stay (matchTo m n) z y) := hy
  refine ⟨?_, ?_, fun x _ h => compare h x, ?_, ?_, ?_⟩
  · intro k
    constructor
    · rintro ⟨w, e, p, earn, a⟩
      exact ⟨w, v, e, hv, ((strike_compare lit s).1 (share p earn v hv)).mp a⟩
    · rintro ⟨w, u, e, h, c⟩
      exact ⟨w, e, _, paid, ((strike_compare lit s).1 (share _ paid u h)).mpr c⟩
  · intro k y hy
    have earn : Earned P t θ j U m z Ω (convertRank J.stay (matchTo m n) z y) := hy
    have sh : Shares J.stay U (matchTo m n) z (tracePlate _ _ _ y) _ :=
      (shares_image _ y).mpr (.refl _)
    constructor
    · rintro ⟨w, e, p, h, a⟩
      refine ⟨w, e, ((strike_compare lit s).1 sh).mp ?_⟩
      have t : Strike U C m n z (imprint _ _ _ w) (imprint _ _ _ v) :=
        ((strike_compare lit s).1 (share _ h v hv)).mp a
      exact ((strike_compare lit s).1 (share _ earn v hv)).mpr t
    · rintro ⟨w, e, c⟩
      exact ⟨w, e, _, earn, ((strike_compare lit s).1 sh).mpr c⟩
  · rintro k x hx ⟨v, e, near⟩
    exact ⟨v, e, convertRank P m z x, hx, (shares_image _ x).mpr near⟩
  · intro pos
    exact prompt ok' hv (claim pos v hv)
      ⟨y, (shares_image _ y).mp (share _ paid v hv)⟩
  · rintro pos att k ⟨w, e, p, h, a⟩
    refine prompt ok e ?_ a.exists_image
    intro q
    have t : Strike U C m n z (imprint _ _ _ w) (imprint _ _ _ v) :=
      ((strike_compare lit s).1 (share _ h v hv)).mp a
    exact ((strike_compare lit s).2 t).trans (claim pos v hv q)

public theorem assayLaw [SprintKit] [Lander.PrintedKit] {D}
    (pr : Procurement W D) : AssayLaw W D := by
  intro I U P J C a t θ j d m n r lit fit rank pri scene book z c tend high Ω
  have tn := tend.cross fit rank scene.vi.toFits book.rank
  have va := (valid_iff pri).mpr ⟨_, tend⟩
  have vb := (valid_iff book.claim.ready.xy).mpr ⟨_, tn⟩
  let := book.ci
  obtain ⟨s, -⟩ := pr.mirror scene book.rank
  refine contract lit s va.holds vb.holds (draws_some book tn.focal high Ω)
    ?_ ?_ (draws_iff lit book tn.focal high)
  · intro p h v
    exact (book.shares_vote scene vb high h v).mpr
  · intro pos v hv p
    exact book.shares_earned scene vb high hv (mul_pos pos (pow_pos (div_pos
      (J.stay.pulp t).vol_pos (P.pulp t).vol_pos) _)) tn.limit p

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Verdigris
