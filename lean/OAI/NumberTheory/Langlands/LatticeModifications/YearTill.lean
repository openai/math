module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Till
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Run
public import OAI.NumberTheory.Langlands.LatticeModifications.Angle
import OAI.NumberTheory.Langlands.LatticeModifications.OpenBuy

/-!
# The till of an actual run

Raw moves can also be financed. At white width and yaw zero the
deposit licenses even bare buttons.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter Supply PIT Emission Teller Lander Custodian Wall
open scoped Ac

variable {I : Type}

namespace Custodian.Period

lemma reseat_top {g : Mirror.Gear} (X Y : g.N) :
    reseat (g := g) (X := X) Y ⊤ = ⊤ := by
  unfold reseat
  split
  · subst Y; rfl
  · rfl

lemma panel_zero {M : Machine I} {p : Lamps M} {σ : Type} {s : Station I} {h : Holders p}
    {O : Pillar.Orchard σ} (q : Period s h O) (i A) :
    q.panel 0 i A = ⊤ := by
  simp only [panel, Booklet.pin, Booklet.sticker, Register.sticker_zero]
  exact reseat_top _ _

end Custodian.Period

variable {U : UFrame I} {F : Face} {K : Ac.{0}} [Tensor K] {E : Costumer K} {T : Theme I}

namespace Costume

private lemma pull_back {N : Ac.{0}} {X Y Z : N} {f : Mor X Y} {g : Mor Y X}
    (e : Y = Z) (h : g ≫ₐ f = aid _) : ∃ g', g' ≫ₐ castArrow rfl e f = aid _ := by
  subst Z
  exact ⟨g, h⟩

lemma bill_auth {S : Script} {x : Costume E S} (ready : x.Ready) {a : S.Record} (ha : a.Sound)
    (w : Written a.tray (x.chart a).book (x.gear a))
    {A : Tokens} (h : A ⊆ a.tray.kit.tokens) (pl : A.Plain) :
    ∃ g, g ≫ₐ x.bill a A = aid _ := by
  have e : (x.chart a).book.v (a.tray.base A) = (x.gear a).v (deg A) :=
    (congrArg _ (pl.base _)).trans (w.page h pl).symm
  have split := (ready.valid a ha).quotient.split (ha.names.base_sub h)
  unfold bill Dust.Chart.bill
  erw [dite_eq_left e]
  exact pull_back e split

end Costume

namespace Lander.Run
variable {m : T.Records} {σ : Type} {O : Pillar.Orchard σ} (x : Run E T)

abbrev wide : x.years.Wide := fun i => (x.pay i).lamp

abbrev month (m : T.Records) := x.years.wide x.wide m

abbrev fieldbook (m : T.Records) : Books (x.holder m).gears :=
  fun i => ((x.actor i).chart (m i)).book

structure Actual (q : Period (m.station U F) (x.holder m) O) : Prop where
  ready (i) : (x.actor i).Ready
  book : q.b = x.fieldbook m
  tray : ∀ᶠ i in U.f, q.D.tray i = (m i).tray
  sound : ∀ᶠ i in U.f, (m i).Sound

variable {x}

lemma Actual.buy {q : Period (m.station U F) (x.holder m) O}
    (h : x.Actual q) (good : q.Good) :
    ∀ᶠ i in U.f, ∀ A ⊆ ((m.station U F).K i).tokens, ∀ w,
      (x.actor i).B.rank w.carrier = 1 →
      x.buttons i (m i) A w → q.buy 0 i A w := by
  have page := good.printing.written
  rw [h.book] at page
  filter_upwards [page, h.tray, h.sound, good.sleeve] with i pw eq hu sl
  rw [eq] at pw
  intro A sub w one mint
  obtain ⟨pl, v, r, rfl⟩ := mint
  unfold Period.buy
  rw [Period.panel_zero]
  apply Bought.post_rotor _ (Costume.bill_auth (h.ready i) hu pw sub pl)
  exact ⟨r.hot.map _, (sl.valid.rank _).trans one⟩

lemma Actual.reliable {q : Period (m.station U F) (x.holder m) O}
    (h : x.Actual q) (good : q.Good)
    {D : Type} [AddCommGroup D] [Module ℚ D] {fee : D →+ O.Fee} {w : Qty}
    (r : (q.reel fee).Reliable (q.award fee) (m.station U F) w 0) :
    (x.years.widthReel x.buttons m D).Reliable (q.award fee) (m.station U F) w 0 := by
  apply r.mono
  filter_upwards [h.buy good] with i buy
  intro t _ A sub v
  rw [smul_zero]
  rintro ⟨step, width, rank, pass⟩
  refine ⟨step, width, rank, ?_⟩
  change q.buy (fee 0) i A v
  rw [map_zero]
  exact buy _ sub _ rank pass

variable (x) {R : Roster} {S : Wall.Shape R} {Q : Counter S F}

structure Registered (a : Period.Till (m.station U F) (x.month m) (x.holder m) Q)
    (n : ℕ → ℕ) : Prop where
  ground : x.Ground
  actual : x.Actual a.era
  opened : a.Opened
  ci : U.CI
  age : ∃ d, x.years.Age U x.buttons n d F m
  dim : a.O.dim = F.light n

variable {x}

theorem Registered.fits [Period.TillKit]
    {a : Period.Till (m.station U F) (x.month m) (x.holder m) Q}
    {n} (h : x.Registered a n) :
    a.deposit.Fits x.buttons n := by
  have active := Period.TillKit.active h.opened
  refine ⟨active.posted, h.ci, h.age, h.dim, h.ground.aboard h.age.choose_spec,
    h.ground.floor _ _, ?_, ?_⟩
  · choose s hs using h.ground.shade
    exact ⟨s, .of_forall hs⟩
  · intro w pos
    apply h.actual.reliable h.opened.bank.toGood
    apply active.reserve.native pos
    rw [map_zero]
    exact active.posted.whole.extensive _ pos

end Lander.Run
end OAI.NumberTheory.Langlands.LatticeModifications
