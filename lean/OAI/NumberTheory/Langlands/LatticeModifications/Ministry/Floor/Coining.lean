module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Holding
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Daypass
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Emit
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Issue
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Whistle
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Padded
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Customers

/-!
# Coining

Issue the reader's earnings at the base climbing price, and a stock
for all dawning directions. Stock is chosen once, before the
pick or sale. At struck dawn tokens, we can run the economics
with marker day passes (opening the batch gate).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian Peak _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
variable {r : Roster} {B : Wall.Shape r} {v : Arena B M}

namespace Floor

/-- Issue at labels. -/
def stock (Q : Floor v.wheel h e) (f : Frame Ω v.turret)
    (θ : e.O.Prices v.m.Q) : Arena.Stock v where
  spark d y m Y := emit (h y.2) ((Q.tag (e.coupon (f.n y.1) (f.mask y.1 m)
    d.j (rate θ d.f))) y.2 Y)
  rank _ _ _ _ := (wants_emit ..).1

abbrev yaw (d : Arena.Dawn v) : v.Yaw := (Sway.const _ d.j,d.f)

namespace Holding
variable {Q : Floor v.wheel h e} {paint : Worth.Paint S v.wheel}
  {f : Frame Ω v.turret} {θ : e.O.Prices v.m.Q} {k : v.Pick} {u : e.O.Sale}
variable (a : Q.Holding paint f θ k u)

include a

theorem hero [WhistleKit.{0}] [PrintingKit] :
    (Q.month paint f θ k u).Hero where
  floats := a.profit.reliable.toSetup.floats
  reads w j l Y m z t ht small x hx := by
    let w' := f.leaf e paint k
    have temp' : temp v.wide Y = v.wheel.here w :=
      PIT.Station.variety_eq (s := v.st) (PIT.Station.variety_near z.width) rfl
    have live : u.reprice.Live (w'.pigment j.drift Y) 0 := by
      change u.reprice.Live (paint (temp v.wide Y, Drift.limitHom _ j.drift)) 0
      rw [temp']
      have eq : rate θ (v.m.climb j).2 = 0 := by
        change θ.read (v.m.Q.costs.cost (qr 0)) = _
        rw [map_zero,map_zero,map_zero]
      rw [← eq]
      exact a.rate_live (x := w) (d := v.m.climb j) l
    have post : (w'.annual Q u).Post j.drift Y m :=
      ⟨⟨aperture (x := w) (d := v.m.climb j) (a.mount.zone l), live.wide⟩, w, Arena.widen_ord z⟩
    have h := a.profit.reliable.post post
    have ha := Leaf.applicant_post a.operating.gates.slack post
    let E : Battery v.machine := fun y => (t y).aux
    exact WhistleKit.listens a.profit.reliable j.drift Y 0 m (cell Y E) E
      (fun y => (t y).trim) x h.1 h.2.1 (a.profit.heats ha) live ht small hx

lemma dawn (d : Arena.Dawn v) : v.head.live d.w (yaw d) := by
  refine ⟨d.support,a.mount.robust ?_⟩
  simpa only [yaw,Sway.limit_const] using d.pos

lemma opens (d : Arena.Dawn v) {Y : v.Years → Tokens} (trim : v.st.trim Y)
    (tok : ∀ᶠ y in v.st.U.f, d.Token y.2 (Y y)) :
    ∃ m, OrdMark (openDay v.wide) d.w Y m := by
  classical
  let m y := if h : d.Token y.2 (Y y) then h.struck.choose else default
  exact ⟨m,{
    white := (a.mount.bright a.lanes (a.mount.zone (a.dawn d))).1
    width := {
      supports := d.support
      current := tok.mono fun _ t => t.width.symm ▸ d.support
      le := tok.mono fun _ t => le_of_eq t.width.symm
      upper c ε hε := tok.mono fun _ t => (congrFun t.width c).trans_le
        ((le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_right hε.le))
    }
    allowed := ⟨tok.mono fun _ => Arena.Dawn.Token.valid,
      tok.mono fun _ => Arena.Dawn.Token.fits⟩
    marked := by
      filter_upwards [tok] with y t
      rw [show m y = t.struck.choose from dite_eq_left t]
      exact ⟨t.struck.choose_spec.1,t.struck.choose_spec.2.1.1⟩
    gate := .of_forall fun _ _ => Nat.zero_le _
    trim := trim
    plain := tok.mono fun _ => Arena.Dawn.Token.plain
  }⟩

theorem earn [CouponKit.{0}] [PrintingKit]
    (pass : (f.leaf (r := openDay v.wheel) e paint k).Profit Q.opened u) :
    (Q.month paint f θ k u).Earn (Q.stock f θ) := by
  intro d Y x trim on
  let r := openDay v.wheel
  let r' := openDay v.wide
  let w := f.leaf (r := r) e paint k
  have tok := on.mono fun _ => And.left
  obtain ⟨m,ord⟩ := a.opens d trim tok
  have z : temp r' Y = v.st.here d.w := by
    apply PIT.Station.Attained.temper_eq
    refine ⟨ord.width.current, tendsto_const_nhds.congr' ?_⟩
    exact tok.mono fun _ t => congrArg r'.here t.width.symm
  have shape : w.pigment d.aperture Y = w.shape (v.st.here d.w, d.aperture) :=
    congrArg (fun x => w.shape (x,d.aperture)) z
  have live : u.reprice.Live (w.pigment d.aperture Y) (rate θ d.f) := by
    rw [shape]
    exact a.rate_live (x := d.w) (d := yaw d) (a.dawn d)
  have apply' : w.Applicant d.aperture Y :=
    ⟨Customer.ord a.operating.opened.gates.slack ord,
      aperture (x := d.w) (d := yaw d) (a.mount.zone (a.dawn d)), live.wide⟩
  apply Daypass.voucher
  change (w.annual Q.opened u).Voucher x u.reprice.native d.aperture
    (w.shape (v.st.here d.w,_)) (rate θ d.f)
  rw [← shape]
  exact pass.emitted apply' live (on.mono fun _ => And.right)

end Holding
end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
