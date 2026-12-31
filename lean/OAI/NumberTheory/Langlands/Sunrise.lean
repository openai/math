module

public import OAI.NumberTheory.Langlands.Keep
public import OAI.NumberTheory.Langlands.Stay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.BareFluent

/-!
# Sunrise: price at yaw zero

The ridges in the unwashed kiosk for login.
The lower cut is the image of depth, upper cut is top.
In the unwashed packet gear. Exact in the Era.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open Filter LatticeModifications
open scoped Ac

open Supply

variable [Serre.Available.{0}] {I D : Type} {M : Machine I} {s : Station I}

namespace Office

variable {o : Office M D} {x : Sheet M.N D}

abbrev DawnCut (o : Office M D) (x : Sheet M.N D) (b : Bool) (i : I) :
    Sb (o.obj x.box i) :=
  if b then ((o.lamp.τ i).app _).range else ⊤

def Sunrise (o : Office M D) (s : Station I) (x : Sheet M.N D) : Prop :=
  ∀ b, o.ridgeCut s x b = ridge.sub s.U o.ink (o.DawnCut x b)

theorem Tight.sunrise (h : o.Tight s x) (r : Reckons s o.lamp)
    (sw : Swarm s x.tag.width x.box)
    (tau : Compat s o.lamp.τ)
    (high : OrdLE s x.tag.width ⊤ (o.rate x false))
    (low : OrdLE s x.tag.width (o.rate x true) (Plate.push ⊤ o.lamp.τ)) :
    o.Sunrise s x := by
  have ec := r sw h.auth
  have a : o.ridgeCut s x false = ridge.sub s.U o.ink (o.DawnCut x false) := by
    change _ = ridge.sub s.U o.ink (fun i => ⊤)
    apply le_antisymm
    · rw [ridge.sub, ULPlan.sub_top]
      exact le_top
    apply ridge.lift (o.footed ..)
    rw [h.cut]
    exact ((subtle_iff_air s o.lamp ..).mp ec.top.2).trans ((subtle_iff_air s o.lamp ..).mp (ec.order high))
  intro b
  cases b
  · exact a
  let m := fun i => (o.lamp.τ i).app (o.obj x.box i)
  have e (i) : o.DawnCut x true i = (m i).push ⊤ := (Mor.push_top _).symm
  apply le_antisymm
  · apply ridge.lift
    · refine ⟨1, .of_forall fun i => ?_⟩
      rw [Film.foot, Film.force, Film.force, Mor.seq_aid]
      exact le_rfl
    rw [h.cut]
    refine ((subtle_iff_air s o.lamp ..).mp (ec.order low)).trans ?_
    refine ((subtle_iff_air s o.lamp ..).mp (ec.push _ tau).1).trans ?_
    rw [show o.DawnCut x true = fun i => (m i).push ⊤ from funext e]
    exact (haze _ _).fuse.cut_mono fun i => (m i).push_mono le_top
  · rw [show o.DawnCut x true = fun i => (m i).push (o.DawnCut x false i) from funext e]
    have sq (A) : ridge.sub s.U o.ink (fun i => (m i).push (A i)) =
        ((ridge s.U o.ink).plan.map (o.land s x) (o.land s x) m).push
        (ridge.sub s.U o.ink A) :=
      ULPlan.sub_push (ridge s.U o.ink).plan (o.land s x) (o.land s x) m A
    rw [sq, ← a, Office.ridgeCut, ← sq]
    exact ULPlan.sub_mono (ridge s.U o.ink).plan (o.land s x) fun i => (o.pin s x i).deep

end Office

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications
open scoped Ac

open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}

namespace Arena

/-- Exact login cuts before wash. -/
def Aurora [Zero D] (a : Arena x t s U f D ι) : Prop :=
  ∀ X, Valuable a.old.st a.old.head X → X.tag.yaw = 0 →
    a.office.Sunrise a.old.st X

lemma Manor.aurora [AddCommGroup D] {a : Arena x t s U f D ι} (h : a.Manor)
    [OpenWater] [HarborCore]
    (high : ∀ u, a.old.st.F.White u → OrdLE a.old.st u ⊤ (a.office.duo.hi 0))
    (low : ∀ u, a.old.st.F.White u →
      OrdLE a.old.st u (a.office.duo.lo 0) (Plate.push ⊤ a.office.lamp.τ)) :
    a.Aurora := by
  intro X hx hy
  let k := h.key
  apply (h.tight hx).sunrise (HarborCore.reckon k.aboard.sail.anchor) hx.swarm
    (.of_forall fun i => (k.aboard.full i).wr)
  · unfold Office.rate
    rw [hy]
    exact high _ hx.swarm.white
  · unfold Office.rate
    rw [hy]
    exact low _ hx.swarm.white

end Arena

open Wall Mitten Lander Teller Custodian

variable {Flt : Fleet B.rates p} {d : Deck U}
variable {μ : Mist l y t}
variable {c : t.DayRights s l y Flt} {w : m.Warranty s l Flt}
variable {z : Island l y} {Z : Finset ℕ} {σ : Type}
variable {L : Legend l y Z σ}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}

variable [JacketKit] [OpenWater] [HarborCore] [Period.TillKit]
variable [AddCommGroup D] [Module ℚ D] {a : Arena x t s U f D ι}

lemma Story.aurora (run : Story μ c a) (h : a.Manor) : a.Aurora := by
  cases run with
  | bare =>
    apply h.aurora
    all_goals
      intro _ _
      apply OrdLE.cheap
      intro i X
      exact le_rfl
  | paid M pays k high =>
    have a := Period.TillKit.active
      (pays.toKey.register _ (pays.earns high.toStatus high.high)).opened
    exact h.aurora a.posted.high a.posted.low

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
