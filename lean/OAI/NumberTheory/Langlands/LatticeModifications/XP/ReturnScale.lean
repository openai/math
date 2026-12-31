module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.DialReturns
public import OAI.NumberTheory.Langlands.LatticeModifications.RateSchedule
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Rate clause for calendar returns along schedule quotients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open scoped Ac
open Filter
open Supply
open scoped Topology
open PIT Emission Podium
variable {κ : ℕ}

variable {Leg : Type} [Fintype Leg] {C : ClockData Leg} {q : Fuel}

def Calibrated {S : Script} (m : S.Record) (q : Fuel) (s : Schedule C) :=
  ∀ t ∈ m.tray.kit.tokens, m.scale.factor t = (q.regulator s m.tray).factor t

lemma Calibrated.unit {S : Script} {m : S.Record} {s : Schedule C}
    (h : Calibrated m q s) (z : Marker) (w : z.word ⊆ m.tray.kit.tokens) :
    m.scale.unit z = (q.proxy m.tray).unit z * ∏ i ∈ z.slots, s.pixel (i, z.name i) := by
  have e : m.scale.unit z = (q.regulator s m.tray).unit z :=
    Finset.prod_congr rfl fun _ ht => h _ (w ht)
  have inj : Set.InjOn z.token (z.slots : Set ℕ) :=
    fun _ _ _ _ e => congrArg Token.slot e
  rw [e, q.regulator_unit, q.scale_unit, Marker.word, Finset.prod_image inj]
  rfl

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J} {x : Years K S} {y : Years K T} {b : U.Branch V}
  {c : Calendar x b y} {F : Face} {m : S.Records} {n : T.Records}
  {s : I → Schedule C} {t : J → Schedule C}

def CalibratedYears (U : UFrame I) (m : S.Records) (q : Fuel) (s : I → Schedule C) :=
  ∀ᶠ i in U.f, Calibrated (m i) q (s i)

omit [Serre.Available] in
lemma calibratedYears {A : S.Patch} {d : Deck U}
    (fuel : A.Fueled U q s) (ok : A.OK d m) : CalibratedYears U m q s := by
  filter_upwards [ok.tray, ok.scale, fuel] with i e hi f
  rw [← e, f] at hi
  exact hi

omit [Serre.Available] in
private lemma variable_color {p : ℕ → ℝ} (h : Schedule.Quotients s b.reindex t F p)
    (i) (k : I → ℕ) (w : ∀ᶠ a in U.f, (i, k a) ∈ F) :
    Tendsto (fun j => (s (b.base j)).pixel (i, k (b.base j)) /
      (t j).pixel (i, k (b.base j))) V.f (𝓝 (p i)) := by
  intro R hr
  have uniform : ∀ᶠ j in V.f, ∀ a : F, a.val.1 = i →
      (s (b.base j)).pixel a / (t j).pixel a ∈ R := by
    refine eventually_all.mpr fun a => ?_
    by_cases e : a.val.1 = i
    · subst i
      exact (h.lim a.val a.property |>.eventually hr).mono fun _ hj _ => hj
    exact .of_forall fun _ f => (e f).elim
  exact ((b.tendsto.eventually w).and uniform).mono fun _ hw => hw.2 ⟨_, hw.1⟩ rfl

theorem dial_accord {p : ℕ → ℝ}
    (old : Aboard (stand κ m U F) (x.lamp m))
    (oldLamp : ∀ i, (x i).lamp.Balanced)
    (new : Aboard (stand κ n V F) (y.lamp n))
    (newLamp : ∀ i, (y i).lamp.Balanced)
    (mat : c.Match m n) (cm : CalibratedYears U m q s) (cn : CalibratedYears V n q t)
    (h : Schedule.Quotients s b.reindex t F p) :
    DialAccord κ c F m n (∏ i ∈ F.slots, p i) where
  matched := mat
  old := old
  oldLamp := oldLamp
  new := new
  newLamp := newLamp
  pos := Finset.prod_pos h.pos
  rate {w A z} mark := by
    let col i a := (z a).name i
    let r i j := (s (b.base j)).pixel (i, col i (b.base j)) /
      (t j).pixel (i, col i (b.base j))
    have lim (i) (hi : i ∈ F.slots) : Tendsto (r i) V.f (𝓝 (p i)) := by
      apply variable_color h i (col i)
      filter_upwards [mark.marked, mark.allowed.fits] with a ma fa
      exact fa.2 ((z a).token i) (ma.1.subset
        (Finset.mem_image_of_mem _ (ma.2.symm ▸ hi))) _ _ rfl
    refine (tendsto_finsetProd _ lim).congr' ?_
    filter_upwards [b.tendsto.eventually mark.marked, b.tendsto.eventually mark.allowed.valid,
      b.tendsto.eventually cm, cn, mat.tray] with j mj v co ne e
    have hw : (z (b.base j)).word ⊆ (m (b.base j)).tray.kit.tokens := mj.1.subset.trans v
    change _ = (m _).scale.unit (z (b.base j)) / (n _).scale.unit (z (b.base j))
    rw [co.unit _ hw, ne.unit _ (e.symm ▸ hw), e,
      mul_div_mul_left _ _ ((q.proxy _).unit_pos _).ne',
      ← Finset.prod_div_distrib, mj.2]
    rfl

theorem accord {p : ℕ → ℝ}
    (old : Aboard (m.station U F) (x.lamp m))
    (oldLamp : ∀ i, (x i).lamp.Balanced)
    (new : Aboard (n.station V F) (y.lamp n))
    (newLamp : ∀ i, (y i).lamp.Balanced)
    (mat : c.Match m n) (cm : CalibratedYears U m q s) (cn : CalibratedYears V n q t)
    (h : Schedule.Quotients s b.reindex t F p) :
    Accord c F m n (∏ i ∈ F.slots, p i) :=
  (dial_accord (κ := 3) old oldLamp new newLamp mat cm cn h).standard

end OAI.NumberTheory.Langlands.LatticeModifications.XP
