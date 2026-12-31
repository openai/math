module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Menu.Seasoned
public import OAI.NumberTheory.Langlands.LatticeModifications.Twin
import OAI.NumberTheory.Langlands.LatticeModifications.Plain
import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Closed

/-!
Invoice with coordinate-dividend tickets. Survey from Audit and seasonality of Servings.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Kettle
open AG Space Wall

open _root_.CategoryTheory Canteen
attribute [local instance_reducible] Roster.duo
variable {R : Roster} {S : Shape R} {K I : Type}

structure Invoice {P : Layer S} (X : Farm P) (K : Type) where
  w : S.Panel → ℝ
  div : Snack K → VDivR X.param

namespace Invoice
variable {P : Layer S} {X : Farm P} (J : Invoice X K)

def tip (k : K) := Kettle.tip J.div k

def ticket (k : K) : Ticket X where
  D := (J.tip k).apex - (J.tip k).shallow
  fee := (J.tip k).apex
  net := X.hrz J.w - X.cl (J.tip k).apex

variable {D : Setting R} {F : FieldOver R.toGround}

structure Audit (π : X.space ⟶ P.space) (r : Reading D P)
    (b : I → Wall.Badge S R.home) (s : ∀ i, Stripe (b i) D)
    (g : I → Serving D S F K) : Prop where
  eff (k) : VDivR.Eff (J.ticket k).D
  rational (a) : RealCoeff.Rational (J.div a)
  covers (a : X.param.Touch) (x) : a.eval (J.div x) ≠ 0 →
    ∃ i, a.A.center ((π ≫ P.base).app a.x) ∈ (b i).canopy P.level
  lit (a : X.param.Touch) (x) (i d) : a.eval (J.div x) ≠ 0 →
    a.A.center (π.app a.x) = post r (b i) d → (s i).mask d = 1
  read (a : X.param.Touch) (ha : IsAlgClosed a.A.K) (i) (d) (hd : d ∈ (s i).good)
    (hp : a.A.center (π.app a.x) = post r (b i) d)
    (z : R.meadow S.Rung a.A.R)
    (hz : a.A.center z = Axle.spot (Axle.zero S)) (x)
    (hx : (π ≫ P.base).app a.x = (S.forget le_top).app (((g i).axle x).draw.app z)) :
    a.eval (J.div x) = ((g i).axle x).poly a.A ⟨(X.t.app a.x,z),a.hx⟩

lemma nonzero {k} (a : X.param.Touch) (h : 0 < a.eval (J.ticket k).D) :
    ∃ x, a.eval (J.div x) ≠ 0 := by
  by_contra! he
  change 0 < a.eval (J.div _ - J.div _) at h
  rw [map_sub, he, he, sub_self] at h
  exact (lt_irrefl _ h)

lemma Audit.fits {π : X.space ⟶ P.space} {r : Reading D P} {b s}
    {g : I → Serving D S F K} {J : Invoice X K} (h : J.Audit π r b s g) (k) :
    (J.ticket k).Fits π b where
  eff := h.eff k
  rational := h.rational _
  covers a ha := by
    obtain ⟨x,hx⟩ := J.nonzero a ha
    exact h.covers a x hx

end Invoice

namespace Menu
variable {D : Setting R} {D' : Setting R.duo} {F : FieldOver R.toGround}
  {f : Fan S} {w : f.Wrap} {O : Layer S} {h : (1 : ℕ∞) ≤ O.level}
  {P : Layer S.duo} {X' : Farm P} {π' : X'.space ⟶ P.space} {J : Invoice X' K}
  {b : I → Wall.Badge S R.home} {m : Menu w h K} {C : K → ℚ}
  {g : I → Serving D' S.duo F K} {s : ∀ i, Stripe (b i).twin D'} {r' : Reading D' P}

private lemma compare [NeZero P.level] (au : J.Audit π' r' (fun i => (b i).twin) s g)
    (i) (d') (hd' : d' ∈ (s i).good)
    (hs : m.Seasoned (b i) (g i) C)
    {e : S.Panel → ℚ} (he : ∀ j, (e j : ℝ) = m.factor * m.g j)
    {p} (q : Juniper w.jib m.X.farm X' m.X.map π' m.view (b i)
      p (post r' (b i).twin d')) (k) :
    q.a.eval (m.ticket k).D = q.a'.eval (J.ticket k).D ∧
      (0 < q.a.eval (m.ticket k).D →
        q.a'.eval (J.ticket k).fee - q.a.eval (m.ticket k).fee =
          C k + ∑ j, (e j : ℝ) * q.depth j) := by
  apply Juniper.compare_of_closed
  intro q' hc
  obtain ⟨z,hz,hdraw,heq⟩ := hs q' (NeZero.ne _) hc
  have read (x) := au.read q'.a' hc i d' hd' q'.through' z hz x (hdraw x)
  simp only [Invoice.ticket, Invoice.tip, tip, map_sub, read, he]
  exact heq k

lemma Prepared.survey [NeZero P.level] [Fintype K] (hm : m.Prepared b)
    (hs : ∀ i, m.Seasoned (b i) (g i) C)
    (au : J.Audit π' r' (fun i => (b i).twin) s g)
    (r : Reading D O) (k) :
    ∃ e, Survey w.jib r r' m.X.map π' m.view b (fun i => (b i).twin) s
      (m.ticket k) (J.ticket k) e (C k) := by
  choose e hn he using hm.rational
  refine ⟨e, {
    fits := hm.fits k
    fits' := au.fits k
    nonneg := hn
    plain := ?_
    plain' := Ticket.plain_horizontal _ J.w rfl
    weak := hm.weak k
    safe := hm.safe k
    lit := ?_
    compare := fun i _ d' hd' q => compare au i d' hd' (hs i) he q k }⟩
  · refine ⟨(m.factor * m.j) * f.unitSlope, Ticket.plain_billY _ m.down
      (m.factor • m.p) (fun i => (e i : ℝ)) _ ?_⟩
    rw [hm.bill k, gross, ← map_smul]
    congr 1
    simp only [Fan.Wrap.billY, smul_add, smul_sub, Finset.smul_sum, map_smul, he, mul_smul]
  · intro i d a ha hp
    obtain ⟨x,hx⟩ := J.nonzero a ha
    exact au.lit a x i d hx hp

end OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Menu
