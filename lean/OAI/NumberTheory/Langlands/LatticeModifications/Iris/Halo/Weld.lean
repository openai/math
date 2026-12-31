module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Stagecraft
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Pilot

/-!
# Stencil transmission, testing corrected sectors

`Joint` is a horizontal multiplication. Weld a (literal)
horizontal cut with a two-axis parameter cut. Do not assume this
respects zero-loss change of representatives.
-/

set_option backward.isDefEq.lazyProjDelta false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
open Filter
open scoped Ac Topology

variable {I : Type} {d : Desk I}

structure Joint (X V R : Cord d) where
  val : (X*V).Arr R

namespace Joint

section

variable {X V R : Cord d} (m : Joint X V R) (Y F : Cord d)

def passenger : Joint (X*F) V (R*F) := ⟨cast X V R F m.val⟩

def wire : (X*(V*Y)).Arr (R*Y) :=
  fun i => Annual.feed (m.val i) _

def merge (A : X.Cut) (B : V.Cut) := (X*V).send R m.val (X.rect V A B)

def weld (A : X.Cut) (P : (V*Y).Cut) : (R*Y).Cut :=
  fun i => Annual.weld (d.g i) (m.val i) (A i) (P i)

def burn [Rich R] [Rich Y] (A : X.Cut) (P : (V*Y).Cut) :=
  post _ (m.weld Y A P)

variable [Rich R] [Rich Y] (A : X.Cut) (P : (V*Y).Cut)

theorem rectangle (B C) :
    m.burn Y A (V.rect Y B C) = box (post _ (m.merge A B)) (post Y C) :=
  post_same _ (.of_forall fun i => Annual.weld_rect (d.g i) (m.val i) (A i) (B i) (C i))

theorem delay_left (t : ℝ) :
    m.burn Y (X.delay t A) P = lag t (m.burn Y A P) :=
  post_same _ (.of_forall fun i => Annual.weld_delay_left (d.g i) (m.val i) (A i) (P i) _)

theorem delay_right (t : ℝ) :
    m.burn Y A ((V*Y).delay t P) = lag t (m.burn Y A P) :=
  post_same _ (.of_forall fun i => Annual.weld_delay_right (d.g i) (m.val i) (A i) (P i) _)

theorem burn_sup (P') :
    m.burn Y A (P ⊔ P') = m.burn Y A P ⊔ m.burn Y A P' :=
  post_same _ (.of_forall fun i => Annual.weld_sup (d.g i) (m.val i) (A i) (P i) (P' i))

theorem aboard [Rich F] :
    (m.passenger F).burn Y (X.frame F A) P = curtain F (m.burn Y A P) :=
  post_same _ (.of_forall fun i => Annual.weld_cast (d.g i) (m.val i) (A i) (P i) _)

variable {A P}

theorem burn_le {A' P'} (h : ∀ᶠ i in d.U.f, A i ≤ A' i)
    (k : ∀ᶠ i in d.U.f, P i ≤ P' i) :
    m.burn Y A P ≤ m.burn Y A' P' :=
  below _ (h.mp (k.mono fun i hi hi' => Annual.weld_mono (d.g i) (m.val i) hi' hi))

theorem mono {A' P'} (h : A ≤ A') (k : P ≤ P') : m.burn Y A P ≤ m.burn Y A' P' :=
  m.burn_le Y (.of_forall h) (.of_forall k)

theorem commute [Rich F] {B} (h : B ≤ X.frame F A) :
    (m.passenger F).burn Y B P ≤ curtain F (m.burn Y A P) := by
  rw [←aboard]
  exact mono _ _ h le_rfl

theorem shot {s} (q : Sensor Y s) {Q : (V*q.D).Cut}
    (h : (V*q.D).send _ (q.pulse.plug V) Q ≤ (V*Y).frame q.E P) :
    (q.lens R).push (m.burn q.D A Q) ≤ wall q.E (m.burn Y A P) :=
  post_mono _ (fun i => Annual.weld_shot (d.g i) (m.val i) (A i) (P i) (q.val i) (Q i) (h i))

theorem convey [Rich F] (B) (P : (V*Y).Cut) (b) :
    toll ((m.passenger F).burn Y B P) (curtain F (post _ b)) =
      (R*Y*F).loss (castBox X (V*Y) (R*Y) F (m.wire Y) B P) ((R*Y).frame F b) := by
  rw [←posted, ←twist_toll R Y F, post_wall]
  have e : (m.passenger F).burn Y B P = (twist ..).push
      (post _ (castBox X (V*Y) (R*Y) F (m.wire Y) B P)) := by
    apply post_same _ (.of_forall _)
    intro i
    change Annual.weld _ (Gadget.castAlong (m.val i) _) _ _ =
      (d.c i).map (Annual.spin ..) ((d.c i).map
        (Gadget.castAlong (Annual.feed (m.val i) _) _) _)
    rw [←Palet.map_seq,Annual.spin_cast]
    rfl
  rw [e]; rfl

theorem pool [Rich F] (B P C) :
    toll ((m.passenger F).burn Y B P) (wall Y (wall F (post R C))) =
      (R*(F*Y)).loss
        ((X*F*(V*Y)).send _ (X.swim V R F Y m.val) ((X*F).rect (V*Y) B P))
        (R.frame (F*Y) C) := by
  rw [←nest_toll, ←posted]
  congr 1
  · exact post_same _ (.of_forall fun i => Annual.weld_swim (d.g i) (m.val i) (P i) _ (B i))
  · exact post_same _ (.of_forall fun i => ((d.c i).assoc_wr_wr (C i) _ _).eq)
end

end Joint

variable {Z M : Type} [GeneralizedBooleanAlgebra M] {g : Country Z M} {l : LiftSeed Z M d}

structure Play (g : Country Z M) (l : LiftSeed Z M d) where
  K : ℝ
  sun : g.Sunny K
  valid : l.Valid g K
  x : ℝ
  X : Cord d
  R : Cord d
  [wealth : Rich X]
  [stock : Rich R]
  p : Tariff Z X
  t : Tariff Z R
  r : Tariff (Z × Z) (R*l.Y)
  m : Joint X l.V R
  ready : LiftReady g l x p t r m.val

namespace Play
attribute [instance] Play.wealth Play.stock

variable (e : Play g l)
variable [Rich l.V] [Rich l.Y] [Rich l.Ym]
set_option linter.unusedSectionVars false

theorem mix {f h} (hf : Fair f) (hh : Fair h) :
    post _ (e.m.merge (e.p.pay f) (l.inc.pay h)) ≤ buy e.t (f+h) :=
  e.ready.blend hf hh

theorem fare {f h k} (hf : Fair f) (hh : Fair h) (hk : Fair k) :
    e.m.burn l.Y (e.p.pay f) (l.V.rect l.Y (l.inc.pay h) (l.sat.pay k)) ≤
      buy e.r (Tariff.toll (f + h) k) := by
  rw [Joint.rectangle,bought_toll e.ready.pair.rectangle (fair_add hf hh) hk]
  exact box_le (e.mix hf hh) le_rfl

theorem transmit {s goal P} (h : Pilot l s goal P)
    {f} (hf : Fair f) {target} (det : e.r.Detects s f target) :
    e.m.burn l.Y (e.p.pay f) P ≤ buy e.r target := by
  apply det
  intro n
  change lag (s.d n) (e.m.burn l.Y (e.p.pay f) P) ≤ buy e.r (s.test f n)
  rw [←Joint.delay_right]
  exact (e.m.burn_le _ (.of_forall fun _ => le_rfl) (h.trim n)).trans
    (e.fare hf (h.admissible.fee n) (h.admissible.sat n))

def J (F : Cord d) := e.m.passenger F

theorem sunk {f h} (hf : Fair f) (hh : Fair h)
    {D F : Cord d} [Rich D] [Rich F] {A Q}
    (ha : A ≤ e.X.frame F (e.p.pay f)) (hq : Q ≤ l.V.frame D (l.inc.pay h)) :
    (e.J F).burn D A Q ≤ wall D (wall F (buy e.t (f+h))) := by
  apply ((e.J F).mono _ le_rfl hq).trans
  apply (e.m.commute D F ha).trans
  rw [Cord.frame,Joint.rectangle,curtain_box]
  exact wall_le _ (wall_le _ (e.mix hf hh))

theorem profitably {f h} (hf : Fair f) (hp : g.paid e.x f)
    (hh : g.Shifted (l.v/2) h) {ε : ℝ} (he : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ {D F : Cord d} [Rich D] [Rich F],
      Tariff.Battery D → Tariff.Battery F →
      ∀ Q, Q ≤ l.V.frame D (l.inc.pay h) →
        toll (wall D (buy l.inc h)) (post _ Q) < d.bill δ →
        ∀ A, toll (post _ A) (wall F (buy e.p f)) ≤
          toll ((e.J F).burn D A Q) (wall D (wall F (buy e.t (f+h)))) + d.bill ε := by
  obtain ⟨δ,hδ,w⟩ := e.ready.wins hf hp hh ε he
  refine ⟨δ,hδ,?_⟩
  intro D F _ _ hd hx Q hq tiny A
  have v := w F D hx hd Q hq tiny A
  rw [←e.m.pool] at v
  exact v

theorem compatible : Compatible e.X l.Y (e.R*l.Y) :=
  e.ready.par.mono fun _ hi => by rw [hi]; rfl

end Play

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
