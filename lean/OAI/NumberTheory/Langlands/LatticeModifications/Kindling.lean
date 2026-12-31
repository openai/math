module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches.Bonfire
public import OAI.NumberTheory.Langlands.LatticeModifications.TillLink
import OAI.NumberTheory.Langlands.LatticeModifications.Certify

/-!
# Kindling an elevation from paid rolls
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus

open Probe DG

lemma Valid.any_seed {I D σ ι : Type} [AddCommGroup D] [Finite σ] {M : Machine I}
    {B : Playbill M D ι} {d : σ → ℕ} {A : Abacus M D (Line ℚ d)} {s r}
    (h : A.Valid B s r (.id _)) {G : Graph} (g : G.Map B.seeds) :
    A.Valid B s r g :=
  ⟨h.toPlaced.pre g,h.calibrated⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches

open PIT Supply Emission Lab Probe

variable [Serre.Available.{0}]
  {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J} {x : Years K S} {y : Years K T}
  {p : ∀ i, Lamp (x i).bench} {q : ∀ i, Lamp (y i).bench}
  {F : Face} {a : ℚ} {m : S.Records} {n : T.Records}
  {b : x.Buttons} {c : y.Buttons} {s : ℕ → ℕ}
  {t : Torches x p} {u : Torches y q}
  {σ : Type} [Finite σ] {d : σ → ℕ}

abbrev Fairs (e : (t.scene U F a m).seed.Map (u.scene V F a n).seed)
    (A : Abacus (x.machine m) ℚ (Line ℚ d)) (B : Abacus (y.machine n) ℚ (Line ℚ d)) :=
  Roll.Faired (t.bill U F a m).reader.heart (u.bill V F a n).reader.heart
    (A.roll (t.bill U F a m)) ((B.roll (u.bill V F a n)).pre e)

variable [CanvasLaw] [CastLaw] [Test.RFLaw] [Service]

lemma lift_pair (h : t.Backed U F a m b s) (g : u.Backed V F a n c s)
    {d : (wedge F a).Ray → ℕ}
    {e : (t.scene U F a m).seed.Map (u.scene V F a n).seed}
    {A : Abacus (x.machine m) ℚ (Line ℚ d)} {B : Abacus (y.machine n) ℚ (Line ℚ d)}
    {k r}
    (v : t.Valid U F a m (fan F a) A)
    (w : B.Valid (u.bill V F a n) (Fee.stencil F (fan F a)) k e)
    (p : Fairs e A B 1 k r) (z) :
    Lift (A := t.scene U F a m) (B := u.scene V F a n) z e r := by
  have N := h.choose_spec.age.nonempty
  have P := h.choose_spec.lit.pos
  let a₁ := h.life.polished
  let a₂ := g.life.polished
  let l : TillLink (t.bill U F a m) (u.bill V F a n) e (wedge F a).cone (.id _) r :=
    ⟨_,_,_,_,fun _ => rfl,fan_covers N P,
      A,B,_,_,v,w,v.high a₁.toStocked (fan_enters N P),p⟩
  have E := Route.enters_id (wedge F a).cone
  have b₀ := l.points a₁ a₂ z z (Chart.admits _ E) le_rfl
  exact ⟨_,(Scene.Points.iff_at (a₁.valid.bench z) (a₂.valid.bench z) E).mp b₀⟩

variable [Forge.DialLaw]

lemma widen_pair {t : Narrow x} {u : ∀ i, (p i).Shade (x i).lamp}
    (h : t.Backed U F a m b s) (g : (t.wide u).Backed U F a m b s)
    (f : ∀ {σ} [Finite σ] {d : σ → ℕ} (w : σ → Fee)
      (A : Abacus (x.machine m) ℚ (Line ℚ d)),
      t.Valid U F a m w A → (t.wide u).Valid U F a m w A →
      Fairs (t := t) (u := t.wide u) (U := U) (V := U) (F := F) (a := a) (.id _) A A 1 1 1)
    (z) : widenLift F a m t z u U := by
  have l := h.choose_spec.lit
  obtain ⟨_,v,w⟩ := wide_program h g (fan_live l.unary l.pos)
  exact lift_pair h g v w (f _ _ v w) z

lemma echo_pair {t : Narrow x} {ν : V.Reindex U} (copies : Copies ν)
    (h : t.Backed U F a m b s) (g : (t.pull ν).Backed V F a (m.pull ν) (b.pull ν) s)
    (f : ∀ {σ} [Finite σ] {d : σ → ℕ} (w : σ → Fee)
      (A : Abacus (x.machine m) ℚ (Line ℚ d)),
      t.Valid U F a m w A → (t.pull ν).Valid V F a (m.pull ν) w (A.retake ν) →
      Fairs (t := t) (u := t.pull ν) (U := U) (V := V) (F := F) (a := a) (n := m.pull ν)
        ((x.reprise ν F m).seeds (head F a).eff) A (A.retake ν) 1 1 1)
    (z) : echoLift F a m t z ν := by
  have l := h.choose_spec.lit
  obtain ⟨_,v,w⟩ := copy_program copies h g (fan_live l.unary l.pos)
  exact lift_pair h g v
    (w.any_seed _) (f _ _ v w) z

end OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches
