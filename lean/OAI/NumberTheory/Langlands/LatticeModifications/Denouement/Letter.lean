module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Gangway
public import OAI.NumberTheory.Langlands.LatticeModifications.Thrust
public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Turnbill
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Leg
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Valid.Issue
import OAI.NumberTheory.Langlands.LatticeModifications.PaymentBudget
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Read

/-!
# A letter from a kiosk

Records ray availability, stamps and wages for a paid booth of the indicated berth,
with explicit display look. For the Window calibration of maker payments.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Denouement

open _root_.CategoryTheory DG Collapse Lab PIT Wall Chord Teller

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

variable {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {P : Counter S σ} {M : Machine I}
    {b : Berth M D P} {n : ℕ}

variable (b)

abbrev look (a : b.feasible) (m) :
    (b.scene.sec m).C ⟶ (b.till a).home.C :=
  b.B.studio.look b.mint P.footing.cone m

abbrev charge (a : b.feasible) (m) (s : P.dir.desk.Script) :=
  (look b a m).collect 1 ((b.till a).register.pay s)

structure Letter (n : ℕ) (a : b.feasible) (m : Seal.Mode) : Prop where
  on_ : b.On n
  ready : b.scene.Ready
  tiny : b.scene.Tiny m
  bench : (b.scene.sec m).P.Bench n
  valid : (b.till a).Valid n
  flat (k : ℕ) (X) : Nonempty (X ≅ ((b.till a).mark (k • P.dir.desk.top)).obj X)
  top : ∃ k : ℕ, 0 < k ∧ ∀ X, ((b.till a).mark (k • P.dir.desk.top)).arrow X = 0
  leg : (b.scene.sec m).Leg (b.till a).home P.footing.cone (.id _) (.id _) (look b a m) 1
  gen : Nonempty ((b.scene.gen m).post (look b a m).h ≅ b.seed)
  thrust (d : P.E) : ∃ x,
    b.B.Thrust P.footing.cone m (turnbill b.bill on_.bond.accord.eff d) (P.desk.v d) x ∧
    x.BacksMap ((b.till a).mark d) (look b a m)

class LetterLaw : Prop where
  write {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {P : Counter S σ} {M : Machine I}
    {b : Berth M D P} {n} {a : b.feasible} {m} :
    b.On n → b.Paid → Letter b n a m

namespace Letter
variable {b}
variable {a : b.feasible} {m : Seal.Mode} (h : Letter b n a m)
include h

lemma license : (b.scene.sec m).License (orthant σ) P.dir.old :=
  (Venue.staffed h.bench).license P.safe_footing

variable {s : P.dir.desk.Script}

lemma through (e : P.dir.Eligible s) :
    (b.scene.sec m).Through (P.dir.old (orthant σ).base) (charge b a m s) :=
  (h.leg.restrict P.safe_footing).through (h.valid.register.through_old e)

/-- The kiosk wage pays the same on the bare scene as reading the passbook. -/
theorem tender [BookLaw] [Price.InitialAPI] [SealLaw] {A : Scene (orthant σ)} {m' k}
    {i : A.seed.Map b.scene.seed}
    (r : A.Ready) (t : (b.passbook A i).Valid m' k)
    (e : P.dir.Eligible s) :
    A.Tender m' (b.scene.sec m) P.dir.old ((b.scene.gen m).pre i)
      (charge b a m s) ((b.passbook A i).issue m' s) := by
  rw [b.passbook_eq A i a] at t ⊢
  apply (r.tender_leg h.license t.license (h.leg.restrict P.safe_footing)
    (h.valid.register.through_old e)).mpr
  exact (t.tender s).of_iso (Graph.Rep.isoPre h.gen.some.symm i)

lemma licensed : (b.till a).home.License P.footing.cone (.id _) :=
  (Venue.staffed h.valid.bench).license
    (Route.Enters.of_maps (fun _ e => h.on_.bond.healthy.tube_footing e)).toSafe

lemma formula (e : P.dir.desk.Sound s) {d B} (f : P.dir.desk.Formula s [d] B)
    (X) (u : (b.till a).sp d ((look b a m).obj X)) :
    charge b a m s X = Venue.symbol B ((b.scene.sec m).P.χ X) := by
  rw [charge,DMap.collect_apply,inv_one,one_smul,Register.pay,
    h.valid.register.laws.formula e (h.valid.register.reads e) f
      (by simp) _ ⟨u,trivial⟩]
  have t := h.leg.writer (Venue.staffed h.bench) h.licensed (Venue.symbol B) X
  rw [Venue.promote_id,one_smul] at t
  exact t

end Letter

end OAI.NumberTheory.Langlands.LatticeModifications.Denouement
