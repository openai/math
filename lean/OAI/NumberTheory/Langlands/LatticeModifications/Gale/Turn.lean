module

public import OAI.NumberTheory.Langlands.LatticeModifications.Updraft
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Canopy.Canopy

/-!
# Changing marking on the whole forecast
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {X : Sheet p} {P r : ℝ} {N : ℕ}
  {y : ℕ → S.QuakeShape} {v : Venue l y} {Z : Finset ℕ}

namespace Camp

variable (j : Z → l.J) {c : Camp v Z}

abbrev turn (c : Camp v Z) : Camp v Z where
  D := c.D
  pose d := (c.pose d).remark j
  canopy k s := (c.canopy k s).turn (j k)

lemma turn_volt (d : c.D) : (c.turn j).volt d = c.volt d := by
  funext k s
  exact congrFun (Canopy.turn_volt (c := c.canopy k s) (j k)) d

lemma Good.turn (h : c.Good P N) : (c.turn j).Good P N :=
  fun _ _ => (h _ _).turn _

lemma Accent.turn {f ξ} (h : c.Accent X P r N f ξ) : (c.turn j).Accent X P r N f ξ where
  slot k s := (h.slot k s).turn _
  offset := h.offset
  label z z' := by
    let := l.action
    funext k
    exact congrArg (MulOpposite.op (j k)⁻¹ • ·) (congrFun (h.label z z') k)

end Camp

namespace Forecast

variable {rain : v.Pose Z → ℝ} {allowed : Set (v.Pose Z)}
  {w : Arrays S Z} {n n₀ : ℕ} {a : v.Pose Z} {H ε : ℝ}
  (f : Forecast v Z rain allowed w H P ε N)
  (cl : ClimateAt rain allowed ε n n₀ a)
  (j : Z → l.J)

def turn : Forecast v Z rain allowed w H P ε N where
  u c := f.u (c.turn j)
  estimate {c} hc {d} hd := by
    have h := f.estimate (d := d) (hc.turn j) (cl.remark hd j)
    rw [Camp.turn_volt] at h
    simpa only [Camp.turn, cl.invariant] using h
  compare {c c'} hc hc' {d d'} hd he := by
    have h := f.compare (d := d) (d' := d') (hc.turn j) (hc'.turn j) (cl.remark hd j)
      (congrArg (fun x => Venue.Pose.remark x j) he)
    rwa [Camp.turn_volt, Camp.turn_volt] at h
  arc hc X _ hr _ _ ha hf :=
    f.arc (hc.turn j) X hr (ha.turn j) (fun z => cl.remark (hf z) j)

lemma turn_bar (c : Camp v Z) (d : c.D) :
    (f.turn cl j).bar c d = f.bar (c.turn j) d := by
  unfold bar
  rw [Camp.turn_volt]
  rfl

end Forecast
end OAI.NumberTheory.Langlands.LatticeModifications.Gale
