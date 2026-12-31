module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Route
public import OAI.NumberTheory.Langlands.Bose.Placements

/-!
# Ordinary tickets: tests and tap polytopes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Thread Bose Tensor LMS _root_.MeasureTheory Filter Real Topology

variable {R V : Type} [CommRing R] {O : Office R V}
  {I : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
  {A : Row Wires}

lemma Pass.of_reach (O : Office R V) (f : ∀ n, Sheet Space (I n → R))
    (h : ∀ n, ∃ x : ℝ, ∀ r, Stamp r (peak O.house) (f n) (f n) x) :
    Pass O (fun i => f i.n) := by
  intro ε he c hc
  choose x hx using h
  have cheap : ∀ᶠ i in omega.f,
      x i.n * exp ((O.mass * i.b) * (-ε)) ≤ c i.n := by
    refine omega_of_nb (P := fun n b => x n * exp ((O.mass*b) * (-ε)) ≤ c n)
      (Eventually.of_forall fun n => ?_)
    have e := (tendsto_exp_atBot.comp
      ((tendsto_id.const_mul_atTop O.mass_pos).atTop_mul_const_of_neg
        (neg_lt_zero.mpr he))).const_mul (x n)
    rw [mul_zero] at e
    exact e.eventually (ge_mem_nhds (hc n))
  filter_upwards [cheap] with i hi
  have e := (hx i.n (O.mass * i.b)).shift 0 (-ε)
  rw [Sheet.shift_zero, sub_zero] at e
  exact e.trans hi

namespace Ticket

variable (R) in
def proof (m : Test A) : Ticket R A where
  dn i := .mk (.single 0 (patch i.n m).wt) (fun j k => (patch i.n m).v j k)
  up i := .mk (.single 0 (-(patch i.n m).wt)) (fun j k => (patch i.n m).w j k)

lemma play_proof (m : Test A) (P : Port R) :
    (proof R m).play P = P.T.test m := by
  apply Thermal.Raw.ext <;>
    simp [proof, play, Thermal.test, Patch.dn, Patch.up, Port.burn, Function.comp_def]

lemma pt_proof [SplitAPI] (m : Test A) (P : Port R) :
    (proof R m).pt P = m.eval P.M.sys := by
  rw [pt, play_proof, Model.pt_test]

lemma stamp_proof (O : Office R V) (m : Test A) :
    Pass O (proof R m).dn ∧ Pass O (proof R m).up := by
  constructor
  · refine Pass.of_reach O (fun n => .mk (.single 0 ((patch n m).wt))
       (fun j k => (patch n m).v j k)) (fun n => ?_)
    let := Fintype.ofFinite (patch n m).idx
    exact ⟨_, fun _ => Stamp.diagonal _ _ (fun _ => apply_nonneg ..)⟩
  · refine Pass.of_reach O (fun n => .mk (.single 0 (-(patch n m).wt))
       (fun j k => (patch n m).w j k)) (fun n => ?_)
    let := Fintype.ofFinite (patch n m).idx
    exact ⟨_, fun _ => Stamp.diagonal _ _ (fun _ => apply_nonneg ..)⟩

variable (R) in
def plate (A : Row Wires) (B : Body) : Ticket R A where
  dn i := (labels B.base id).shift (-(B.width * logCard (A.Raw i.n) / 2))
  up i := (labels B.base id).shift (-(B.width * logCard (A.Raw i.n) / 2))

lemma play_plate (A) (B) (P : Port R) : (plate R A B).play P = P.T.polygon A B := by
  apply Thermal.Raw.ext <;>
    · funext i j
      rw [plate, play]
      simp only [Port.burn_shift]
      rw [Thermal.polygon, Thermal.Raw.pair]
      exact congrArg (Sheet.shift · _) (map_labels _ _ (P.cast j) id)

lemma pt_plate (A) (B) (P : Port R) : (plate R A B).pt P = P.M.poly A B := by
  rw [pt, play_plate]
  rfl

end Ticket

lemma Stamp.labels {E J K : Type} [Finite J] [Nonempty J] [Finite K]
    {m : RingSeminorm R} (hm : m 1 ≤ 1) (r : ℝ) (s : Finset E) (f : J → K) :
    Stamp r (peak m) (labels s f) (labels s f) ((Nat.card K : ℝ) ^ s.card) := by
  rw [← Finset.prod_const, Bose.labels]
  exact Stamp.prod (le_trans (peak_one m).le hm) (fun _ _ => Stamp.label hm ..)

lemma Ticket.stamp_plate (O : Office R V) (A) (B) : Pass O (plate R A B).up := by
  refine Pass.of_reach O (fun n => (labels B.base id).shift
    (-(B.width * logCard (A.Raw n) / 2))) (fun n => ?_)
  exact ⟨_, fun r => (Stamp.labels O.one r _ _).move _⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
