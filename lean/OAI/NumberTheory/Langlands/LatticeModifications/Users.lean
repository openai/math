module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Tray

/-!
# Tray users

A tray on a finite set of coast representatives can issue basins
at any translate of those representatives.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Coast

variable {R : Roster} {S : Shape R} (x : S.Coast)

lemma traj_one : x.traj 1 = x :=
  funext fun _ => R.toGround.traj_one _

lemma traj_mul (a b) : x.traj (a*b) = (x.traj b).traj a :=
  funext fun _ => R.toGround.traj_mul ..

lemma Apart.symm {x y : S.Coast} (h : x.Apart y) : y.Apart x := by
  rintro j rfl
  exact h j⁻¹ (by rw [← traj_mul,inv_mul_cancel,traj_one])

def Calls (x : S.Coast) (A : Finset S.Coast) := ∃ j, x.traj j ∈ A

open Classical in
def call (x : S.Coast) (A : Finset S.Coast) :=
  if h : x.Calls A then h.choose else (1 : R.JAll)

lemma Calls.call_mem {x : S.Coast} {A} (h : x.Calls A) : x.traj (x.call A) ∈ A := by
  rw [call,dite_eq_left h]
  exact h.choose_spec


lemma exists_reps (f : Finset S.Coast) :
    ∃ A : Finset S.Coast, x ∈ A ∧ (A : Set S.Coast).Pairwise Apart ∧
      ∀ y ∈ f, y.Calls A := by
  classical
  induction f using Finset.induction_on with
  | empty => exact ⟨{x},by simp⟩
  | insert y f _ ih =>
    obtain ⟨A,hx,sp,c⟩ := ih
    by_cases hy : y.Calls A
    · exact ⟨A,hx,sp,by simpa using And.intro hy c⟩
    refine ⟨insert y A, Finset.mem_insert_of_mem hx, ?_, ?_⟩
    · have a z (hz : z ∈ A) : y.Apart z := fun j e => hy ⟨j,e.symm ▸ hz⟩
      rw [Finset.coe_insert]
      rintro z (rfl | hz) w (rfl | hw) ne
      exacts [(ne rfl).elim,a _ hw,(a _ hz).symm,sp hz hw ne]
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨1,by simp [traj_one]⟩
      · obtain ⟨j,hj⟩ := c z hz
        exact ⟨j,Finset.mem_insert_of_mem hj⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Coast

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Basin
open MulOpposite

variable {R : Roster} {F : FieldOver R.toGround}
  {D : Setting R} {S : Shape R} {C : Scene S F} {b : Basin D S}

/-- Rotate a hit to a receiving basin. -/
lemma Hit.transfer {x : C.Strings} {z s} (h : b.Hit x z s)
    (j : R.JAll) (U : Set D.D) (hf : b.U ⊆ (op j⁻¹ • ·) ⁻¹' U) :
    Basin.Hit { b with y := b.y.traj j, U := U } x z s := by
  obtain ⟨k,lab,n⟩ := h
  refine ⟨k*j⁻¹,?_,?_⟩
  · have := hf lab
    rw [Set.mem_preimage,← mul_smul,← op_mul] at this
    exact this
  · dsimp only
    rw [Shape.Coast.radio_traj,mul_inv_rev,inv_inv,mul_smul]
    exact ⟨fun a l => (n.lat a l).smul (.refl ..),n.aux⟩
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Basin


namespace OAI.NumberTheory.Langlands.LatticeModifications.Drift.Tray
open FieldSetup Wall MulOpposite

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {B : Shape (l.roster Unit)}
  (r : Tray l B) (A : Finset B.Coast) (y : B.Coast)


def users : Set (l.setting Unit).D :=
  letI := (l.setting Unit).action
  (op (y.call A)⁻¹ • ·) ⁻¹' r.labels (y.traj (y.call A))

variable [HaveLocale]

lemma users_large :
    letI := (l.setting Unit).action
    r.users A y ∈ (l.setting Unit).plaques.large :=
  letI := (l.setting Unit).action
  (l.setting Unit).plaques.trans (r.labels_large (y.traj (y.call A))) (y.call A)⁻¹

lemma users_loss :
    letI := (l.setting Unit).action
    (l.setting Unit).plaques.μ (r.users A y)ᶜ = r.loss (y.traj (y.call A)) :=
  letI := (l.setting Unit).action
  (l.setting Unit).plaques.invariant ((l.setting Unit).plaques.alg.compl_mem (r.labels_large (y.traj (y.call A)))) (y.call A)⁻¹

omit [HaveLocale] in
private lemma fixed_shift {J D : Type} [Group J] [MulAction Jᵐᵒᵖ D]
    {G H : Subgroup J} {U : Set D} (h : Plaques.Fixed G U) (j : J)
    (map : ∀ k ∈ H, j * k * j⁻¹ ∈ G) :
    Plaques.Fixed H ((op j⁻¹ • ·) ⁻¹' U) := by
  intro k hk
  ext x
  simpa only [Set.mem_preimage,← mul_smul,← op_mul, ← mul_assoc,inv_mul_cancel,one_mul] using
    Set.ext_iff.mp (h _ (map k hk)) (op j⁻¹ • x)

lemma users_fixed :
    letI := (l.setting Unit).action
    Plaques.Fixed y.stab (r.users A y) := by
  let := (l.setting Unit).action
  unfold users
  let j := y.call A
  refine fixed_shift (r.fixed (y.traj j)) j (fun k hk => ?_)
  rw [Shape.Coast.mem_stab, ← Shape.Coast.traj_mul, inv_mul_cancel_right,
    Shape.Coast.traj_mul,(y.mem_stab _).mp hk]

lemma thaw_users {C : Scene B l.field} (b : Basin (l.setting Unit) B)
    (hf : b.U ⊆ r.users A b.y)
    {x : C.Strings} {z s} (h : b.Hit x z s) :
    ∃ i, r.root i = b.y.traj (b.y.call A) ∧
    ∃ w : l.Window, w.1 = 1 ∧ l.view (z ()) w ∈ (r.foot i).trace ∧
      Tags.String.LinkBox ((s • b.w) ())
        (l.field.shift _ w.2.1⁻¹ (x ())) (radio (r.root i)) := by
  obtain ⟨i,e,a⟩ := r.thaw_hit _ (by rfl)
    (h.transfer (b.y.call A) (r.labels (b.y.traj (b.y.call A))) hf)
  refine ⟨i,e,?_⟩
  rw [e]
  exact a

end OAI.NumberTheory.Langlands.LatticeModifications.Drift.Tray
