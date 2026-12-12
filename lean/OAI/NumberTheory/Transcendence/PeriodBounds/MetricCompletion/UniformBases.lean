module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.WireSystem
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PageGate
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.PrimePowers
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.PermutationIdentities
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic

/-!
# Uniform bases: reels on pages

A color for a list of registers specifies compatible bases in each Dome.
Example here: `cool`, origins; register `fresh`. More: GHZ for old pages.

Uses also the strategy with gate macros in OAI.NumberTheory.Transcendence.Schanuel.D.Ancient.Bits.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Reel

lemma reflect_invG {R : Type*} [GateSystem R] [Coherent R] {A B : R} {f g : A ⇝ B}
    (h : invG f = invG g) : f = g := by
  simpa only [invG_invG] using congrArg invG h

/-- Generalizes D.Base unit subsingleton. -/
lemma eq_at_unit {R : Type*} [GateSystem R] [Coherent R] {X : R → Type*} [Wires X]
    [∀ A, MetricSpace (X A)] [IsometricGates X] [Nice X] (x y : X unitR) : x = y := by
  have g : (swapG (A := (unitR : R)) (B := unitR)) = idG := by circuit
  have h := sq_pack x y y x
  have s := run_swap x y
  rw [g, run_id] at s
  rw [s, dist_self, dist_comm y x] at h
  apply dist_eq_zero.mp
  nlinarith

namespace Reel

variable {R : Type 1} [GateSystem R] [Coherent R]
variable {A B : Reel R}

def Strict (g : A ⇝ B) := ∀ n, Square (g.g n) (g.g (n+1))

def strict (g : ∀ n, A.obj n ⇝ B.obj n) (h : ∀ n, Square (g n) (g (n+1))) :
    A ⇝ B :=
  ⟨g, Eventually.of_forall h⟩

lemma strict_ok {g : ∀ n, A.obj n ⇝ B.obj n} {h : ∀ n, Square (g n) (g (n+1))} :
    Strict (strict g h) :=
  h

end Reel

section Origins
variable {ι : Type} [OperatorBounds] [Stabilize.{1,1}] (C : PriceSystem ι)
    (S : Mask (Safe C.mood)) {X Y : Safe C.mood}

/-- Permutation case of DisplacementTheory, in AuxiliaryCompletion. -/
lemma AuxiliaryCompletion.perm_origin (e : ∀ i, X i ≃ Y i) :
    run (AdmissibleGate.perm e) (AuxiliaryCompletion.o C S X) = AuxiliaryCompletion.o C S Y := by
  unfold o
  rw [← put_run]
  apply congrArg
  apply Zone.ext
  rw [Hall.val_run]
  exact (DisplacementTheory.ok C).fixes (AdmissibleGate.twist (AdmissibleGate.perm e))
    (.of_on (.of_forall fun _ => .perm _)) (.of_on (.of_forall fun _ => .perm _))

lemma Dome.perm_origin (e : ∀ i, X i ≃ Y i) :
    run (AdmissibleGate.perm e) (Dome.o C S X) = Dome.o C S Y :=
  CoreState.val_injective (AuxiliaryCompletion.perm_origin C S e)
end Origins

namespace ThermalInput

variable [OperatorBounds] [Stabilize.{1,1}] [Digit] (F : ThermalInput) [F.Policy]
open scoped Alphabet

/-- Reference choice on a range of registers (containing the neat ones). -/
structure ReferenceChoice where
  Mask : Mask (Safe F.C.mood)
  leBin : Mask ≤ F.Bin
  neat {A : Safe F.C.mood} (h : A.Neat) : Mask.ok A
  value (A : Safe F.C.mood) (j : F.J) : Dome F.C F.Bin A
  pack {A B} (ha : Mask.ok A) (hb : Mask.ok B) (j : F.J) :
    value A j ⊠ value B j = value (A ◇ B) j
  perm {A B} (ha : Mask.ok A) (hb : Mask.ok B) (e : ∀ i, A i ≃ B i) (j : F.J) :
    run (AdmissibleGate.perm e) (value A j) = value B j

namespace ReferenceChoice

variable {F} (H : F.ReferenceChoice)

abbrev Allows (X : Type) [Finite X] [Nonempty X] :=
  ∀ n, H.Mask.ok (F.page n X)

lemma alpha (X : Type) [Alphabet X] : H.Allows X :=
  fun n => H.neat ((F.sites n).neat_row X)

/-- Any register in the mask yields a single stage. -/
abbrev reg (A : Safe F.C.mood) (ha : H.Mask.ok A) : F.sea.Reg where
  obj _ := ⟨A,H.leBin ha⟩
  o j := H.value A j

/-- Reel on a page. -/
abbrev layer (X : Type) [Finite X] [Nonempty X] (h : H.Allows X) :
    Reel F.sea.Reg where
  obj n := H.reg _ (h n)
  birth := 0
  next {n} _ := .exactly (fun _ => F.nextG n X) (fun j => by
    change run (F.nextG n X) (H.value _ j ⊠ H.value _ j) = _
    rw [H.pack (h n) (h n)]
    exact H.perm (H.Mask.pair (h n) (h n)) (h _) _ _)

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

abbrev map (x : H.Allows X) (y : H.Allows Y) (e : X ≃ Y) :
    H.layer X x ⇝ H.layer Y y :=
  strict (fun n => .exactly (fun _ => F.mapG n e) (fun j => H.perm (x n) (y n) _ j))
    (by intro n _ _; apply reflect_invG; sea_gate j; intros; rfl)

lemma map_strict {x : H.Allows X} {y : H.Allows Y} {e : X ≃ Y} :
    Strict (H.map x y e) :=
  strict_ok

abbrev zip (x : H.Allows X) (y : H.Allows Y) (z : H.Allows (X × Y)) :
    H.layer X x ◇ H.layer Y y ⇝ H.layer (X × Y) z :=
  strict (fun n => .exactly (fun _ => F.zipG n X Y) (fun j => by
    change run (F.zipG n X Y) (H.value _ j ⊠ H.value _ j) = _
    rw [H.pack (x n) (y n)]
    exact H.perm (H.Mask.pair (x _) (y _)) (z _) _ j))
    (by intro n _ _; apply reflect_invG; sea_gate j; intros; rfl)

lemma zip_strict {x : H.Allows X} {y : H.Allows Y} {z : H.Allows (X × Y)} :
    Strict (H.zip x y z) :=
  strict_ok

abbrev nil : unitR ⇝ H.layer Unit (H.alpha Unit) :=
  strict (fun n => .exactly
    (fun _ => AdmissibleGate.perm (X := (unitR : Safe _)) (Y := F.page n Unit) (rowNil _))
    (fun j => by
      have h := H.perm H.Mask.unit (H.alpha Unit n) (rowNil _) j
      rw [eq_at_unit (H.value unitR j) vac] at h
      exact h))
    (by intro n _ _; apply reflect_invG; sea_gate j; intros; rfl)

/-- View on alphabets. -/
abbrev wrap : Wrap (Reel F.sea.Reg) where
  obj X _ := H.layer X (H.alpha X)
  map e := H.map (H.alpha _) (H.alpha _) e
  zip X Y _ _ := H.zip (H.alpha X) (H.alpha Y) (H.alpha _)
  nil := H.nil
  map_id _ _ := by sea_gate (n,j); intros; rfl
  map_symm _ := by sea_gate (n,j); intros; rfl
  map_trans _ _ := by sea_gate (n,j); intros; rfl
  map_par _ _ := by sea_gate (n,j); intros; rfl
  map_swap _ _ _ _ := by sea_gate (n,j); intros; rfl
  map_assoc _ _ _ _ _ _ := by sea_gate (n,j); intros; rfl
  map_left _ _ := by sea_gate (n,j); intros; rfl
  map_right _ _ := by sea_gate (n,j); intros; rfl
  map_shuttle _ _ _ _ := by sea_gate (n,j); intros; rfl

end ReferenceChoice
section Paint
variable {F} {A B : Reel F.sea.Reg}
variable {m : ℕ} {x y : ∀ j, Dome F.C F.Bin ((A.obj m).obj j).val} {p q : F.room A}

lemma Paint.eq (h : F.Paint m x p) (k : F.Paint m y q)
    (e : ∀ᶠ j in (F.u : Filter F.J), x j = y j) : p = q :=
  (h.congr e).unique k

lemma Paint.act (h : F.Paint m x p) {g : A ⇝ B} (s : Strict g) (b : B.birth ≤ m) :
    F.Paint m (fun j => Wiring.run (F.hatch (g.g m) j) (x j)) (Wiring.run g p) :=
  h.run _ b (fun n _ => s n)

lemma paint_through_zero (z : A.birth = 0)
    (u : ∀ n j, Dome F.C F.Bin ((A.obj n).obj j).val)
    (C : ℝ) (h : ∀ᶠ j in (F.u : Filter F.J), dist (u 0 j) ((A.obj 0).o j) ≤ C)
    (step : ∀ n, ∀ᶠ j in (F.u : Filter F.J),
      run (F.hatch (A.next (n := n) (by simp [z])) j) (u n j ⊠ u n j) = u (n+1) j) :
    ∃ p : F.room A, ∀ n, F.Paint n (u n) p := by
  obtain ⟨p,t⟩ := paint_exists z.le C h
  refine ⟨p,fun n => ?_⟩
  induction n with
  | zero => exact t
  | succ n ih => exact (ih.tick (by simp [z])).congr (step n)
end Paint

/-! ## Fresh registers -/

abbrev cool : F.ReferenceChoice where
  Mask := F.Bin
  leBin := fun _ => id
  neat := F.ok
  value X _ := Dome.o _ _ X
  pack _ _ _ := Dome.o_pair.symm
  perm _ _ e _ := Dome.perm_origin _ _ e

class Admit (X : Type) [Finite X] [Nonempty X] : Prop where
  ok (n : ℕ) : F.Bin.ok (F.page n X)

instance (X : Type) [Alphabet X] : F.Admit X :=
  ⟨fun n => F.page_ok n X⟩

omit [OperatorBounds] [Stabilize.{1,1}] in
lemma admit_two (X : Type) [Finite X] [Nonempty X] (a : @Alphabet Mask.baseTwo X) :
    F.Admit X :=
  ⟨fun n => Policy.two (@Sites.neat_row _ _ Mask.baseTwo (F.sites n) X a)⟩

abbrev fresh (X : Type) [Finite X] [Nonempty X] [F.Admit X] : Reel F.sea.Reg :=
  F.cool.layer X Admit.ok

abbrev freshZip (X Y : Type) [Finite X] [Nonempty X] [F.Admit X]
    [Finite Y] [Nonempty Y] [F.Admit Y] [F.Admit (X × Y)] :
    F.fresh X ◇ F.fresh Y ⇝ F.fresh (X × Y) :=
  F.cool.zip Admit.ok Admit.ok Admit.ok

variable {X Y : Type} [Finite X] [Nonempty X] [F.Admit X] [Finite Y] [Nonempty Y] [F.Admit Y]

abbrev freshMap (e : X ≃ Y) : F.fresh X ⇝ F.fresh Y :=
  F.cool.map Admit.ok Admit.ok e

variable (X) in
lemma exists_freshO :
    ∃ p : F.room (F.fresh X), ∀ n, F.Paint n (fun _ => Dome.o _ _ (F.page n X)) p :=
  paint_through_zero rfl _ 0
    (.of_forall fun _ => (dist_self _).le)
    (fun n => .of_forall fun _ => by
      change run (F.nextG n X) (Dome.o _ _ _ ⊠ Dome.o _ _ _) = _
      rw [← Dome.o_pair]
      exact Dome.perm_origin _ _ _)

variable (X) in
def freshO : F.room (F.fresh X) :=
  (F.exists_freshO X).choose

lemma paint_freshO (n : ℕ) :
    F.Paint n (fun _ => Dome.o _ _ (F.page n X)) (F.freshO X) :=
  (F.exists_freshO X).choose_spec n

variable (X Y) in
lemma freshO_zip [F.Admit (X × Y)] :
    run (F.freshZip X Y) (F.freshO X ⊠ F.freshO Y) = F.freshO (X × Y) := by
  have p := (F.paint_freshO (X := X) 0).pack (F.paint_freshO (X := Y) 0)
  refine (p.act (g := F.freshZip X Y) strict_ok le_rfl).eq (F.paint_freshO 0) ?_
  refine .of_forall fun _ => ?_
  rw [← Dome.o_pair]
  exact Dome.perm_origin _ _ _

lemma freshO_map (e : X ≃ Y) :
    run (F.freshMap e) (F.freshO X) = F.freshO Y :=
  ((F.paint_freshO 0).act (g := F.freshMap e) strict_ok le_rfl).eq (F.paint_freshO 0)
    (.of_forall fun _ => Dome.perm_origin _ _ _)

end ThermalInput

end OAI.NumberTheory.Transcendence.PeriodBounds
