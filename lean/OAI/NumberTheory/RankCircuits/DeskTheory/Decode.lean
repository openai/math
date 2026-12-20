module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Lab

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config
open Flow (Ports Test Read)

variable {P : Ports} {α β : Type}

@[elab_as_elim] lemma test_cases (R : Test P α → Prop)
    (zero : R 0)
    (add : ∀ t u, R t → R u → R (t+u))
    (exact : ∀ (d : ℝ) {A : Type} (f : α → A), R (.exact d f))
    (probe : ∀ d l f, R (.probe d l f)) (t) : R t := by
  induction t using Test.induction with
  | zero => exact zero
  | step r t ih =>
    apply add _ _ _ ih
    rcases r with ⟨d,_|l,f⟩
    · exact exact d f
    · exact probe d l f

lemma test_contains {t : Test P α} {r} (hr : r ∈ t) : ∃ u, t = {r} + u := by
  obtain ⟨u,h⟩ := Multiset.exists_cons_of_mem (show _ ∈ t.reads from hr)
  exact ⟨u,h.trans (Multiset.singleton_add ..).symm⟩

def foldTest {M : Type*} [AddCommMonoid M] (F : Read P α → M) :
    Test P α →+ M where
  toFun t := (t.reads.map F).sum
  map_zero' := rfl
  map_add' t u := by
    rw [show (t+u).reads = t.reads + u.reads from rfl,
      Multiset.map_add, Multiset.sum_add]

lemma fold_single {M : Type*} [AddCommMonoid M] (F : Read P α → M) (r) :
    foldTest F {r} = F r := Multiset.sum_singleton _

/-- Probe queries. -/
def tape : Test P α →+ Tape P α :=
  foldTest fun
    | ⟨_,.exact _,_⟩ => 0
    | ⟨d,.probe l,f⟩ => Tape.read d l f

variable (S : Scene) (K : Type) [Field K]

/-- Exact records. -/
def manifest : Test P α →+ Config S K α :=
  foldTest fun
    | ⟨d,.exact _,f⟩ => send d f
    | ⟨_,.probe _,_⟩ => 0

@[simp] lemma tape_exact (d : ℝ) (f : α → β) : tape (P := P) (.exact d f) = 0 := by
  rw [tape, Test.exact, fold_single]; rfl

@[simp] lemma tape_probe (d l) (f : α → P.Val l) :
    tape (.probe d l f) = Tape.read d l f := by
  rw [tape, Test.probe, fold_single]; rfl

@[simp] lemma manifest_exact (d : ℝ) (f : α → β) :
    manifest S K (P := P) (.exact d f) = send d f := by
  rw [manifest, Test.exact, fold_single]; rfl

@[simp] lemma manifest_probe (d l) (f : α → P.Val l) :
    manifest S K (.probe d l f) = 0 := by
  rw [manifest, Test.probe, fold_single]; rfl

lemma good_manifest (t : Test P α) : (manifest S K t).Good := by
  induction t using test_cases <;> simp [*]

lemma tape_pull (t : Test P α) (f : β → α) :
    tape (t.pull f) = Tape.pull f (tape t) := by
  induction t using test_cases <;> simp [*, Tape.pull_read]

lemma manifest_pull (t : Test P α) (f : β → α) :
    manifest S K (t.pull f) = pull f (manifest S K t) := by
  induction t using test_cases <;> simp [*]

lemma tape_contains {t : Test P α} {d l f} (h : Read.probe d l f ∈ t) :
    (⟨d,l,f⟩ : Query P α) ∈ tape t := by
  obtain ⟨u,e⟩ := test_contains h
  rw [show t = Test.probe d l f + u from e, map_add, tape_probe]
  simp [Tape.read]

lemma manifest_holds {t : Test P α} {d} {f : α → β} (h : Read.exact d f ∈ t) :
    (manifest S K t).Holds (S.core d) f := by
  obtain ⟨u,e⟩ := test_contains h
  rw [show t = Test.exact d f + u from e, map_add, manifest_exact]
  exact holds_record.add

lemma plain_tape (t : Exact α) : tape t = 0 := by
  induction t using test_cases with
  | probe _ l => exact l.elim
  | _ => simp [*]

lemma widen_tape (t : Exact α) : tape (P := P) (widen t) = 0 := by
  induction t using test_cases with
  | probe _ l => exact l.elim
  | _ => simp [*]

lemma widen_manifest (t : Exact α) :
    manifest S K (P := P) (widen t) = manifest S K t := by
  induction t using test_cases with
  | probe _ l => exact l.elim
  | _ => simp [*]

lemma manifest_scale (t : Test P α) {r : ℝ} (hr : 0 ≤ r) :
    manifest S K (t.retime (r * ·)) = scale r (manifest S K t) := by
  induction t using test_cases with
  | exact =>
    rw [Test.exact_retime, manifest_exact, manifest_exact, scale_send hr]
  | _ => simp [*]

lemma manifest_shift (t : Test P α) (r : ℝ) :
    manifest S K (t.shift r) = shift r (manifest S K t) := by
  induction t using test_cases <;> simp [*]

lemma tape_mix (t : Test P α) (s a b : ℝ) :
    Tape.Mix s (tape (t.shift a)) (tape (t.shift b)) (tape (t.shift ((1-s)*a+s*b))) := by
  induction t using test_cases with
  | probe d l f =>
    simp only [Test.probe_shift,tape_probe]
    rw [show d + ((1-s)*a+s*b) = (1-s)*(d+a)+s*(d+b) by ring]
    exact .read ..
  | add _ _ x y => simpa using x.add y
  | _ => simp [Tape.Mix.refl]

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
