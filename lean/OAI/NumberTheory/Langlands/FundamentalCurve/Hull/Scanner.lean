module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Foil
public import OAI.NumberTheory.Langlands.ED.Code.Vector
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Interface to sampling on either side of the reactor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull

open Spindle ED ED.Code ED.Torsion
open scoped Ac

/-- A request for a sample on one stripe. `a` is a choice of origin
(only used post); `u` is the external twist. -/
structure Query (d J : Type) where
  p : d → ℤ
  a : d → P
  degree : ℤ
  u : P
  pt : J → P

variable {d J : Type}

/-- Effective degree including the label tilt. -/
def Query.actual [Fintype d] (q : Query d J) (T : Matrix d d ℤ) : ℤ :=
  q.degree + deg T q.p

structure Query.Good [Fintype d] [Fintype J]
    (q : Query d J) (T : Matrix d d ℤ) : Prop where
  ne : q.p ≠ 0
  inj : Function.Injective (red ∘ q.pt)
  pos : 0 < q.actual T
  lt : q.actual T < Fintype.card J

variable {G D : Ac.{0}} [Abel G] [Abel D]

/-- Samples for arbitrary requests. -/
abbrev Scanner (d : Type) (X : G) :=
  (J : Type) → [Fintype J] → Query d J → Sb ((Col.num J).eval X)

/-- Compatibility of scanners via a functor and a map of base objects. -/
def CopiesThrough [Fintype d] (T : Matrix d d ℤ)
    {X : G} {Y : D} (F : AF G D) (e : Mor (F X) Y)
    (r : Scanner d X) (s : Scanner d Y) : Prop :=
  ∀ (J : Type) [Fintype J] (q : Query d J), q.Good T →
    (encol F e _).push (F.sub (r J q)) = s J q

variable {Λ : Type} {X : Λ → G} {Y : D}

/-- Assemble local scanners. -/
def combine (f : Assembly X Y) (r : ∀ l, Scanner d (X l)) : Scanner d Y :=
  fun J _ q ↦ f (Col.num J) fun l ↦ r l J q

variable {I : Type} {C : Ac.{0}} [Abel C] {A : I → C} [Fintype d]

/-- Matching of samples under landing in post columns. -/
def Matching (T : Λ → Matrix d d ℤ)
    (land : (c : Col) → (∀ i, Sb (c.eval (A i))) → Sb (c.eval Y))
    (r : ∀ i, Scanner d (A i)) (s : Scanner d Y) : Prop :=
  ∀ (J : Type) [Fintype J] (q : Query d J), q.Good 0 → (∀ l, q.Good (T l)) →
    land (Col.num J) (fun i ↦ r i J q) = s J q

omit [Abel G] [Abel D] in
lemma encol_seq {X : G} {Z : D} (F : AF G D) (e : Mor (F X) Y) (g : Mor Y Z) (c : Col) :
    encol F (e ≫ₐ g) c = encol F e c ≫ₐ (c.pack Y).map (c.pack Z) g :=
  (Pack.map_seq ..).symm

/-- Assembly by a family of maps in the same category. -/
def merge [Fintype Λ] {Z : Λ → D} (j : ∀ l, Mor (Z l) Y) : Assembly Z Y :=
  fun c u ↦ Finset.univ.sup fun l ↦
    ((c.pack _).map (c.pack _) (j l)).push (u l)

lemma merge_eq_semble [Fintype Λ] {Z : Λ → D} (j : ∀ l, Mor (Z l) Y) :
    merge j = semble (X := Z) (fun _ ↦ AF.id D) j := by
  funext c u
  simp only [merge, semble, AF.id_sub]
  rfl

/-- To verify matching, can first pass from local scanners
to their realizations in the ambient post category. -/
lemma matching_through [Fintype Λ] {Z : Λ → D} (F : Λ → AF G D)
    (e : ∀ l, Mor (F l (X l)) (Z l)) (j : ∀ l, Mor (Z l) Y)
    {T : Λ → Matrix d d ℤ}
    {land : (c : Col) → (∀ i, Sb (c.eval (A i))) → Sb (c.eval Y)}
    {r : ∀ i, Scanner d (A i)} {p : ∀ l, Scanner d (X l)} {s : ∀ l, Scanner d (Z l)}
    (cp : ∀ l, CopiesThrough (T l) (F l) (e l) (p l) (s l))
    (h : Matching T land r (combine (merge j) s)) :
    Matching T land r (combine (semble F (fun l ↦ e l ≫ₐ j l)) p) := by
  intro J _ q hq ht
  rw [h J q hq ht]
  simp only [combine, merge, semble, encol_seq, Mor.seq_push, cp _ J q (ht _)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull
