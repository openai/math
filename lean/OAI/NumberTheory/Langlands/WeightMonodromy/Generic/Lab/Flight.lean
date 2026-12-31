module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Runway
public import OAI.NumberTheory.Langlands.Panel.Session.Register
import OAI.NumberTheory.Langlands.SessionTurn
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Running the pool experiment
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Lab

open _root_.Filter Real Panel Tile ArithmeticGeometry.Langlands.Word
open scoped Topology

variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Stock F E K}

structure Flight (l : Lab s) (R : Rows (AbsGal F) K) where
  stem (j : ℕ) : Stem (l.p j) (l.n j) s.C
  nest (j) : Exhibit
    (Inkpot K (l.n j) R.ι × Addr K (l.n j) (stem j).y)
    (l.can j).Core
  brief (j) : s.fairStem R (stem j)
  close {n g h} : Close s.R s.k n g h → R.Congr n g h

def num (l : Lab s) : l.Flight s.R where
  stem j := (l.can j).num
  nest j := (Exhibit.plain (l.can j).Core).left
  brief j := (l.can j).okNum
  close h := h.1

def cyc (l : Lab s) : l.Flight (lamp F K s.k) where
  stem j := (l.can j).cyc
  nest j := (Exhibit.plain (l.can j).Core).right
  brief j := (l.can j).okCyc
  close h := h.2

namespace Flight

open LinearAlgebra.Langlands

variable {l : Lab s} {R : Rows (AbsGal F) K} (f : l.Flight R)

def pair := l.register (fun j => pad (Blot s.c) (f.nest j))
abbrev data := f.pair.left
abbrev addr := f.pair.right

abbrev tx (j : ℕ) := word s.c (f.stem j).xn
abbrev ty (j : ℕ) := word s.c (f.stem j).yn

def start (_ : l.Flight R) (i : R.ι) (j : ℕ) :=
  ((l.br j).early (R.frame i)⁻¹).choose

def L (i : R.ι) : l.S.Layouts (fun j => (f.start i j).I) :=
  fun j => (f.start i j).L

def head (i : R.ι) (j : ℕ) (a : (f.start i j).I) :=
  redVec (l.n j) (R.col ((f.start i j).tag a))

def tail (_ : l.Flight R) (j : ℕ) (a : l.w.Hi j) :=
  redVec (l.n j) (R.row ((l.br j).high a))

def back (j : ℕ) (a : l.w.Edge j) := f.tail j a.2

def gate (j : ℕ) (a : l.w.Hi j) :=
  shear (f.pair.e j) ((f.ty j).peeks (f.tail j a))

def pool : l.w.Pool R.ι where
  gate := f.gate
  F := f.data.full
  N := f.data.neg
  L := f.data.pref f.ty
  J := f.data.prefNeg f.ty
  addr := f.addr.full
  addrNeg := f.addr.neg
  x i := f.data.x f.tx (f.L i) (f.head i)
  y M := f.data.y f.ty M f.back

theorem access (i j) : (l.w.c j).Access (f.L i j) (fun a b =>
    Ping s.R s.k (l.p j) (l.n j) ((f.start i j).tag a) ((l.br j).high b)) :=
  ((l.br j).early _).choose_spec.1

theorem near (i j a) :
    R.Congr ((l.p j).s+1) ((f.start i j).tag a) (R.frame i)⁻¹ :=
  f.close (((l.br j).early _).choose_spec.2 _)

theorem clean (i) : l.S.Clean (f.L i) :=
  Session.Clean.of_rate l.w.fee (Eventually.of_forall fun j => (f.access i j).1)

theorem prim (i j a) :
    PrimitiveVec ((f.tx j).top ∘ f.head i j a) :=
  (R.primitive_col _ _).map _

variable [Session.API]

theorem domestic [BookAPI] (i) :
    l.w.Domestic f.gate (f.pool.x i) := by
  change l.w.Domestic _ (f.data.x _ _ _)
  unfold Session.Register.x
  simp only [←Exhibit.negPoint_seen]
  apply l.w.domestic_early l.burst (altitude_pos s.c) l.calm_neg
  apply Eventually.of_forall
  intro j
  apply (f.access i j).mono
  intro a b ping
  exact (f.brief j _ _ ping).ramp _ _ _ (f.prim _ _ _)

theorem transverse (i) :
    ConeTransverse f.addr.full f.addr.neg (f.pool.x i) := by
  refine ⟨f.addr.opp, ?_, ?_⟩
  · rw [Session.Register.full,←l.S.spec.eval_book (f.clean i) f.addr.mild_full]
    exact f.pair.pairing_left_right (f.clean _) f.data.calm_negPoint f.addr.mild_full.calm
  · rw [Session.Register.neg,←l.S.spec.eval_book (f.clean i) f.addr.mild_neg]
    exact f.pair.pairing_left_right (f.clean _) f.data.calm_negPoint f.addr.mild_neg.calm

omit [Session.API] in
theorem prim_back (j a) :
    PrimitiveVec ((f.ty j).tail ∘ f.back j a) :=
  (R.primitive_row _ _).map _

theorem twist [Session.Moves] {M} (hm : l.w.Option M) :
    coneAdd (coneAdd f.addr.full (l.w.twist f.gate M f.addr.full)) f.addr.neg = f.pool.y M := by
  have h (j : ℕ) (a : l.w.Edge j) :=
    shear_book (f.pair.e j) _ (equipped _ (f.prim_back j a)) _
      ((f.ty j).peek_part Unit (f.prim_back j a))
  choose j h using h
  unfold Session.Register.full Session.Register.neg Session.Circuit.twist
  rw [l.S.turn_book hm.clean f.addr.mild_full,
    ←l.S.spec.eval_book hm.clean f.addr.mild_full,
    ←l.S.spec.eval_book hm.clean f.addr.mild_neg]
  erw [l.S.eval_add hm.clean f.addr.mild_full.calm (f.addr.mild_full.calm.comap _)
    (l.calm (r:=j)) (Eventually.of_forall fun i a _ => (h i a _).1)]
  exact l.S.eval_add hm.clean l.calm f.addr.mild_neg.calm f.data.calm_point
    (Eventually.of_forall fun i a _ => (h i a _).2)

end Flight

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Lab
