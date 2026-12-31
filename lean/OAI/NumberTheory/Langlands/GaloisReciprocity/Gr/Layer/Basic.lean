module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Slice
public import OAI.NumberTheory.Langlands.SatMonoReduce
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DropBasic

/-!
# Saturated layers and induced arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

open ArithmeticIntersections Arith

variable {R : Arith}

/-- A saturated layer of a bundle. -/
structure Layer (A : R.Bundle) where
  J : R.Bundle
  K : R.Bundle
  i : Mor J.obj A.obj
  sat : i.SatMono
  p : Mor J.obj K.obj
  epic : p.Epic

namespace Layer

variable {A B D : R.Bundle} (s : Layer A)

abbrev ig : Mor s.J.gen A.gen := s.J.map A s.i
abbrev pg : Mor s.J.gen s.K.gen := s.J.map s.K s.p

/-- Integral layer. -/
@[instance_reducible] def base : Slice A.obj s.K.obj :=
  ⟨s.J.obj, s.i, s.sat.monic, s.p, s.epic⟩

/-- Generic layer. -/
@[instance_reducible] def dry : Slice A.gen s.K.gen :=
  ⟨s.J.gen, s.ig, (s.J.monic_map_iff A s.i).mpr s.sat.monic,
    s.pg, s.J.epic_map _ s.epic⟩

/-- Window layer. -/
@[instance_reducible] def wet (v : R.Place) (a b) :
    Slice (v.reduce a b A.obj) (v.reduce a b s.K.obj) :=
  ⟨v.reduce a b s.J.obj, (v.reduce a b).map s.i, s.sat.reduce_monic v a b,
    (v.reduce a b).map s.p, (v.reduce_rightExact a b).map_epic s.epic⟩

abbrev hi : A.Cut := s.dry.hi

abbrev lo : A.Cut := s.dry.lo

theorem high : A.IsSat s.hi s.base.hi := s.J.isSat_range A s.sat

theorem low : A.IsSat s.lo s.base.lo := by
  have h := s.J.isSat_ker s.K s.p
  change A.IsSat _ (s.i.push s.p.ker)
  rw [← h.sat_eq, ← s.J.sat_push A s.sat h.rational]
  exact (h.rational.push A s.i).isSat

theorem d_print (z : s.K.Cut) :
    A.d (s.dry.printCut z) = A.d s.lo + s.K.d z := by
  change A.d (s.ig.push (s.pg.pull z)) = A.d (s.ig.push _) + _
  rw [s.J.d_push A s.sat, s.J.d_push A s.sat, s.J.d_pull s.K s.epic]
  rfl

def Sends (t : Layer B) (f : Mor A.obj B.obj) : Prop :=
  s.dry.Sends t.dry (A.map B f)

/-- Induced arrow on layers. -/
def map (t : Layer B) (f : Mor A.obj B.obj) : Mor s.K.obj t.K.obj :=
  open Classical in if h : s.base.Sends t.base f then h.exists.choose else 0

variable {s} {t : Layer B} {f : Mor A.obj B.obj}

theorem Sends.base (h : s.Sends t f) : s.base.Sends t.base f := by
  constructor
  · rw [t.low.le_iff, A.fiber_push B, s.low.1]
    exact Slice.Sends.lo h
  · rw [t.high.le_iff, A.fiber_push B, s.high.1]
    exact Slice.Sends.hi h

theorem Sends.carries (h : s.Sends t f) :
    s.base.Carries t.base f (s.map t f) := by
  rw [map, dite_eq_left h.base]
  exact h.base.exists.choose_spec

theorem Sends.carries_dry (h : s.Sends t f) :
    s.dry.Carries t.dry (A.map B f) (s.K.map t.K (s.map t f)) := by
  obtain ⟨k, he, hk⟩ := h.carries
  refine ⟨s.J.map t.J k, ?_, ?_⟩
  · exact (s.J.map_seq_map A B _ _).trans
      ((congrArg (s.J.map B) he).trans (s.J.map_seq t.J B _ _))
  · exact (s.J.map_seq_map s.K t.K _ _).trans
      ((congrArg (s.J.map t.K) hk).trans (s.J.map_seq t.J t.K _ _))

theorem Sends.carries_wet (h : s.Sends t f) (v : R.Place) (a b : ℝ) :
    (s.wet v a b).Carries (t.wet v a b)
      ((v.reduce a b).map f) ((v.reduce a b).map (s.map t f)) := by
  obtain ⟨k, he, hk⟩ := h.carries
  refine ⟨(v.reduce a b).map k, ?_, ?_⟩
  · exact ((v.reduce a b).map_seq _ _).symm.trans
      ((congrArg (v.reduce a b).map he).trans ((v.reduce a b).map_seq _ _))
  · exact ((v.reduce a b).map_seq _ _).symm.trans
      ((congrArg (v.reduce a b).map hk).trans ((v.reduce a b).map_seq _ _))

theorem sends_aid (s : Layer A) : s.Sends s (aid _) := by
  rw [Sends, A.map_aid]
  constructor <;> simp

variable {u : Layer D} {g : Mor B.obj D.obj}

theorem Sends.seq (h : s.Sends t f) (k : t.Sends u g) :
    s.Sends u (f ≫ₐ g) := by
  rw [Sends, A.map_seq B]
  obtain ⟨hl, hh⟩ := h
  obtain ⟨kl, kh⟩ := k
  constructor <;> rw [Mor.seq_push]
  · exact ((B.map D g).push_mono hl).trans kl
  · exact ((B.map D g).push_mono hh).trans kh

theorem map_aid (s : Layer A) : s.map s (aid _) = aid _ :=
  s.sends_aid.carries.unique s.base.carries_aid

theorem Sends.map_seq (h : s.Sends t f) (k : t.Sends u g) :
    s.map u (f ≫ₐ g) = s.map t f ≫ₐ t.map u g :=
  (h.seq k).carries.unique (h.carries.seq k.carries)

/-! ### A layer with given endpoints -/

theorem exists_layer {x y : A.Cut} (hle : x ≤ y) (hx : A.Rational x) (hy : A.Rational y) :
    ∃ s : Layer A, s.lo = x ∧ s.hi = y := by
  let J := hy.subbundle
  let i := (A.sat y).incl
  let m := J.map A i
  let z := m.pull x
  let s : Layer A :=
    ⟨J, J.drop z, i, hy.satMono_incl, J.dropProj z, J.dropProj_epic z⟩
  have hr : m.range = y := (congrArg Mor.range hy.subbundle_map).trans y.range_incl

  have hz : J.Rational z := hx.pull J i
  refine ⟨s, ?_, hr⟩
  change m.push (J.dropGen z).ker = x
  rw [hz.ker_dropGen]
  change m.push (m.pull x) = x
  rw [Mor.push_pull, hr, inf_eq_left.mpr hle]

instance : Nonempty (Layer A) := by
  obtain ⟨s, _⟩ := exists_layer le_rfl A.rational_top A.rational_top
  exact ⟨s⟩

/-- Layer spanning given edges (junk if unavailable). -/
def over (A : R.Bundle) (x y : A.Cut) : Layer A :=
  Classical.epsilon (fun s => s.lo = x ∧ s.hi = y)

theorem over_edges {x y : A.Cut} (hle : x ≤ y) (hx : A.Rational x) (hy : A.Rational y) :
    (over A x y).lo = x ∧ (over A x y).hi = y :=
  Classical.epsilon_spec (exists_layer hle hx hy)

end Layer

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
