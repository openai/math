module

public import OAI.NumberTheory.Langlands.ULPlan.Sub

/-!
# Raw subobject and quotient

For a sequence of subobjects, `P.subPart` and `P.subQuot` take coordinatewise
object and quotient. `P.incl` and `P.proj` the raw arrows. They give a short exact
sequence for the limiting subobject.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open Filter
open scoped Ac ENNReal Topology

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C)
variable [Serre.Available.{max u v}]

variable (X : P.cat) (s : ∀ i, Sb (X.rep i))

@[instance_reducible]
def subPart : P.cat :=
  P.obj (fun i => (s i).obj)
    (P.ok_monic (fun i => (s i).incl) (fun i => (s i).incl_monic) (P.ok_rep X))

@[instance_reducible]
def subQuot : P.cat :=
  P.obj (fun i => (s i).quot)
    (P.ok_epic (fun i => (s i).proj) (fun i => (s i).proj_epic) (P.ok_rep X))

@[simp] theorem rep_subPart (i : I) : (P.subPart X s).rep i = (s i).obj := rfl
@[simp] theorem rep_subQuot (i : I) : (P.subQuot X s).rep i = (s i).quot := rfl

def incl : Mor (P.subPart X s) X := P.map _ _ fun i => (s i).incl

def proj : Mor X (P.subQuot X s) := P.map _ _ fun i => (s i).proj

theorem short : ShortExactA (P.incl X s) (P.proj X s) :=
  P.q_exact ((P.seq_short_iff (P.raw (P.subPart X s) X fun i => (s i).incl)
    (P.raw X (P.subQuot X s) fun i => (s i).proj)).mpr fun i => (s i).short)

theorem incl_monic : (P.incl X s).Monic := (P.short X s).monic
theorem proj_epic : (P.proj X s).Epic := (P.short X s).epic

@[simp] theorem range_incl : (P.incl X s).range = P.sub X s := by
  rw [incl, ← sub_range]
  exact P.sub_congr X fun i => (s i).range_incl

@[simp] theorem ker_proj : (P.proj X s).ker = P.sub X s :=
  (P.short X s).exact.range.symm.trans (P.range_incl X s)

def subPartIso : IsoA (P.subPart X s) (P.sub X s).obj :=
  (P.incl_monic X s).iso (P.sub X s).incl_monic (by simp)

def subQuotIso : IsoA (P.subQuot X s) (P.sub X s).quot :=
  (P.proj_epic X s).iso (P.sub X s).proj_epic (by simp)

@[simp] theorem subPartIso_hom_incl :
    (P.subPartIso X s).hom ≫ₐ (P.sub X s).incl = P.incl X s := by
  simp [subPartIso]

@[simp] theorem proj_subQuotIso_hom :
    P.proj X s ≫ₐ (P.subQuotIso X s).hom = (P.sub X s).proj := by
  simp [subQuotIso]

variable {X}

/-- Lift a short exact sequence, fixing the middle term. -/
theorem lift_short {A B : P.cat} {f : Mor A X} {g : Mor X B} (h : ShortExactA f g) :
    ∃ (t : ∀ i, Sb (X.rep i))
      (a : IsoA (P.subPart X t) A) (b : IsoA (P.subQuot X t) B),
      a.hom ≫ₐ f = P.incl X t ∧ P.proj X t ≫ₐ b.hom = g := by
  obtain ⟨t, ht⟩ := P.sub_surjective X f.range
  refine ⟨t, (P.incl_monic X t).iso h.monic (by rw [range_incl, ht]),
    (P.proj_epic X t).iso h.epic (by rw [ker_proj, ht, h.exact.range]), ?_, ?_⟩
  all_goals simp

end OAI.NumberTheory.Langlands.ULPlan
