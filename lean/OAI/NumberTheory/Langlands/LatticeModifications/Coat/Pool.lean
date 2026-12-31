module
public import OAI.NumberTheory.Langlands.EquivBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Kiosk
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Step
public import OAI.NumberTheory.Langlands.ULPlan.Fun
import OAI.NumberTheory.Langlands.AF.Faithful.AFFullSub

/-!
# The finite pool

In a huge (extended-length) assembly, the finite part is
equivalent to the step assembly of annual finite parts.
Here we identify the step as a fully faithful subcategory.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat

open Filter
open scoped Ac ENNReal Topology

variable [Serre.Available.{0}] {I : Type} (U : UFrame I) (C : I → Ac.{0})
  [∀ i, Abel (C i)] [∀ i, EMeasured (C i)] [∀ i, QLinear (C i)]

abbrev pool := U.huge (fun i => elen (C i))
abbrev basin := Heart.plan U (fun i => atrium (C i))

namespace Pool

def project (i) : AF (basin U C).Seq (C i) :=
  ((basin U C).eval i).seq (foyer _).incl

omit [Serre.Available] in
theorem mass (x : ∀ i, (foyer (C i)).cat) :
    (pool U C).mass (fun i => (x i).1) = (basin U C).mass x := by
  apply tendsto_nhds_unique ((pool U C).tendsto_mass _)
  refine ((basin U C).tendsto_mass x).congr' (Eventually.of_forall fun i => ?_)
  exact ENNReal.ofReal_toReal (x i).2

omit [Serre.Available] in
theorem pass : (basin U C).Pass (pool U C) (project U C) where
  ok _ := trivial
  exact := Eventually.of_forall fun i =>
    ((basin U C).eval_exact i).seq (foyer _).incl_exact
  mass X := mass U C (fun i => (basin U C).eval i X)

/-- Inclusion of the finite pool. -/
def port : AF (basin U C).cat (pool U C).cat :=
  (basin U C).send _ _ (pass U C)

theorem exact : (port U C).Exact :=
  (basin U C).send_exact _ _ (pass U C)

theorem faithful : (port U C).Faithful :=
  (basin U C).send_faithful _ _ (pass U C)

theorem port_map (X Y : (basin U C).cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (port U C).map ((basin U C).map X Y f) =
      (pool U C).map (port U C X) (port U C Y) (fun i => (foyer _).incl.map (f i)) :=
  (basin U C).send_map _ _ (pass U C) X Y f

theorem port_elen (X : (basin U C).cat) :
    elen (pool U C).cat (port U C X) = elen (basin U C).cat X :=
  (basin U C).elen_send _ _ (pass U C) X

omit [Serre.Available] in
private theorem foyer_sub {E : Ac.{0}} [Abel E] [EMeasured E] (X : (foyer E).cat) :
    Function.Surjective ((foyer E).incl.sub (X := X)) := by
  intro S
  let Y : (foyer E).cat := ⟨S.obj,
    ne_top_of_le_ne_top X.2 ((elen E).monic_le S.incl_monic)⟩
  let f : Mor Y X := (foyer E).liftMor S.incl
  exact ⟨f.range, ((foyer E).incl_exact.sub_range f).trans S.range_incl⟩

theorem port_sub (X : (basin U C).cat) (S : ∀ i, Sb (X.rep i)) :
    (port U C).sub ((basin U C).sub X S) =
      (pool U C).sub (port U C X) (fun i => (foyer _).incl.sub (S i)) := by
  refine ((basin U C).send_sub _ _ (pass U C) X S).trans ?_
  refine (pool U C).sub_congr _ fun i => ?_
  refine (((basin U C).eval_exact i).seq_sub (foyer _).incl _).trans ?_
  exact congrArg (foyer _).incl.sub ((basin U C).eval_rawSub X S i)

theorem full : (port U C).Full := by
  apply (faithful U C).full_of_sub_surjective
  intro X S
  obtain ⟨s, rfl⟩ := (pool U C).sub_surjective _ S
  choose t h using fun i => foyer_sub (X.rep i) (s i)
  exact ⟨_, (port_sub U C X t).trans ((pool U C).sub_congr _ h)⟩

/-- Pool object assembled regardless of length. -/
def obj (x : ∀ i, (foyer (C i)).cat) : (pool U C).cat :=
  (pool U C).obj (fun i => (x i).1) trivial

theorem ok {x : ∀ i, (foyer (C i)).cat} (h : elen _ (obj U C x) ≠ ⊤) :
    (basin U C).ok x := by
  apply (U.ranked_ok_iff _ x).2
  erw [← mass]
  exact ((pool U C).elen_eq (obj U C x)).symm.trans_ne h

/-- Finite lengths occur in the basin. -/
theorem retrieve {X : (pool U C).cat} (h : elen _ X ≠ ⊤) :
    ∃ Y, Nonempty (IsoA (port U C Y) X) := by
  classical
  let y (i) : (foyer (C i)).cat :=
    if hi : elen _ (X.rep i) ≠ ⊤ then ⟨_, hi⟩ else 0
  let f (i) : Mor (y i).1 (X.rep i) :=
    if hi : (y i).1 = X.rep i then (IsoA.ofEq hi).hom else 0
  have hf : ∀ᶠ i in U.f, (f i).IsIso := by
    filter_upwards [((pool U C).tendsto_elen X).eventually (eventually_ne_nhds h)] with i hi
    change elen _ (X.rep i) ≠ ⊤ at hi
    have eq : (y i).1 = X.rep i := by simp [y, hi]
    dsimp only [f]
    rw [dite_eq_left eq]
    exact IsoA.hom_isIso _
  let e := ((pool U C).map_isIso (obj U C y) X hf).iso
  have hy := ok U C (((elen _).iso e).trans_ne h)
  exact ⟨(basin U C).obj y hy, ⟨e⟩⟩

variable {D : Ac.{0}} [Abel D] [Measured D]

/-- Length-preserving input to the full pool factors through the step. -/
structure Current (D : Ac.{0}) [Abel D] [Measured D] where
  F : AF D (pool U C).cat
  exact : F.Exact
  length X : elen _ (F X) = ENNReal.ofReal (len D X)

namespace Current

variable {U C} (j : Current U C D)

omit [∀ i, QLinear (C i)] in
theorem finite (X) : elen _ (j.F X) ≠ ⊤ :=
  (j.length X).trans_ne ENNReal.ofReal_ne_top

structure Factor where
  E : AF D (basin U C).cat
  witness : AI (E.seq (port U C)) j.F

theorem factors : Nonempty j.Factor := by
  choose X e using fun X => retrieve U C (j.finite X)
  exact ⟨⟨_, (full U C).liftIso (faithful U C) j.F X (fun Y => (e Y).some)⟩⟩

def E := j.factors.some.E

def witness : AI (j.E.seq (port U C)) j.F :=
  j.factors.some.witness

theorem scales : j.E.Scales 1 where
  exact := (j.exact.of_iso j.witness.symm).of_seq (faithful U C)
  nonneg := zero_le_one
  len_mul X := by
    rw [one_mul]
    apply (ENNReal.ofReal_eq_ofReal_iff ((len _).nonneg _) ((len _).nonneg _)).mp
    rw [(basin U C).ofReal_len, ← port_elen, ← j.length]
    exact (elen _).iso (j.witness.app X)

variable {X Y : D} {x y : ∀ i, (foyer (C i)).cat}
variable (e : IsoA (j.F X) (obj U C x)) (d : IsoA (j.F Y) (obj U C y))

/-- A pool iso automatically gives finiteness and a clasp. -/
def clasp : Heart.Clasp (U := U) (H := fun i => atrium (C i)) j.E X x where
  ok := ok U C (((elen _).iso e).symm.trans_ne (j.finite X))
  iso := (full U C).preimageIso (faithful U C) ((j.witness.app X).trans e)

private theorem clasp_hom :
    (port U C).map (j.clasp e).iso.hom = (j.witness.app X).hom ≫ₐ e.hom := by
  exact congrArg IsoA.hom ((full U C).iso_preimageIso (faithful U C)
    (X := j.E X) (Y := (j.clasp e).obj) ((j.witness.app X).trans e))

theorem clasp_rel {f : Mor X Y} {g : ∀ i, Mor (x i) (y i)}
    (h : j.F.map f ≫ₐ d.hom = e.hom ≫ₐ
      (pool U C).map (obj U C x) (obj U C y) (fun i => (foyer _).incl.map (g i))) :
    (j.clasp e).Rel (j.clasp d) f g := by
  rw [Heart.Clasp.rel_iff]
  apply faithful U C
  rw [AF.map_seq, AF.map_seq, clasp_hom, clasp_hom, Heart.Clasp.map]
  erw [port_map]
  erw [← Mor.seq_assoc, j.witness.natural f, Mor.seq_assoc, h, Mor.seq_assoc]
  rfl

end Current
end Pool
end OAI.NumberTheory.Langlands.LatticeModifications.Coat
