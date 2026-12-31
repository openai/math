module

public import OAI.NumberTheory.Langlands.CatPlan
public import OAI.NumberTheory.Langlands.PiAbel
public import OAI.NumberTheory.Langlands.FullSub.AbelFullSub

/-!
# Admissible sequences in an ultralimit plan

`P.Seq`, a full subcategory (`P.full`) of `Ac.pi C` on admissible objects;
evaluation functors `P.eval`. Extended length `P.seqLength`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open Filter
open scoped Ac ENNReal Topology

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C)

/-- Full subcategory on admissible sequences. -/
@[instance_reducible]
def full : FullSub (Ac.pi C) where
  mem X := P.ok (fun i => X i)
  zero := P.ok_zero
  add := P.ok_bip

theorem mem_full_monic {X Y : Ac.pi C} {f : Mor X Y} (h : f.Monic) :
    P.full.mem Y → P.full.mem X :=
  P.ok_monic (fun i => (Ac.eval C i).map f)
    (f.monic_pi_iff.mp h)

theorem mem_full_epic {X Y : Ac.pi C} {f : Mor X Y} (h : f.Epic) :
    P.full.mem X → P.full.mem Y :=
  P.ok_epic (fun i => (Ac.eval C i).map f)
    (f.epic_pi_iff.mp h)

instance : P.full.Stable :=
  P.full.stable_of_chosen
    (fun f hx _ => P.mem_full_monic f.ker.incl_monic hx)
    (fun f _ hy => P.mem_full_epic f.range.proj_epic hy)

/-- Category of admissible sequences. -/
abbrev Seq : Ac := P.full.cat

/-- Evaluation. -/
@[instance_reducible]
def eval (i : I) : AF P.Seq (C i) := P.full.incl.seq (Ac.eval C i)

theorem eval_exact (i : I) : (P.eval i).Exact :=
  fun _ _ _ _ _ h => Ac.eval_exact C i (P.full.incl_exact h)

theorem ok_eval (X : P.Seq) : P.ok (fun i => P.eval i X) :=
  P.full.incl_mem X

theorem seqExt {X Y : P.Seq} (h : ∀ i, P.eval i X = P.eval i Y) : X = Y :=
  Subtype.ext (funext h)

theorem seqMor_ext {X Y : P.Seq} {f g : Mor X Y}
    (h : ∀ i, (P.eval i).map f = (P.eval i).map g) : f = g :=
  ULift.down_injective (funext h)

@[instance_reducible]
def seqObj (x : ∀ i, C i) (h : P.ok x) : P.Seq := ⟨x, h⟩

@[simp] theorem eval_seqObj (x : ∀ i, C i) (h : P.ok x) (i : I) :
    P.eval i (P.seqObj x h) = x i := rfl

def seqMor (X Y : P.Seq) (f : ∀ i, Mor (P.eval i X) (P.eval i Y)) : Mor X Y := ⟨f⟩

@[simp] theorem eval_seqMor (X Y : P.Seq) (f : ∀ i, Mor (P.eval i X) (P.eval i Y)) (i : I) :
    (P.eval i).map (P.seqMor X Y f) = f i := rfl

@[simp] theorem seqMor_eval {X Y : P.Seq} (f : Mor X Y) :
    P.seqMor X Y (fun i => (P.eval i).map f) = f := rfl

@[simp] theorem eval_zero (i : I) : P.eval i 0 = 0 := rfl

@[simp] theorem eval_bip (X Y : P.Seq) (i : I) :
    P.eval i (bip X Y) = bip (P.eval i X) (P.eval i Y) := rfl

theorem seq_monic_iff {X Y : P.Seq} (f : Mor X Y) :
    f.Monic ↔ ∀ i, ((P.eval i).map f).Monic :=
  (P.full.incl.map f).monic_pi_iff

theorem seq_epic_iff {X Y : P.Seq} (f : Mor X Y) :
    f.Epic ↔ ∀ i, ((P.eval i).map f).Epic :=
  (P.full.incl.map f).epic_pi_iff

theorem seq_exact_iff {X Y Z : P.Seq} (f : Mor X Y) (g : Mor Y Z) :
    ExactA f g ↔ ∀ i, ExactA ((P.eval i).map f) ((P.eval i).map g) :=
  ExactA.pi_iff (P.full.incl.map f) (P.full.incl.map g)

theorem seq_short_iff {X Y Z : P.Seq} (f : Mor X Y) (g : Mor Y Z) :
    ShortExactA f g ↔ ∀ i, ShortExactA ((P.eval i).map f) ((P.eval i).map g) :=
  ⟨fun h i => P.eval_exact i h, fun h =>
    ⟨(P.seq_monic_iff f).mpr fun i => (h i).monic,
      (P.seq_exact_iff f g).mpr fun i => (h i).exact,
      (P.seq_epic_iff g).mpr fun i => (h i).epic⟩⟩

/-- Extended length on admissible sequences. -/
def seqLength : Length P.Seq ℝ≥0∞ where
  toFun X := P.mass (fun i => P.eval i X)
  nonneg _ := zero_le
  zero := P.mass_zero
  add {X Y Z f g} h := by
    refine tendsto_nhds_unique (P.tendsto_mass _) ?_
    have h' := (P.tendsto_mass (fun i => P.eval i X)).add
      (P.tendsto_mass (fun i => P.eval i Z))
    exact h'.congr' (Eventually.of_forall fun i => ((P.weight i).add (P.eval_exact i h)).symm)

theorem tendsto_seqLength (X : P.Seq) :
    Tendsto (fun i => P.weight i (P.eval i X)) U.f (𝓝 (P.seqLength X)) :=
  P.tendsto_mass _

end OAI.NumberTheory.Langlands.ULPlan
