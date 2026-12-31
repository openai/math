module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Repeat
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge.MistOps
public import OAI.NumberTheory.Langlands.Length.Detects.NExactBasic
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Sequences as spectators for programs, with length in gauge units
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge

open scoped Ac

variable {I : Type} (g : Gauge I)
variable {S E : I → Ac.{0}} [∀ i, Abel (S i)] [∀ i, Abel (E i)]
  [∀ i, Measured (S i)] [∀ i, Measured (E i)]

variable (S) in
def lengths : Length (Ac.pi S) g.K where
  toFun X := g.bar (fun i => len _ (X i))
  nonneg X := g.nonneg (fun i => (len _).nonneg (X i))
  zero := by
    change g.bar (fun _ => len _ 0) = 0
    simp
  add h := by
    rw [← bar_add]
    exact congrArg g.bar (funext fun i =>
      (len _).add (Ac.eval_exact S i h))

variable {X : Ac.pi S} {U : Sb X} {u : ∀ i, Sb (X i)}

lemma quot (hu : Coords U u) :
    g.lengths S U.quot = g.bar (fun i => len _ (u i).quot) :=
  congrArg g.bar (funext fun i => by
    rw [← hu i]
    exact ((len _).isIso ((Ac.eval_exact S i).rightExact.quotComp_isIso U)).symm)


variable (S) in
def rhythm [∀ i, Tensor (S i)] [∀ i, TensorMeasured (S i)] : Scale (Ac.pi S) g.K where
  ℓ := g.lengths S
  bat B := ∀ i, len _ (B i) = 1
  len {B} Y h := by
    change g.bar (fun i => len _ (B i ⊗ₒ Y i)) = g.bar (fun i => len _ (Y i))
    simp [h]

variable [Serre.Available.{0}]

variable (E) in
def blur : AF (Ac.pi E) (g.space E) where
  obj X := g.obj X
  map f := g.arrow f.coord
  map_aid X := g.arrow_aid X
  map_seq f h := g.arrow_seq f.coord h.coord
  map_add f h := g.arrow_add f.coord h.coord

variable (E) in
lemma blur_exact : (g.blur E).Exact :=
  fun _ _ _ _ _ h => (g.mist E).q_exact (((g.mist E).seq_short_iff ..).mpr
    (fun i => Ac.eval_exact E i h))

variable {F : ∀ i, AF (S i) (E i)}

@[instance_reducible]
def castMap (F : ∀ i, AF (S i) (E i)) : AF (Ac.pi S) (g.space E) :=
  (AF.piMap F).seq (g.blur E)

lemma castCost (h : ∀ i, (F i).Scales 1) (X : Ac.pi S) :
    g.cost E (g.castMap F X) = g.lengths S X :=
  congrArg g.bar (funext fun i => (h i).len_eq (X i))

lemma castDetector (h : ∀ i, (F i).Scales 1) :
    (g.lengths S).Detects (g.castMap F) :=
  ⟨(AF.piMap_exact (fun i => (h i).exact)).seq (g.blur_exact _),
    fun X => by rw [← g.castCost h X]; exact (g.cost_faithful E).eq_zero.symm⟩

lemma castSub (h : ∀ i, (F i).Scales 1) (hu : Coords U u) :
    (g.castMap F).sub U = g.sub (fun i => (F i).sub (u i)) := by
  obtain ⟨W,f,rfl⟩ := U.exists_range
  have t i : (F i).sub (u i) = ((F i).map (f.coord i)).range := by
    rw [← hu i,(Ac.eval_exact S i).sub_range,(h i).exact.sub_range]; rfl
  simp only [t,(g.castDetector h).exact.sub_range,sub_range]
  rfl

lemma blur_sub (hu : Coords U u) :
    (g.blur S).sub U = g.sub u := by
  obtain ⟨W,f,rfl⟩ := U.exists_range
  have t : u = fun i => (f.coord i).range := funext fun i =>
    (hu i).symm.trans ((Ac.eval_exact S i).sub_range _)
  erw [t,(g.blur_exact _).sub_range,sub_range]; rfl

lemma blur_detector : (g.lengths S).Detects (g.blur S) :=
  ⟨g.blur_exact _, fun _ => g.isZero_obj⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge
