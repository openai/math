module

public import OAI.NumberTheory.Langlands.ULPlan.Double
import OAI.NumberTheory.Langlands.AF.Faithful.AFFullSub
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.EquivBasic

/-!
# Flattening an iterated measured ultralimit

General change of plan from two stages to one. We use an intermediate plan
on the same sigma type as the target, with admissibility defined in two
stages. It compares naturally *to* the source and *to* the target. The first
comparison is through a fully faithful exact functor (subobjects all lift;
use the graph criterion), identity on the underlying doubly indexed object
families, hence easy to invert strictly. The second is induced by inclusion
of admissible families of objects.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open Filter
open scoped Ac ENNReal Topology

universe u v w

variable {I : Type u} {J : I → Type v} {U : UFrame I} {V : ∀ i, UFrame (J i)}
variable {C : ∀ i, J i → Ac.{w}} [∀ i j, Abel (C i j)]
variable (P : ∀ i, ULPlan (V i) (C i))
variable [Serre.Available.{max v w}]
variable (Q : ULPlan U (fun i => (P i).cat))
variable (S : ULPlan (U.bind V) (fun ij => C ij.1 ij.2))

/-- Two-stage admissibility of a family. -/
structure NestedOK (x : ∀ ij : Sigma J, C ij.1 ij.2) : Prop where
  inner : ∀ i, (P i).ok (fun j => x ⟨i, j⟩)
  outer : Q.ok (fun i => (P i).obj _ (inner i))

namespace FlattenProof

private def plan : ULPlan (U.bind V) (fun ij => C ij.1 ij.2) where
  weight := S.weight
  ok := Q.NestedOK P
  ok_zero := ⟨fun i => (P i).ok_zero, Q.ok_zero⟩
  ok_bip hx hy :=
    ⟨fun i => (P i).ok_bip (hx.inner i) (hy.inner i), Q.ok_bip hx.outer hy.outer⟩
  ok_monic {x y} f hf hy := by
    have k := fun i => (P i).ok_monic (fun j => f ⟨i, j⟩) (fun j => hf _) (hy.inner i)
    refine ⟨k, Q.ok_monic (fun i => (P i).map ((P i).obj _ (k i)) ((P i).obj _ (hy.inner i))
      (fun j => f ⟨i, j⟩)) ?_ hy.outer⟩
    exact fun i => (P i).map_monic _ _ (Eventually.of_forall fun _ => hf _)
  ok_epic {x y} f hf hx := by
    have k := fun i => (P i).ok_epic (fun j => f ⟨i, j⟩) (fun j => hf _) (hx.inner i)
    refine ⟨k, Q.ok_epic (fun i => (P i).map ((P i).obj _ (hx.inner i)) ((P i).obj _ (k i))
      (fun j => f ⟨i, j⟩)) ?_ hx.outer⟩
    exact fun i => (P i).map_epic _ _ (Eventually.of_forall fun _ => hf _)

end FlattenProof

variable [Serre.Available.{max u v w}]

structure Flattens : Prop where
  ok : ∀ X : Q.cat, S.ok (fun ij => (X.rep ij.1).rep ij.2)
  mass : ∀ X : Q.cat, S.mass (fun ij => (X.rep ij.1).rep ij.2) = elen Q.cat X

variable (h : Q.Flattens P S)

@[instance_reducible]
def flatObj (X : Q.cat) : S.cat :=
  S.obj (fun ij => (X.rep ij.1).rep ij.2) (h.ok X)

@[instance_reducible]
def nestObj (x : ∀ ij : Sigma J, C ij.1 ij.2) (hx : Q.NestedOK P x) : Q.cat :=
  Q.obj _ hx.outer

theorem nestedOK (X : Q.cat) : Q.NestedOK P (fun ij => (X.rep ij.1).rep ij.2) where
  inner i := (P i).ok_rep (X.rep i)
  outer := Q.ok_rep X

namespace FlattenProof

local notation "R" => plan P Q S

omit [Serre.Available.{max u v w}] in
private theorem okR (X : (R).Seq) :
    Q.NestedOK P (fun ij => (R).eval ij X) :=
  (R).ok_eval X

private def row (i : I) : AF (R).Seq (P i).cat :=
  (P i).into (fun j => (R).eval ⟨i, j⟩) (fun X => (okR P Q S X).inner i)

include h in
private theorem pass : (R).Pass Q (row P Q S) where
  ok X := (okR P Q S X).outer
  exact := Eventually.of_forall fun i => (P i).into_exact _ _
    (Eventually.of_forall fun j => (R).eval_exact ⟨i, j⟩)
  mass X := (h.mass (Q.nestObj P _ (okR P Q S X))).symm

private def gather : AF (R).cat Q.cat :=
  (R).send Q (row P Q S) (pass P Q S h)

local notation "G" => gather P Q S h

private theorem faithful : (G).Faithful :=
  (R).send_faithful ..

private theorem gather_map (X Y : (R).cat) (f) :
    (G).map ((R).map X Y f) = Q.double P (G X) (G Y) (fun i j => f ⟨i, j⟩) :=
  (R).send_map Q (row P Q S) (pass P Q S h) X Y f

private theorem gather_sub (X : (R).cat) (s) :
    (G).sub ((R).sub X s) = Q.doubleSub P (G X) (fun i j => s ⟨i, j⟩) := by
  refine ((R).send_sub Q (row P Q S) (pass P Q S h) X s).trans ?_
  refine Q.sub_congr (G X) fun i => ?_
  unfold row
  erw [(P i).into_sub]
  exact (P i).sub_congr _ fun j => (R).eval_rawSub X s ⟨i, j⟩

private theorem full : (G).Full := by
  refine (faithful P Q S h).full_of_sub_surjective ?_
  intro X T
  obtain ⟨s, rfl⟩ := Q.doubleSub_surjective P (G X) T
  exact ⟨_, gather_sub P Q S h X (fun ij => s ij.1 ij.2)⟩

private def backObj (X : Q.cat) : (R).cat := (R).obj _ (Q.nestedOK P X)

-- Internally, we use eta to identify G(B(X)) with X at default transparency.
private def back : AF Q.cat (R).cat :=
  (full P Q S h).lift (faithful P Q S h) (.id _) (backObj P Q S) (fun X => .refl X)

local notation "B" => back P Q S h

private theorem gather_back {X Y : Q.cat} (f : Mor X Y) :
    (G).map ((B).map f) = f :=
  ((full P Q S h).map_lift_map (faithful P Q S h) (.id _) (backObj P Q S)
    (fun X => .refl X) f).trans ((Mor.aid_seq _).trans (Mor.seq_aid _))

private theorem back_exact : (B).Exact :=
  ((AF.Exact.id _).of_iso ((full P Q S h).liftIso (faithful P Q S h)
    (.id _) (backObj P Q S) (fun X => .refl X)).symm).of_seq (faithful P Q S h)

private theorem back_map (X Y : Q.cat) (f) :
    (B).map (Q.double P X Y f) = (R).map (B X) (B Y) (fun ij => f ij.1 ij.2) :=
  faithful P Q S h ((gather_back P Q S h (Q.double P X Y f)).trans
    (gather_map P Q S h (B X) (B Y) (fun ij => f ij.1 ij.2)).symm)

private theorem back_sub (X : Q.cat) (s) :
    (B).sub (Q.doubleSub P X s) = (R).sub (B X) (fun ij => s ij.1 ij.2) := by
  apply (faithful P Q S h).sub_injective
  erw [gather_sub P Q S h]
  suffices ∀ T : Sb X, (G).sub ((B).sub T) = T from this _
  intro T
  change (G).sub ((B).map T.incl).range = _
  have he : (G).Exact := (R).send_exact ..
  exact (he.sub_range _).trans ((congrArg Mor.range (gather_back P Q S h T.incl)).trans
    T.range_incl)

include h in
private theorem inclPass : (R).Pass S (R).eval where
  ok X := h.ok (Q.nestObj P _ (okR P Q S X))
  exact := Eventually.of_forall (R).eval_exact
  mass _ := rfl

private def incl : AF (R).cat S.cat :=
  (R).send S _ (inclPass P Q S h)

private def combined : AF Q.cat S.cat :=
  (B).seq (incl P Q S h)

@[no_expose]
def combinedMap {X Y : Q.cat} :
    Mor X Y → Mor (Q.flatObj P S h X) (Q.flatObj P S h Y) :=
  (combined P Q S h).map

end FlattenProof

open FlattenProof

@[instance_reducible]
def flatten : AF Q.cat S.cat where
  obj := Q.flatObj P S h
  map := combinedMap P Q S h
  map_aid X := by exact (combined P Q S h).map_aid X
  map_seq f g := by exact (combined P Q S h).map_seq f g
  map_add f g := by exact (combined P Q S h).map_add f g

local notation "F" => Q.flatten P S h
local notation "R" => plan P Q S
local notation "B" => back P Q S h
local notation "J'" => incl P Q S h

theorem rep_flatten (X : Q.cat) (ij : Sigma J) :
    (F X).rep ij = (X.rep ij.1).rep ij.2 := rfl

theorem flatten_map (X Y : Q.cat) (f) :
    (F).map (Q.double P X Y f) = S.map (F X) (F Y) (fun ij => f ij.1 ij.2) :=
  (congrArg (J').map (back_map P Q S h X Y f)).trans
    ((R).send_eval_map (fun ij => ij) S (inclPass P Q S h)
      (B X) (B Y) (fun ij => f ij.1 ij.2))

theorem flatten_sub (X : Q.cat) (s) :
    (F).sub (Q.doubleSub P X s) = S.sub (F X) (fun ij => s ij.1 ij.2) := by
  refine ((back_exact P Q S h).seq_sub J' (Q.doubleSub P X s)).trans ?_
  rw [back_sub]
  exact (R).send_eval_sub (fun ij => ij) S (inclPass P Q S h) (B X) (fun ij => s ij.1 ij.2)

theorem flatten_exact : (F).Exact :=
  (back_exact P Q S h).seq ((R).send_exact S _ (inclPass P Q S h))

theorem elen_flatten (X : Q.cat) : elen S.cat (F X) = elen Q.cat X := h.mass X

theorem flatten_scales [Q.FiniteMass] [S.FiniteMass] : (F).Scales 1 :=
  AF.scales_one_iff.mpr ⟨Q.flatten_exact P S h, fun X =>
    congrArg ENNReal.toReal (Q.elen_flatten P S h X)⟩

theorem flatten_faithful : (F).Faithful := by
  rw [(Q.flatten_exact P S h).faithful_iff]
  intro X k
  exact elen_faithful Q.cat _ ((Q.elen_flatten P S h X).symm.trans ((elen S.cat).isZero k))

theorem flatten_sub_surjective (X : Q.cat) : Function.Surjective ((F).sub (X := X)) := by
  intro T
  obtain ⟨s, rfl⟩ := S.sub_surjective (F X) T
  exact ⟨_, Q.flatten_sub P S h X (fun i j => s ⟨i, j⟩)⟩

theorem flatten_full : (F).Full :=
  (Q.flatten_faithful P S h).full_of_sub_surjective (Q.flatten_sub_surjective P S h)

end OAI.NumberTheory.Langlands.ULPlan
