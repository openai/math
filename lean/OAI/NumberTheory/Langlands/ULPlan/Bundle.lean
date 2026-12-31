module

public import OAI.NumberTheory.Langlands.ULPlan.Map

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C) [Serre.Available.{max u v}]

variable {D : Ac} (F : ∀ i, AF D (C i)) (h : ∀ X, P.ok (fun i => F i X))

@[instance_reducible]
def bundle (h : ∀ X, P.ok (fun i => F i X)) : AF D P.cat where
  obj X := P.obj _ (h X)
  map f := P.map _ _ (fun i => (F i).map f)
  map_aid X := by rw [← P.map_aid]; exact P.map_congr _ _ fun i => (F i).map_aid X
  map_seq f g := by rw [← P.map_seq]; exact P.map_congr _ _ fun i => (F i).map_seq f g
  map_add f g := by rw [← P.map_add]; exact P.map_congr _ _ fun i => (F i).map_add f g

@[simp] theorem bundle_rep (X : D) (i : I) :
    (P.bundle F h X).rep i = F i X := rfl

theorem bundle_map {X Y} (f : Mor X Y) :
    (P.bundle F h).map f =
      P.map (P.bundle F h X) (P.bundle F h Y) (fun i => (F i).map f) := rfl

theorem bundle_bipIso (X Y : D) :
    (P.bundle F h).bipIso X Y =
      P.iso _ _ (fun i => (F i).bipIso X Y) :=
  IsoA.ext (P.map_lift (P.bundle F h (bip X Y)) (P.bundle F h X) (P.bundle F h Y)
    (fun i => (F i).map bip.fst) (fun i => (F i).map bip.snd)).symm

end OAI.NumberTheory.Langlands.ULPlan
