module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Interpolation

/-!
# Isometric embeddings of wire systems

Like OAI.NumberTheory.Transcendence.Schanuel.Circuit.Enlargement (adapted) but without density.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT

variable {R : Type*} [GateSystem R]
variable (X : R → Type*) (Y : R → Type*)
variable [Wires X] [∀ A, MetricSpace (X A)] [Wires Y] [∀ A, MetricSpace (Y A)]

structure WireEmbedding where
  send {A} : X A → Y A
  send_vac : send vac = vac
  send_run {A B} (g : A ⇝ B) (x) : send (run g x) = run g (send x)
  send_pack {A B} (x : X A) (y : X B) : send (x ⊠ y) = send x ⊠ send y
  dist_send {A} (x y : X A) : dist (send x) (send y) = dist x y

namespace WireEmbedding

attribute [simp] send_vac send_run send_pack dist_send

variable {X Y} (f : WireEmbedding X Y) {A : R}

lemma isometry_send : Isometry (f.send : X A → Y A) :=
  Isometry.of_dist_eq f.dist_send

lemma send_inj {x y : X A} : f.send x = f.send y ↔ x = y :=
  f.isometry_send.injective.eq_iff

@[fun_prop] lemma continuous_send : Continuous (f.send : X A → Y A) :=
  f.isometry_send.continuous

lemma send_chord [Space (X A)] [Space (Y A)] (x y : X A) (t) :
    f.send (chord x y t) = chord (f.send x) (f.send y) t :=
  f.isometry_send.map_chord x y t

def PreservesMeans [∀ A, WSpace (X A)] [∀ A, WSpace (Y A)] : Prop :=
  ∀ {A}, WMap (f.send : X A → Y A)

def refl (X : R → Type*) [Wires X] [∀ A, MetricSpace (X A)] : WireEmbedding X X where
  send x := x
  send_vac := rfl
  send_run _ _ := rfl
  send_pack _ _ := rfl
  dist_send _ _ := rfl

lemma drip_refl [∀ A, WSpace (X A)] : (refl X).PreservesMeans :=
  fun {_} => ⟨continuous_id, fun _ _ h => congrArg wCenter (ContinuousMap.ext h)⟩

end WireEmbedding

end OAI.NumberTheory.Transcendence.PeriodBounds
