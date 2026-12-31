module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
public import OAI.NumberTheory.Langlands.Cyc.Disk
public import OAI.NumberTheory.Langlands.LatticeModifications.Pose
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Site

/-! Which disk-indexed toric poses belong to a ledger. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
open Tori MGL

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {J : Type}
variable (L : S.Ledger J) (T : l.Stop J)

def equation (r : J → Cyc.K p) (i : S.Leg) : AinfC p :=
  (Witt.frob ^ T.k i) (L.assign (Coil.beta p).α (fun j => Cyc.B (r j)) i)

structure Call (r : J → Cyc.K p) (q : l.Quake) (x : q.Pair) : Prop where
  shape : q.shape = T.a
  tags (i : S.Leg) : Associated (q.tag (.inl i)).α (L.equation T r i)
  pose : ∃ A, q.IsPose (L.c T) (L.D T) A (toAuto (L.shifted T.x)) x

variable (g : Offset S.n F)

/-- New ledger for a row using the given offset. -/
def offset : S.Ledger J := { L with h := L.h * Offset.adel g }

lemma shifted_offset (x) :
    (L.offset g).shifted x = L.shifted x * Offset.adel g :=
  (mul_assoc _ _ _).symm

variable {L T}

lemma OK.offset {B} (h : L.OK B) : (L.offset g).OK B := by
  refine ⟨h.steps, h.zero, h.used, ?_⟩
  intro v hv
  have he : eval v.toPlace (Offset.adel g) = 1 := by
    change eval _ (ofArch g.val) = _
    rw [←eval_finite (ofArch _), finite_ofArch]
    exact map_one _
  simpa [Ledger.offset, he] using h.apt v hv

lemma Static.offset {d} (h : L.Static d) : (L.offset g).Static d :=
  ⟨h.t₁,h.t₂,h.t₃,h.extra⟩

lemma At.offset {d d'} (h : L.At T d d') : (L.offset g).At T d d' :=
  ⟨h.reads,h.ready,h.t₁,h.t₂,h.t₃,h.power,h.extra⟩

lemma Call.offset {r} {q : l.Quake} {x : q.Pair} (h : L.Call T r q x) :
    (L.offset g).Call T r q (x.offset g) := by
  obtain ⟨A,hp⟩ := h.pose
  refine ⟨h.shape, h.tags, A, hp.lat, hp.aux, ?_⟩
  rw [shifted_offset, toAuto_mul, ←hp.label]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
