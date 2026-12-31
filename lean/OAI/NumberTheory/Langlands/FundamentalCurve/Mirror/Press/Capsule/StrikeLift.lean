module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule.Strike
import OAI.NumberTheory.Langlands.Recording.Matched
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Transport local strike returns to bursts on the full slot

Pair-to-slot. Amplify left/right strikes separately so that the
slot seed doesn't depend on the matching permutation. Returns at the
pot lift to this seed through the assembled pair incidence.
Use naturality to move the active lift through amplification, and
the focus-slot rule for Bursts (`Burst.lifts_all`) with a read section
at every idle pair.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule

open CategoryTheory.Langlands

open scoped Ac
open Recording

variable {τ : Type} {N C : Ac.{0}} [Tensor N] [Tensor C]
variable {J : Type} [Fintype J]

variable {u : Capsule τ N} (f : TFun N C) {n d : ℕ}

/-- Amplify a pot burst for this layout. -/
def folded (b : J → Bool) (w : Burst τ (u.pot b) n) : Burst τ (u.pot' f b) n :=
  (w.map f.toAF).pull (u.fold f b)

lemma folded_all (b : J → Bool) (post : ∀ i, Burst τ (u.layers.obj (b i)) n) :
    folded (u := u) f b (.all post) = .all (fun i => (post i).map f.toAF) := by
  apply Burst.ext
  funext k t
  change (u.fold f b).hom ≫ₐ f.map _ ≫ₐ (u.fold f b).inv = _
  rw [← Mor.seq_assoc]
  symm
  rw [← IsoA.seq_hom_eq_iff]
  exact f.fold_nat (tAll.shape J) (fun i => (post (tAll.index J i)).pulse k t)

namespace Strike

def seed (s : Strike u J d) : Burst τ (u.space f J).slot d :=
  .tensor (.all fun i => (s.l i).map f.toAF) (.all fun i => (s.r i).map f.toAF)

def spoke (s : Strike u J d) (π : Equiv.Perm J) (i : J) :
    Burst τ ((u.space f J).pair i (π i)) d :=
  ((s.l i).map f.toAF).tensor ((s.r (π i)).map f.toAF)

lemma spoke_seed (s : Strike u J d) (π : Equiv.Perm J) (k) (t) :
    (Burst.all (s.spoke f π)).pulse k t ≫ₐ ((u.space f J).pairUp π).inv =
    ((u.space f J).pairUp π).inv ≫ₐ (s.seed f).pulse k t :=
  IsoA.inv_natural (Room.pairUp_nat (A := u.space f J) (B := u.space f J) π
    (fun i => f.map ((s.l i).pulse k t)) (fun i => f.map ((s.r i).pulse k t)))

variable [Abel N] [Measured N] [DecidableEq J]
variable {sg : Signs τ N} {s : Strike u J d} {j : J ⊕ J}
variable {π : Equiv.Perm J} {b : J → Bool}
  {post : ∀ i, Burst τ (u.layers.obj (b i)) n}

attribute [local instance_reducible] Room.via

lemma Receives.tail_lift (h : s.Receives j π b post) (hs : s.Prepared j) (hu : u.Good sg) :
    (s.seed f).Lifts (folded f b (.all post)) (u.tailInc f π b) (u.tailRead f b) := by
  rw [folded_all]
  refine Burst.Lifts.along ?_ _ (s.spoke_seed f π)
  refine Burst.lifts_all (pair π j) ?_ ?_
  · refine (h.lift.map f.toAF).along _ (fun k t => ?_)
    exact f.mul_inv_nat ..
  · intro i hi
    obtain ⟨g, hg⟩ := hu.split (b i)
    refine ⟨?_, by rw [h.idle i hi, Burst.map_idle], f.map g, ?_⟩
    · rw [spoke, (hs.idle π i hi).1, (hs.idle π i hi).2,
        Burst.map_idle, Burst.map_idle, Burst.idle_tensor_idle]
    · rw [← f.map_seq, hg, f.map_aid]

lemma Prepared.one_sector [TensorExact N]
    (hs : s.Prepared j) (hu : u.Good sg) (hsg : Signs.Closed sg)
    (π : Equiv.Perm J) (b : J → Bool) (hn : n = width d (b (pair π j))) :
    ∃ w : Burst τ (u.pot b) n,
      w.Reliable ∧ (∀ i, (u.rate π b).emits (Pi.single j 1) d (w.pulse i)) ∧
      (s.seed f).Lifts (folded f b w) (u.tailInc f π b) (u.tailRead f b) := by
  obtain ⟨post, h⟩ := hs.receives hu hsg π b hn
  exact ⟨.all post, Burst.reliable_all _ h.active h.idle, h.emits,
    h.tail_lift f hs hu⟩

end Strike
end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule
