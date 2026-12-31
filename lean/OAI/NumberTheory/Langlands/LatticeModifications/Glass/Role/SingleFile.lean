module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Playbill

/-!
# Single-file aisles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]

open Crystal
open scoped Classical

lemma Mint.invisible {X : Role U r} {b : Audio f C P v} {N : Stand r.v Z}
    (m : X.Mint b N) {z} (hz : z ∈ N.cone)
    {t u : Tint} (e : ∀ a ∈ X.A, t a = u a) (H) :
    X.board b N t z H = X.board b N u z H := by
  have g (s : Tint) (le : t ⊓ u ≤ s) (h : ∀ a ∈ X.A, s a = (t ⊓ u) a) :
      X.board b N s z H = X.board b N (t ⊓ u) z H := by
    have p := N.goodCone.toWing hz
    apply eq_of_le_of_rk_ge (m.mono le p H)
    rw [m.scale _ p, m.scale s p, factor, factor, Finset.sum_congr rfl h]
  exact (g t inf_le_left (fun _ ha => by simp [e _ ha])).trans
    (g u inf_le_right (fun _ ha => by simp [e _ ha])).symm

variable {k : ℕ} {N : Stand r.v {k}} {h : Theater N v} {c : Cast {k}}
    {X : Role U r} {b : Audio f C P v}

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma lead_only (c : Cast {k}) (q) :
    c.tint q = Glass.cheap (c.lead (one k)) (q (one k)) := by
  ext a
  by_cases e : a = c.lead (one k)
  · subst a
    simp [Cast.active, Glass.cheap]
  · have u : a ∉ Set.range c.embed := by
      rintro ⟨i, rfl⟩
      exact e (congrArg c.lead (Subsingleton.elim ..))

    rw [Cast.tint, voice_else _ _ _ u, Glass.cheap, Pi.single_eq_of_ne e]
    rfl

abbrev boardMark (N : Stand r.v {k}) (X : Role U r) (b : Audio f C P v) :=
  X.mark b (N.atSlot (one k))

lemma board_only (X : Role U r) (b : Audio f C P v) (N : Stand r.v {k}) (s) (z) :
    X.board b N s z = boardMark N X b s (only z) := by
  rw [boardMark, mark, solo_only, stand_only]

lemma board_single (m : X.Mint b N) (e : X.A.slots = {k}) {t s : Tint}
    (eq : ∀ a : Badge, a.slot = k → t a = s a)
    {z} (hz : z ∈ N.cone) (H) :
    X.board b N t z H = boardMark N X b s (only z) H := by
  rw [← board_only]
  exact m.invisible hz (fun a ha => eq a <| Finset.mem_singleton.mp <| e ▸
    show a.slot ∈ X.A.slots from Finset.mem_image_of_mem _ ha) H

abbrev singleFile (T : X.Tickets b (h.hall (one k)).Seat) : X.Tickets b h.Seat :=
  fun i s => T i (s (one k))

omit [Serre.Available] in
lemma batch_single (w : h.Wave) (c : Cast {k}) (T : X.Tickets b (h.hall (one k)).Seat) :
    w.batch c (singleFile T) = (w (one k)).batch (c.lead (one k)) T := by
  funext i
  have e (s : h.Seat i) : w.grad c (singleFile T) i s =
      (w (one k)).grad (c.lead (one k)) T i (s (one k)) := by
    rw [Theater.Wave.grad, lead_only, lead_only]
    rfl
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    rw [e]
    exact Finset.le_sup (Fintype.mem_piFinset.mp hs _)
  · apply Finset.sup_le
    intro u hu
    let s : h.Seat i := fun j => (Subsingleton.elim (one k) j).rec u
    have hs : s ∈ w.seats i := Fintype.mem_piFinset.mpr (fun j => by
      obtain rfl : j = one k := Subsingleton.elim ..
      exact hu)
    exact (e s).ge.trans (Finset.le_sup hs)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
