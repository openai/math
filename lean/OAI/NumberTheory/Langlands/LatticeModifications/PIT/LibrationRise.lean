module

public import OAI.NumberTheory.Langlands.LatticeModifications.Aglet
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Glide
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.Streams
import OAI.NumberTheory.Langlands.LatticeModifications.Shank
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.Stored.Active

/-!
# Libration (moon vacancy): rising edges

One-colour change of seed by a raw shoot which **glides**. Sufficient
criterion: yearwise a mint or a split wire. This criterion is stable under
tensoring an extra spectator on the right (even unbounded). Ink supplies the
glide. Supports any requested region, not just a fixed ambient one.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace PIT

open Supply
open scoped Ac

variable {I : Type} {M : Machine I} {i : I}

namespace Libration

abbrev Spark (M : Machine I) (i) (a b : Tokens) (X Y : M.N i) :=
  Ent (M.R i) (M.bench i).A ⟨deg a, X⟩ ⟨deg b, Y⟩

inductive Risen (M : Machine I) (i : I) (r : (M.bench i).S.Region) :
    {a b : Tokens} → {X Y : M.N i} → Spark M i a b X Y → Prop where
| seed {a b d : Tokens} (g : EntryCoin M i d)
    (mint : Mint M i d g) (sup : (M.bench i).s.Supports r g)
    (X : M.N i) (e : deg d = deg b - deg a) :
    Risen M i r (a := a) (b := b) ((seedCar M i g X).regrade e)
| wire (a : Tokens) {X Y} (f : (M.bench i).Arr X Y) (sup : (M.bench i).s.Supports r f)
    (g : (M.bench i).Arr Y X)
    (w : f ≫ₐ g = aid _ ∨ g ≫ₐ f = aid _) :
    Risen M i r (a := a) (b := a) (X := X) (Y := Y) (Ent.ofEq _ _ rfl f)

variable {a b : Tokens} {X Y : M.N i} {r : (M.bench i).S.Region}

private theorem supported_regrade {g h} (f : Car (M.R i) (M.bench i).A g X Y) (e : g = h)
    (s : (M.bench i).s.Supports r f.arr) : (M.bench i).s.Supports r (f.regrade e).arr := by
  subst h; exact s

theorem Risen.supported {f : Spark M i a b X Y} (h : Risen M i r f) :
    (M.bench i).s.Supports r f.arr := by
  cases h with
  | seed g mint sup X e =>
    exact supported_regrade _ _ ((Stored.supports_passive ..).seq (sup.wl _))
  | wire f sup g w =>
    exact supported_regrade _ _ (sup.seq (Stored.supports_passive ..))

set_option backward.isDefEq.respectTransparency.types false in
private theorem whisk_seed {d} (g : EntryCoin M i d) (X Z : M.N i) :
    (seedCar M i g X).whiskR Z = seedCar M i g (X ⊗ₒ Z) := by
  apply Car.ext
  simp only [Car.whiskR, Car.whiskL, seedCar, Car.arr_mk]
  streams (M.bench i).A [aid _] <;> strings

theorem Risen.whisk {f : Spark M i a b X Y} (h : Risen M i r f) (Z : M.N i) :
    Risen M i r (a := a) (b := b) (f.whiskR Z) := by
  cases h with
  | seed g mint sup X e =>
    rw [Car.whiskR_regrade, whisk_seed]
    exact .seed g mint sup _ e
  | wire f sup g w =>
    rw [Ent.ofEq, Car.whiskR_regrade, Car.whiskR_pure]
    apply Risen.wire _ _ (sup.wr _) ((M.bench i).A.wr g _)
    rw [← Active.wr_seq, ← Active.wr_seq]
    exact w.imp (fun e => by rw [e, Active.wr_aid]) (fun e => by rw [e, Active.wr_aid])

private def addr (a : Tokens) (X : M.N i) :
    Posture (⟨deg a, X⟩ : Atom (M.N i) Grade) (deg a) X := ⟨rfl, .refl _⟩

theorem seed_writes {d} (g : EntryCoin M i d) (e : deg d = deg b - deg a) (X : M.N i) :
    (⟨rfl, .refl _⟩ : Posture (⟨deg a, X⟩ : Atom (M.N i) Grade) (deg a) X).Writes
      (⟨rfl, .refl _⟩ : Posture (⟨deg b, X⟩ : Atom (M.N i) Grade) (deg b) X)
      (h := deg d) (Payload.carry (M.bench i).A g X)
      ((seedCar M i g X).regrade e) := by
  refine ⟨(add_eq_of_eq_sub' e), ?_⟩
  unfold Posture.write
  congr 1
  apply Car.ext
  simp only [Posture.writeCar, Payload.carry, IsoA.refl, seedCar, Car.arr_mk]
  rw [AF.map_aid, Mor.aid_seq, tMap_aid, Mor.aid_seq]
  change (_ ≫ₐ (M.bench i).A.wr g X) ≫ₐ (M.bench i).F.map (tBraid (M.V i d) X).hom = _
  rw [Mor.seq_assoc, Active.wr_braid, ← Mor.seq_assoc, ← AF.map_seq]
  congr 2
  strings

abbrev sq (f : Spark M i a b X Y) : Mat (M.R i) (M.bench i).A
    (.atom (deg a) X) (.atom (deg b) Y) := fun _ _ => f

private def dial (a) (X : M.N i) :
    Dial M i (.atom (deg a) X) (fun _ : Unit => a) (fun _ => X) :=
  ⟨.refl _, fun _ => addr ..⟩

private def pipe (a : Tokens) (f : (M.bench i).Arr X Y) : Spark M i a a X Y :=
  Ent.ofEq _ _ rfl f

private theorem half {a} (f : (M.bench i).Arr X Y) (g : (M.bench i).Arr Y X)
    (e : f ≫ₐ g = aid _) : (sq (pipe a f)).seq (sq (pipe a g)) = Mat.id _ _ _ := by
  apply Mat.ext
  rintro ⟨⟩ ⟨⟩
  rw [Mat.id_same, Mat.seq_at, Finset.sum_eq_single (show (Pkt.atom (deg a) Y).idx from ())]
  · change Ent.seq (pipe a f) (pipe a g) = _
    rw [pipe, pipe, Ent.ofEq_seq, e]
    rfl
  · rintro ⟨⟩ _ h; exact False.elim (h rfl)
  · simp

theorem Risen.glide {f : Spark M i a b X Y} (h : Risen M i r f) : Glide M i (sq f) := by
  cases h with
  | seed g mint sup X e =>
    left
    exact ⟨_, _, _, _, dial _ _, dial _ _, fun _ => g, fun _ => mint,
     ⟨fun _ => seed_writes g e _, by rintro ⟨⟩ ⟨⟩ h; exact False.elim <| h rfl⟩⟩
  | wire f sup g w =>
    right
    exact ⟨sq (pipe _ g), w.imp (half f g) (half g f)⟩

end Libration

variable {U : UFrame I} {r : Region M}
namespace Shoot

variable {a b : Grain M.N}

structure Rises (U : UFrame I) (r : Region M) (f : Shoot M a b) : Prop where
  width : ∀ᶠ i in U.f, a.year i ≤ b.year i
  risen : ∀ᶠ i in U.f, Libration.Risen M i (r i) (a := a.w i) (b := b.w i)
    (X := a.aux i) (Y := b.aux i) (f.val i)

namespace Rises

variable {f : Shoot M a b}

theorem supported (h : f.Rises U r) : ∀ᶠ i in U.f, (M.bench i).s.Supports (r i) (f.val i).arr :=
  h.risen.mono fun _ u => u.supported

theorem legal {H : Hedge M} (h : f.Rises H.st.U r) (g : H.guard = Guard.any M)
    (s : ∀ᶠ i in H.st.U.f, r i ≤ H.region i) : H.Legal f where
  width := h.width
  supports := (h.supported.and s).mono fun _ u => u.1.mono u.2
  accepts := by rw [g]; exact Eventually.of_forall (fun _ => trivial)

/-- For `Shoot.spectate`. -/
theorem spectate (h : f.Rises U r) (Z : ∀ i, M.N i) :
    Rises U r (a := a.wr Z) (b := b.wr Z) (fun i => (f.val i).whiskR (Z i)) where
  width := h.width
  risen := h.risen.mono fun _ u => u.whisk _

/-- For `Shoot.tape`. -/
theorem glides (h : f.Rises U r) :
    Tape.Glides (M := M) (a := a.box) (b := b.box) (fun i _ _ => f.val i) U :=
  h.risen.mono fun _ u => u.glide

end Rises
end Shoot

/-- Zigzag through grain-indexed vertices, with raw rising edges. -/
inductive Libration {V : Type} (U : UFrame I) (r : Region M) (a : V → Grain M.N) (N : V → Prop) :
  V → V → Prop where
| refl {x} : N x → Libration U r a N x x
| step {x y} : N x → N y → (f : Shoot M (a x) (a y)) → f.Rises U r → Libration U r a N x y
| symm {x y} : Libration U r a N x y → Libration U r a N y x
| trans {x y z} : Libration U r a N x y → Libration U r a N y z → Libration U r a N x z

namespace Libration
variable {V V' : Type} {a : V → Grain M.N} {N : V → Prop} {x y : V}

theorem ends (h : Libration U r a N x y) : N x ∧ N y := by
  induction h with
  | refl h => exact ⟨h, h⟩
  | step x y => exact ⟨x, y⟩
  | symm _ h => exact h.symm
  | trans _ _ h k => exact ⟨h.1, k.2⟩

theorem map {b : V' → Grain M.N} {N' : V' → Prop} (h : Libration U r a N x y)
    (e : V → V') (n : ∀ x, N x → N' (e x)) (g : ∀ x, b (e x) = a x) :
    Libration U r b N' (e x) (e y) := by
  induction h with
  | refl u => exact .refl (n _ u)
  | step u v f s =>
    refine (show ∃ f : Shoot M (b _) (b _), _ from ?_).elim (.step (n _ u) (n _ v))
    rw [g, g]
    exact ⟨f, s⟩
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k

end Libration
end PIT

end OAI.NumberTheory.Langlands.LatticeModifications
