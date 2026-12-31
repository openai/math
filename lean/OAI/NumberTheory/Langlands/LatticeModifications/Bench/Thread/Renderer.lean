module

public import OAI.NumberTheory.Langlands.UFrame.StorageUltra
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread
public import OAI.NumberTheory.Langlands.Active.Vault
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Rendering thread arrows into the target action -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread

open scoped Ac
open Active Filter

variable {I : Type} (U : UFrame I) (B : I → Bench)

abbrev rooms := U.store fun i => (B i).S

variable {U B}
section
variable {x y z : thread U B}

def Supported (r : ∀ i, (B i).S.Region) (f : Arr x y) : Prop :=
  ∀ᶠ i in U.f, (B i).s.Supports (r i) (f i)

-- x y implicit inference issue: Arr x y unifies via projections x.1 ...
def thenDo (f : Arr x y) (g : Arr y z) : Arr x z := fun i => f i ≫ₐ g i
def right (f : Arr x y) (z) : Arr (x ⊗ₒ z) (y ⊗ₒ z) :=
  fun i => (B i).A.wr (f i) (z.1 i)
def left (x) (f : Arr y z) : Arr (x ⊗ₒ y) (x ⊗ₒ z) :=
  fun i => (B i).A.wl (x.1 i) (f i)

end
variable {A C : Ac.{0}} [Tensor A] {F : AF A C}

structure Renderer (U : UFrame I) (B : I → Bench) (F : AF A C) where
  via : TFun (thread U B) A
  showArr {x y} : Arr x y → Mor (F (via x)) (F (via y))

namespace Renderer
variable (R : Renderer U B F) (D : Active F)

abbrev clasp (x y) := F.map (R.via.mul x y).hom

structure Genuine : Prop where
  same {x y} {f g : Arr x y} : (∀ᶠ i in U.f, f i = g i) → R.showArr f = R.showArr g
  seq {x y z} (f : Arr x y) (g : Arr y z) :
    R.showArr (thenDo f g) = R.showArr f ≫ₐ R.showArr g
  passive {x y} (f : Mor x y) : R.showArr (wire f) = F.map (R.via.map f)
  right_sq {x y} (f : Arr x y) (z) :
    D.wr (R.showArr f) (R.via z) ≫ₐ R.clasp y z = R.clasp x z ≫ₐ R.showArr (right f z)

variable {D}

structure Clear (V : D.Vault (rooms U B)) (rank : A → ℝ) : Prop extends R.Genuine D where
  deep : V.Deep rank
  rank_nn (a) : 0 ≤ rank a
  weight (x) : rank (R.via x) = wt x
  holds {x y r} {f : Arr x y} : Supported r f → V.holds (U.cls r) (R.showArr f)
  lift {x y r} (h : (rooms U B).Bank (U.cls r)) {g : Mor (F (R.via x)) (F (R.via y))} :
    V.holds (U.cls r) g → ∃ f : Arr x y, Supported r f ∧ R.showArr f = g

lemma Clear.spans {V : D.Vault (rooms U B)} {rank}
    (h : R.Clear V rank) (a) : ∃ x, rank a = rank (R.via x) := by
  obtain ⟨x,e⟩ := width U B _ (h.rank_nn a)
  exact ⟨x, by rw [h.weight,e]⟩

variable {x y z : thread U B}
/-- Render passive stage movement leaving the actor. -/
def pass (a) (e : IsoA (x ⊗ₒ a) y) :=
  (R.via.mul x a).trans (R.via.iso e)

namespace Genuine
variable {R} (h : R.Genuine D)
include h

lemma pass_hom {a} (e : IsoA (x ⊗ₒ a) y) :
    F.map (R.pass a e).hom = R.clasp x a ≫ₐ R.showArr (wire e.hom) := by
  rw [h.passive,pass,IsoA.trans_hom,AF.map_seq]
  rfl

lemma left_sq (x) (f : Arr y z) :
    D.wl (R.via x) (R.showArr f) ≫ₐ R.clasp x z =
      R.clasp x y ≫ₐ R.showArr (left x f) := by
  have g : left x f = thenDo (wire (tBraid x y).hom)
      (thenDo (right f x) (wire (tBraid x z).inv)) := rfl
  have b := R.via.braid x z
  have u : (tBraid (R.via x) (R.via z)).inv ≫ₐ (R.via.mul x z).hom =
      (R.via.mul z x).hom ≫ₐ R.via.map (tBraid x z).inv := by
    apply (tBraid (R.via x) (R.via z)).hom_isIso.cancel_left.mp
    rw [raₐ% IsoA.hom_inv, ← raₐ% b, ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.seq_aid]
  rw [Active.wl, g, h.seq, h.seq, h.passive, h.passive]
  unfold clasp
  rw [Mor.seq_assoc,Mor.seq_assoc, ← AF.map_seq,u,AF.map_seq]
  have w := h.right_sq f x
  unfold clasp at w
  rw [raₐ% w, ← raₐ% AF.map_seq, ← R.via.braid, raₐ% AF.map_seq]

variable {a b w : thread U B}

lemma swap {f : Arr x y} {e : IsoA (x ⊗ₒ a) z}
    {d : IsoA (y ⊗ₒ a) w} {g : Arr z w}
    (s : ∀ᶠ i in U.f,
      right f a i ≫ₐ wire d.hom i = wire e.hom i ≫ₐ g i) :
    D.wr (R.showArr f) (R.via a) ≫ₐ F.map (R.pass a d).hom =
      F.map (R.pass a e).hom ≫ₐ R.showArr g := by
  rw [h.pass_hom,h.pass_hom,raₐ% h.right_sq,Mor.seq_assoc,← h.seq,← h.seq]
  exact congrArg _ (h.same s)

lemma cross {f : Arr a b} {e : IsoA (x ⊗ₒ a) z}
    {d : IsoA (x ⊗ₒ b) w} {g : Arr z w}
    (s : ∀ᶠ i in U.f,
      left x f i ≫ₐ wire d.hom i = wire e.hom i ≫ₐ g i) :
    D.wl (R.via x) (R.showArr f) ≫ₐ F.map (R.pass b d).hom =
      F.map (R.pass a e).hom ≫ₐ R.showArr g := by
  rw [h.pass_hom,h.pass_hom,raₐ% h.left_sq,Mor.seq_assoc,← h.seq,← h.seq]
  exact congrArg _ (h.same s)

omit h in
lemma unit (R : Renderer U B F) (D : Active F) (x) :
    D.wl (R.via x) (F.map R.via.unit.hom) ≫ₐ F.map (R.pass _ (tRUnit x)).hom =
      F.map (tRUnit _).hom := by
  rw [Active.wl_passive,pass,IsoA.trans_hom,← AF.map_seq]
  exact congrArg F.map (R.via.runit x)

lemma enter {p : In F (R.via a)} {f : Arr (tUnit _) a}
    (ep : R.showArr f = F.map R.via.unit.inv ≫ₐ p)
    {d : IsoA (x ⊗ₒ a) w} {g : Arr x w}
    (s : ∀ᶠ i in U.f,
      left x f i ≫ₐ wire d.hom i = wire (tRUnit x).hom i ≫ₐ g i) :
    R.showArr g = D.headIn _ p ≫ₐ F.map (R.pass a d).hom := by
  apply (F.map_isIso (tRUnit (R.via x)).hom_isIso).cancel_left.mp
  rw [headIn,Mor.seq_assoc,← raₐ% AF.map_seq,IsoA.hom_inv,AF.map_aid,Mor.aid_seq,
    ← unit R D x,Mor.seq_assoc,← h.cross s,← raₐ% Active.wl_seq,
    ep,← raₐ% AF.map_seq,IsoA.hom_inv,AF.map_aid,Mor.aid_seq]

lemma out {p : Out F (R.via a)} {f : Arr a (tUnit _)}
    (ep : R.showArr f = p ≫ₐ F.map R.via.unit.hom)
    {e : IsoA (x ⊗ₒ a) w} {g : Arr w x}
    (s : ∀ᶠ i in U.f,
      left x f i ≫ₐ wire (tRUnit x).hom i = wire e.hom i ≫ₐ g i) :
    R.showArr g = F.map (R.pass a e).inv ≫ₐ D.headOut _ p := by
  apply (F.map_isIso (R.pass a e).hom_isIso).cancel_left.mp
  rw [← raₐ% AF.map_seq,IsoA.hom_inv,AF.map_aid,Mor.aid_seq,← h.cross s,ep,
    Active.wl_seq,Mor.seq_assoc,unit,headOut]

end Genuine
end Renderer
end OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread
