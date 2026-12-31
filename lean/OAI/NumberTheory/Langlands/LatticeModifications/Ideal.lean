module

public import OAI.NumberTheory.Langlands.LatticeModifications.CoatDefs
public import OAI.NumberTheory.Langlands.Sq.Sq
public import OAI.NumberTheory.Langlands.LatticeModifications.BenchDefs
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Cost
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Ideals modulo chart errors

To compare coefficients at a reading we can use a *common* low-cut,
i.e. declare two values similar modulo either low cut (sum ideal).
Carrier congruence modulo this cut persists under multiplying into a
new context. For the final positive terms it suffices to estimate
how far apart the low cuts themselves are, not multiplying such an
estimate by dimensions of ambient contexts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
variable [Abel C] {R : Graded N G} {F : AF N C} {a : Active F}
variable {g h k : G} {X Y Z : N}

/-- An active-cylinder ideal in coefficients. `cut X g` is those values
declared zero modulo the G-graded subobject. Conditions ask that
multiplication (by any matrix entry) sends cut to cut, and sends
everything to it when multiplying by an ideal entry. -/
structure Graded.Veil (R : Graded N G) (a : Active F) where
  cut (X : N) (g : G) : Sb (F (X ⊗ₒ R.v g))
  act {g h k : G} {X Y : N} (f : Car R a h X Y) (e : g + h = k)
      {x} : x ∈ cut X g → f.act e x ∈ cut Y k
  null {g h k : G} {X Y : N} (f : Car R a h X Y) (e : g + h = k) :
      (∀ x, f.arr x ∈ cut Y h) → ∀ z, f.act e z ∈ cut Y k
  left {g : G} {X Y : N} (f : Car R a g X Y) (Z : N) :
      (∀ x, f.arr x ∈ cut Y g) → ∀ x, (f.whiskL Z).arr x ∈ cut (Z ⊗ₒ Y) g
  right {g : G} {X Y : N} (f : Car R a g X Y) (Z : N) :
      (∀ x, f.arr x ∈ cut Y g) → ∀ x, (f.whiskR Z).arr x ∈ cut (Y ⊗ₒ Z) g

namespace Graded

section Kernel

variable {S : Graded N G} {π : R.Hom S}

private theorem push_zero_iff {f : Car R a g X Y} :
    f.push π = 0 ↔ ∀ x, f.arr x ∈ (F.map (Y ◁ₐ π.app g)).ker := by
  constructor
  · intro h x
    rw [Mor.mem_ker, ← Mor.seq_apply, ← Car.arr_push, h, Car.arr_zero, Mor.zero_apply]
  · intro h
    apply Car.ext
    exact Mor.ext fun x => by
      rw [Car.arr_push, Car.arr_zero, Mor.seq_apply, Mor.mem_ker.mp (h x), Mor.zero_apply]

/-- Ideal from ordinary quotient (before specialization). -/
def Hom.veil (π : R.Hom S) (a : Active F) : R.Veil a where
  cut X g := (F.map (X ◁ₐ π.app g)).ker
  act f e _ h := by
    rw [Mor.mem_ker, ← Mor.seq_apply, Car.push_act, Mor.seq_apply, Mor.mem_ker.mp h]
    simp
  null f e h z := by
    rw [Mor.mem_ker, ← Mor.seq_apply, Car.push_act, push_zero_iff.mpr h,
      Car.act_zero, Mor.seq_zero, Mor.zero_apply]
  left f Z h := by
    rw [← push_zero_iff, Car.push_whiskL, push_zero_iff.mpr h]
    apply Car.ext
    simp [Car.whiskL]
  right f Z h := by
    rw [← push_zero_iff, Car.push_whiskR, push_zero_iff.mpr h]
    apply Car.ext
    simp [Car.whiskR, Car.whiskL]

end Kernel

end Graded

namespace Car

section
omit [Abel C]

private theorem arr_sub₁ (f f' : Car R a h X Y) :
    (f - f').arr = f.arr - f'.arr := rfl

private theorem act_sub₁ (f f' : Car R a h X Y) (e : g + h = k) :
    (f - f').act e = f.act e - f'.act e := by
  rw [eq_sub_iff_add_eq, ← act_add, sub_add_cancel]

private theorem left_add₁ (f f' : Car R a h X Y) (Z) :
    ((f + f').whiskL Z).arr = (f.whiskL Z).arr + (f'.whiskL Z).arr := by
  rw [whiskL, arr_mk, arr_add, a.wl_add, Mor.add_seq]
  rfl

private theorem right_add₁ (f f' : Car R a h X Y) (Z) :
    ((f + f').whiskR Z).arr = (f.whiskR Z).arr + (f'.whiskR Z).arr := by
  rw [whiskR, arr_mk, left_add₁, Mor.add_seq, Mor.seq_add]
  rfl

end
end Car

namespace Graded.Veil

/-- Carrier congruence. -/
def Near (I : R.Veil a) (f f' : Car R a g X Y) : Prop :=
  ∀ x, f.arr x - f'.arr x ∈ I.cut Y g

variable {I : R.Veil a}

theorem refl (I : R.Veil a) (f : Car R a g X Y) : I.Near f f :=
  fun _ => by simp

namespace Near

variable {f f' : Car R a h X Y}

theorem symm (s : I.Near f f') : I.Near f' f :=
  fun x => by simpa using (I.cut _ _).neg_mem (s x)

theorem trans {f'' : Car R a h X Y} (s : I.Near f f') (t : I.Near f' f'') : I.Near f f'' :=
  fun x => by simpa using (I.cut _ _).add_mem (s x) (t x)

theorem sub (s : I.Near f f') (x) :
    (f - f').arr x ∈ I.cut Y h := by
  rw [Car.arr_sub₁, Mor.sub_apply]
  exact s x

theorem act (s : I.Near f f') (e : g + h = k) {x x'} (hx : x - x' ∈ I.cut X g) :
    f.act e x - f'.act e x' ∈ I.cut Y k := by
  have v := I.act f e hx
  have w := I.null (f - f') e s.sub x'
  rw [Car.act_sub₁, Mor.sub_apply] at w
  simpa using (I.cut _ _).add_mem v w

theorem thenTo {m m' : Car R a g Y Z} (s : I.Near f f') (t : I.Near m m') (e : h + g = k) :
    I.Near (f.thenTo m e) (f'.thenTo m' e) := by
  intro x
  rw [Car.arr_thenTo, Mor.seq_apply, Car.arr_thenTo, Mor.seq_apply]
  exact t.act e (s x)

theorem left (s : I.Near f f') (Z) : I.Near (f.whiskL Z) (f'.whiskL Z) := by
  intro x
  rw [← sub_add_cancel f f', Car.left_add₁, Mor.add_apply, add_sub_cancel_right]
  exact I.left _ _ s.sub x


theorem right (s : I.Near f f') (Z) : I.Near (f.whiskR Z) (f'.whiskR Z) := by
  intro x
  rw [← sub_add_cancel f f', Car.right_add₁, Mor.add_apply, add_sub_cancel_right]
  exact I.right _ _ s.sub x

end Near

/-- All columns into a sum of ranges split (e.g., projectivity condition). -/
def Spleen (F : AF N C) : Prop :=
  ∀ {X Y : N} (f : Mor (F X) (F Y)) (P Q : Sb (F Y)),
    (∀ x, f x ∈ P ⊔ Q) →
    ∃ p q : Mor (F X) (F Y), f = p + q ∧ (∀ x, p x ∈ P) ∧ (∀ x, q x ∈ Q)

private theorem split (hs : Spleen F) (f : Car R a h X Y) {P Q : Sb _}
    (hp : ∀ x, f.arr x ∈ P ⊔ Q) :
    ∃ f₁ f₂ : Car R a h X Y, f = f₁ + f₂ ∧
      (∀ x, f₁.arr x ∈ P) ∧ (∀ x, f₂.arr x ∈ Q) := hs _ _ _ hp

@[instance_reducible]
def plus (hs : Spleen F) (I J : R.Veil a) : R.Veil a where
  cut X g := I.cut X g ⊔ J.cut X g
  act f e _ hh := by
    obtain ⟨x,hx,y,hy,rfl⟩ := Sb.mem_sup.mp hh
    refine Sb.mem_sup.mpr ⟨_,I.act f e hx,_,J.act f e hy,?_⟩
    simp
  null f e h z := by
    obtain ⟨p,q,rfl,hp,hq⟩ := split hs _ h
    rw [Car.act_add, Mor.add_apply]
    exact Sb.mem_sup.mpr ⟨_,I.null p e hp z,_,J.null q e hq z,rfl⟩
  left f Z h x := by
    obtain ⟨p,q,rfl,hp,hq⟩ := split hs _ h
    rw [Car.left_add₁, Mor.add_apply]
    exact Sb.mem_sup.mpr ⟨_,I.left p Z hp x,_,J.left q Z hq x,rfl⟩
  right f Z h x := by
    obtain ⟨p,q,rfl,hp,hq⟩ := split hs _ h
    rw [Car.right_add₁, Mor.add_apply]
    exact Sb.mem_sup.mpr ⟨_,I.right p Z hp x,_,J.right q Z hq x,rfl⟩

def Lifts (F : AF N C) : Prop :=
  ∀ {X Y T : N} (f : Mor (F X) (F Y)) (t : Mor (F T) (F Y)),
    f.range ≤ t.range → ∃ u, u ≫ₐ t = f

variable (R a)

/-- Ingredient checks for an active-cylinder ideal.
We only need generation and a universal multiplication test, both
stable declarations when carried through augmentation or specialization.

`tester` can use empty support arrows when possible; more generally
it is enough to choose them fresh even adaptively.
-/
structure Film where
  cut (X : N) (g : G) : Sb (F (X ⊗ₒ R.v g))
  tester (g : G) {X Y : N} (f : Mor (F X) (F Y)) :
    ∃ (T : N) (t : Mor (F T) (F (R.v g))), a.Commute f t ∧
      ∀ Z, cut Z g = (a.wl Z t).range
  join (X : N) {g h k : G} (e : g + h = k) {x} :
    x ∈ cut (X ⊗ₒ R.v h) g → (F.map (R.join X e)) x ∈ cut X k

variable {R a}

namespace Film

variable (M : Film R a)

theorem wr (f : Mor (F X) (F Y)) {x} (hx : x ∈ M.cut X g) :
    (a.wr f (R.v g)) x ∈ M.cut Y g := by
  obtain ⟨T,t,comm,gen⟩ := M.tester g f
  rw [gen] at hx ⊢
  obtain ⟨u,rfl⟩ := hx
  rw [← Mor.seq_apply, ← comm.eq, Mor.seq_apply]
  exact ⟨_, rfl⟩

theorem left (hf : Lifts F) (f : Car R a g X Y) (Z)
    (h : ∀ x, f.arr x ∈ M.cut Y g) (x) :
    (f.whiskL Z).arr x ∈ M.cut (Z ⊗ₒ Y) g := by
  obtain ⟨T,t,-,gen⟩ := M.tester g f.arr
  obtain ⟨v,hv⟩ := hf f.arr (a.wl Y t) (by rw [← gen]; rintro _ ⟨x,rfl⟩; exact h x)
  have assoc : a.wl Z (a.wl Y t) ≫ₐ F.map (tAssoc Z Y (R.v g)).inv =
      F.map (tAssoc Z Y T).inv ≫ₐ a.wl (Z ⊗ₒ Y) t := by
    apply (F.map_isIso (tAssoc Z Y T).hom_isIso).cancel_left.mp
    rw [← Mor.seq_assoc, ← a.wl_assoc, Mor.seq_assoc, ← AF.map_seq, IsoA.hom_inv,
      AF.map_aid, Mor.seq_aid, ← Mor.seq_assoc, ← AF.map_seq, IsoA.hom_inv,
      AF.map_aid, Mor.aid_seq]
  rw [Car.whiskL, Car.arr_mk, ← hv, a.wl_seq, Mor.seq_assoc, assoc, ← Mor.seq_assoc,
    Mor.seq_apply, gen]
  exact ⟨_,rfl⟩

theorem right (hf : Lifts F) (f : Car R a g X Y) (Z)
    (h : ∀ x, f.arr x ∈ M.cut Y g) (x) :
    (f.whiskR Z).arr x ∈ M.cut (Y ⊗ₒ Z) g := by
  rw [Car.whiskR, Car.arr_mk, Mor.seq_apply, Mor.seq_apply, ← a.wr_passive]
  exact M.wr _ (M.left hf f _ h _)

private theorem swipe (e : g + h = k) (d : h + g = k) (X : N) :
    (tAssoc (R.v g) X (R.v h)).inv ≫ₐ
      (tBraid X (R.v g)).inv ▷ₐ _ ≫ₐ R.join X d =
      (tBraid _ _).hom ≫ₐ R.join X e := by
  apply ((tAssoc (R.v g) X (R.v h)).hom_isIso.cancel_left).mp
  rw [← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq, Graded.join, Graded.join, raₐ% tHexagon,
    ← wl_seq, tBraid_inv, ← R.braid e]

omit [Abel C] in
private theorem act_eq (e : g + h = k) (d : h + g = k) (f : Car R a h X Y) :
    f.act e = (f.whiskR (R.v g)).arr ≫ₐ F.map (R.join Y d) := by
  symm
  rw [Car.whiskR, Car.whiskL, Car.arr_mk, Car.arr_mk]
  simp only [Mor.seq_assoc, ← AF.map_seq]
  rw [swipe e d, AF.map_seq, raₐ% a.wl_braid, ← raₐ% F.map_seq, tSymmetry,
    AF.map_aid, Mor.aid_seq]
  rfl

def veil (hf : Lifts F) : R.Veil a where
  cut := M.cut
  act f e _ h := by
    rw [Car.act, Mor.seq_apply]
    exact M.join _ _ (M.wr _ h)
  null f e h z := by
    rw [act_eq e ((add_comm _ _).trans e), Mor.seq_apply]
    exact M.join _ _ (M.right hf _ _ h _)
  left := M.left hf
  right := M.right hf

end Film
end Graded.Veil
end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Rich

open scoped Ac
open Graded.Veil

variable {B : Bench} {H : Heart} {e : B.Eye H}

theorem lifts (he : e.Rich) : Lifts e.eval := by
  intro _ _ _ f t h
  obtain ⟨u, hu⟩ := he.factor _ _ h
  exact ⟨_, hu⟩

theorem spleen (he : e.Rich) : Spleen e.eval := by
  intro X Y f P Q h
  obtain ⟨p, rfl⟩ := he.range P
  obtain ⟨q, rfl⟩ := he.range Q
  let t : Mor (e.eval (bip Y Y)) _ :=
    e.eval.map bip.fst ≫ₐ e.map p + e.eval.map bip.snd ≫ₐ e.map q
  have hf : f.range ≤ t.range := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨_,⟨y,rfl⟩,_,⟨z,rfl⟩,hz⟩ := Sb.mem_sup.mp (h x)
    exact ⟨(e.eval.map bip.inl) y + (e.eval.map bip.inr) z, by
      rw [show t = _ + _ from rfl, Mor.add_apply, Mor.seq_apply, Mor.seq_apply]
      simpa [← Mor.seq_apply, ← AF.map_seq]⟩
  obtain ⟨u,rfl⟩ := he.lifts _ _ hf
  exact ⟨_,_,Mor.seq_add .., fun _ => by simp; exact ⟨_,rfl⟩, fun _ => by simp; exact ⟨_,rfl⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Rich
