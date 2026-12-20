/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Prod

/-!
# Additive relations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

namespace Obj.Sub

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {X Y Z : C.Obj}

def dom (R : (X ×ₕ Y).Sub) : X.Sub := (Descends.fst X Y).push R

def range (R : (X ×ₕ Y).Sub) : Y.Sub := (Descends.snd X Y).push R

def inv (R : (X ×ₕ Y).Sub) : (Y ×ₕ X).Sub :=
  ((Descends.snd Y X).pair (Descends.fst Y X)).pull R

/-- Hit Y from 0. -/
def vert (R : (X ×ₕ Y).Sub) : Y.Sub := (Descends.inr X Y).pull R

/-- Reach zero. -/
def ker (R : (X ×ₕ Y).Sub) : X.Sub := (Descends.inl X Y).pull R

def relImage (R : (X ×ₕ Y).Sub) (U : X.Sub) : Y.Sub :=
  (R ⊓ U.prod ⊤).range

def relPreimage (R : (X ×ₕ Y).Sub) (V : Y.Sub) : X.Sub :=
  (R ⊓ (⊤ : X.Sub).prod V).dom

open Descends in
def after (S : (Y ×ₕ Z).Sub) (R : (X ×ₕ Y).Sub) : (X ×ₕ Z).Sub :=
  ((fst X _).pair ((snd Y Z).comp (snd ..))).push
    (((fst X _).pair ((fst Y Z).comp (snd ..))).pull R ⊓
      (snd ..).pull S)

open Descends in
def pair (R : (X ×ₕ Y).Sub) (S : (X ×ₕ Z).Sub) : (X ×ₕ Y ×ₕ Z).Sub :=
  ((fst X _).pair ((fst Y Z).comp (snd ..))).pull R ⊓
    ((fst X _).pair ((snd Y Z).comp (snd ..))).pull S

@[legal] theorem legal_dom : Legal (@dom G kx C) := by unfold dom; legal
@[legal] theorem legal_range : Legal (@range G kx C) := by unfold range; legal
@[legal] theorem legal_inv : Legal (@inv G kx C) := by unfold inv; legal
@[legal] theorem legal_vert : Legal (@vert G kx C) := by unfold vert; legal
@[legal] theorem legal_ker : Legal (@ker G kx C) := by unfold ker; legal
@[legal] theorem legal_relImage : Legal (@relImage G kx C) := by unfold relImage; legal
@[legal] theorem legal_relPreimage : Legal (@relPreimage G kx C) := by unfold relPreimage; legal
@[legal] theorem legal_after : Legal (@after G kx C) := by unfold after; legal
@[legal] theorem legal_pair : Legal (@pair G kx C) := by unfold pair; legal

variable {R : (X ×ₕ Y).Sub} {x : X.El s} {y : Y.El s}

@[hx_mem] theorem mem_dom : x ∈ₕ R.dom ↔ ∃ y, x.pair y ∈ₕ R := by
  simp [dom,hx_mem,El.exists_pair]

@[hx_mem] theorem mem_range : y ∈ₕ R.range ↔ ∃ x, El.pair x y ∈ₕ R := by
  simp [range,hx_mem,El.exists_pair]

@[simp] theorem mem_vert : y ∈ₕ R.vert ↔ El.pair 0 y ∈ₕ R := by simp [vert]
@[simp] theorem mem_ker : x ∈ₕ R.ker ↔ x.pair 0 ∈ₕ R := by simp [ker]

@[simp] theorem mem_inv {z : (Y ×ₕ X).El s} :
    z ∈ₕ R.inv ↔ z.snd.pair z.fst ∈ₕ R := by
  rw [inv, Descends.mem_pull, Descends.pair_act]
  rfl

@[hx_mem] theorem mem_relImage {U : X.Sub} :
    y ∈ₕ R.relImage U ↔ ∃ x ∈ₕ U, x.pair y ∈ₕ R := by
  simp [relImage,hx_mem,and_comm]

@[hx_mem] theorem mem_relPreimage {V : Y.Sub} :
    x ∈ₕ R.relPreimage V ↔ ∃ y ∈ₕ V, x.pair y ∈ₕ R := by
  simp [relPreimage,hx_mem,and_comm]

open Descends in
private theorem act12 (z : (X ×ₕ Y ×ₕ Z).El s) :
    ((fst X _).pair ((fst Y Z).comp (snd ..))).act z = z.fst.pair z.snd.fst := by
  rw [pair_act (fst ..) ((fst Y Z).comp (snd ..)), comp_act (fst Y Z) (snd ..)]; rfl

open Descends in
private theorem act13 (z : (X ×ₕ Y ×ₕ Z).El s) :
    ((fst X _).pair ((snd Y Z).comp (snd ..))).act z = z.fst.pair z.snd.snd := by
  rw [pair_act (fst ..) ((snd Y Z).comp (snd ..)), comp_act (snd Y Z) (snd ..)]; rfl

@[hx_mem] theorem mem_after {S : (Y ×ₕ Z).Sub} {z : (X ×ₕ Z).El s} :
    z ∈ₕ S.after R ↔ ∃ y, z.fst.pair y ∈ₕ R ∧ El.pair y z.snd ∈ₕ S := by
  rw [after, Descends.mem_push]
  simp [act12, act13, El.exists_pair, El.ext_iff]

@[simp] theorem mem_pair {S : (X ×ₕ Z).Sub} {z : (X ×ₕ Y ×ₕ Z).El s} :
    z ∈ₕ R.pair S ↔ z.fst.pair z.snd.fst ∈ₕ R ∧ z.fst.pair z.snd.snd ∈ₕ S := by
  simp [pair, act12, act13]

theorem dim_vert_add_dom (R : (X ×ₕ Y).Sub) :
    R.vert.dim + R.dom.dim = R.dim := by
  have k : R ⊓ (Descends.fst X Y).pull ⊥ = (⊥ : X.Sub).prod R.vert := by
    apply ext
    rw [El.forall_pair]
    intro x y
    by_cases h : x = 0 <;> simp [h]
  simpa [k,dom] using (Descends.fst X Y).dim R

theorem dim_ker_add_range (R : (X ×ₕ Y).Sub) :
    R.ker.dim + R.range.dim = R.dim := by
  have k : R ⊓ (Descends.snd X Y).pull ⊥ = R.ker.prod ⊥ := by
    apply ext
    rw [El.forall_pair]
    intro x y
    by_cases h : y = 0 <;> simp [h]
  simpa [k,range] using (Descends.snd X Y).dim R

/-- No need to saturate the wire domain by the denominator. -/
theorem zone_dom (R : (X ×ₕ Y).Sub) :
    R.dom.zone = R.zone.image (Knobs.fst ..) := by
  change R.zone.image _ ⊔ X.den = _
  apply sup_eq_left.mpr
  intro s x hx
  apply Zone.mem_image.mpr
  exact ⟨x.pair 0, R.lo (by simpa [Obj.prod]), by simp⟩

end Obj.Sub
variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G}

theorem Zone.lift_image {I : NSA.Obj} [Testable I] {A B : I → kx.Wire}
    (U : ∀ i, C.Zone (A i)) (f : ∀ i, kx.Arr (A i) (B i)) (y : ∀ i, C.Pin s (B i))
    (h : ∀ i, y i ∈ₕ (U i).image (f i))
    (hA : Legal A := by legal) (hB : Legal B := by legal)
    (hU : Legal U := by legal) (hf : Legal f := by legal) (hy : Legal y := by legal) :
    ∃ x : ∀ i, C.Pin s (A i), Legal x ∧ ∀ i, x i ∈ₕ U i ∧ C.act (f i) (x i) = y i := by
  obtain ⟨J,r,t,e⟩ := Testable.exists_retract (A := I)
  obtain ⟨x,hx,g⟩ := C.lift_image
    (A := fun j => A (r j)) (B := fun j => B (r j))
    (U := fun j => U (r j)) (f := fun j => f (r j)) (y := fun j => y (r j))
    (by legal) (by legal) (by legal) (by legal) (by legal) (fun _ => h _)
  let P (k : I → I) := ∃ x : ∀ i, C.Pin s (A (k i)), Legal x ∧
    ∀ i, x i ∈ₕ U (k i) ∧ C.act (f (k i)) (x i) = y (k i)
  have hp : P (fun i => r (t i)) := ⟨fun i => x (t i), by legal,fun i => g _⟩
  rw [funext e] at hp
  exact hp

namespace Obj

variable {I : NSA.Obj} [Testable I] {X Y : I → C.Obj}

theorem lift_view {x : ∀ i, (X i).El s} (hx : Legal x) :
    ∃ p : ∀ i, C.Pin s (X i).wire, Legal p ∧
      ∃ h : ∀ i, p i ∈ₕ (X i).num, x = fun i => (X i).view (p i) (h i) := by
  obtain ⟨p,hp,g⟩ :=
    (legal_family_present_iff (fun i p x => ∃ h, x = (X i).view p h) x).mp hx
  choose h hh using g
  exact ⟨p,hp,h,funext hh⟩

/-- Legal lift: if one can complete `x` to satisfy the relation, one
can do so legally. -/
theorem Sub.lift_dom (R : ∀ i, (X i ×ₕ Y i).Sub) (x : ∀ i, (X i).El s)
    (h : ∀ i, x i ∈ₕ (R i).dom)
    (hX : Legal X := by legal) (hY : Legal Y := by legal)
    (hR : Legal R := by legal) (hx : Legal x := by legal) :
    ∃ y : ∀ i, (Y i).El s, Legal y ∧ ∀ i, (x i).pair (y i) ∈ₕ R i := by
  obtain ⟨p,hp,k,rfl⟩ := lift_view hx
  obtain ⟨z,hz,g⟩ := Zone.lift_image (fun i => (R i).zone)
    (fun i => Knobs.fst ..) p (by simpa [Sub.zone_dom] using h)
  let w (i : I) := (X i ×ₕ Y i).view (z i) ((R i).hi (g i).1)
  refine ⟨fun i => (w i).snd, by unfold w; legal, fun i => ?_⟩
  have e : (w i).fst = (X i).view (p i) (k i) := by
    unfold w
    rw [El.view_fst, view_eq, ← act_fst,(g i).2]
    simp
  dsimp only
  rw [← e, El.eta]
  exact Sub.view_mem.mpr (g i).1

end Obj
end OAI.NumberTheory.RankCircuits.HX
