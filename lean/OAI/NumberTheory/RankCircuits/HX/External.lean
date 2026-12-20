/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Sub

/-!
# External maps

When an internal wire map respects numerator and denominator it
yields a map on elements, with image and preimage operations satisfying
rank-nullity. Later this forms a morphism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {X Y Z : C.Obj}

open Obj

/-- The wire map restricts and descends. -/
structure Descends (X Y : C.Obj) (f : kx.Arr X.wire Y.wire) : Prop where
  num_image : X.num.image f ≤ Y.num
  den_image : X.den.image f ≤ Y.den

namespace Descends

variable {f : kx.Arr X.wire Y.wire} {p : C.Pin s X.wire}

theorem num (h : Descends X Y f) (hp : p ∈ₕ X.num) : C.act f p ∈ₕ Y.num :=
  h.num_image (Zone.act_mem_image _ hp)

theorem den (h : Descends X Y f) (hp : p ∈ₕ X.den) : C.act f p ∈ₕ Y.den :=
  h.den_image (Zone.act_mem_image _ hp)

theorem mk' (hn : ∀ ⦃p : C.Pin ⊤ X.wire⦄, p ∈ₕ X.num → C.act f p ∈ₕ Y.num)
    (hd : ∀ ⦃p : C.Pin ⊤ X.wire⦄, p ∈ₕ X.den → C.act f p ∈ₕ Y.den) :
    Descends X Y f :=
  ⟨Zone.image_le_iff.mpr hn, Zone.image_le_iff.mpr hd⟩

theorem id (X : C.Obj) : Descends X X (Knobs.id _) := by apply mk' <;> simp

theorem zero (X Y : C.Obj) : Descends X Y 0 := by apply mk' <;> simp

theorem comp {g : kx.Arr Y.wire Z.wire} (hg : Descends Y Z g) (hf : Descends X Y f) :
    Descends X Z (g.comp f) :=
  mk' (fun _ hp => by rw [act_comp]; exact hg.num (hf.num hp))
    (fun _ hp => by rw [act_comp]; exact hg.den (hf.den hp))

theorem add {g : kx.Arr X.wire Y.wire} (hf : Descends X Y f) (hg : Descends X Y g) :
    Descends X Y (f+g) := by
  apply mk' <;> intro p hp <;> rw [act_add_map]
  · exact Y.num.add_mem (hf.num hp) (hg.num hp)
  · exact Y.den.add_mem (hf.den hp) (hg.den hp)

theorem neg (h : Descends X Y f) : Descends X Y (-f) := by
  apply mk' <;> intro p hp <;> simp
  · exact h.num hp
  · exact h.den hp

theorem sub {g : kx.Arr X.wire Y.wire} (hf : Descends X Y f) (hg : Descends X Y g) :
    Descends X Y (f-g) := sub_eq_add_neg f g ▸ hf.add hg.neg

end Descends

namespace Obj

/-- Define by representatives. -/
def lift {α : Sort*} (g : ∀ p : C.Pin s X.wire, p ∈ₕ X.num → α)
    (h : ∀ p q hp hq, p-q ∈ₕ X.den → g p hp = g q hq) :
    X.El s → α :=
  Quotient.lift (fun p => g p.1 p.2) (by
    intro p q e
    have hv : X.view p.1 p.2 = X.view q.1 q.2 := Quotient.sound e
    exact h _ _ _ _ (view_eq.mp hv))

end Obj

namespace Descends
variable {f : kx.Arr X.wire Y.wire} (h : Descends X Y f)

def act : X.El s → Y.El s :=
  Obj.lift (fun _ hp => Y.view _ (h.num hp)) fun p q _ _ e => by
    rw [view_eq, ← act_sub]
    exact h.den e

@[simp] theorem act_view (p : C.Pin s X.wire) (hp : p ∈ₕ X.num) :
    h.act (X.view p hp) = Y.view (C.act f p) (h.num hp) := rfl

@[legal] theorem legal_act : Legal (@act G kx C s) := by
  legal_intro I X hX Y hY f hf h hh x hx
  obtain ⟨p,hp,k,rfl⟩ := plot_el hx
  simp only [act_view]
  legal

/-- (Low-level) image and preimage operations. -/
def push (U : X.Sub) : Y.Sub :=
  ⟨U.zone.image f ⊔ Y.den, le_sup_right, sup_le
    ((Zone.image_mono f U.hi).trans h.num_image) Y.le⟩

def pull (V : Y.Sub) : X.Sub :=
  ⟨X.num.whereIn f V.zone,
    by
      intro s x hx; rw [Zone.mem_whereIn]
      exact ⟨X.le hx,V.lo (h.den hx)⟩,
    by intro s x hx; exact (Zone.mem_whereIn.mp hx).1⟩

@[legal] theorem legal_push : Legal (@push G kx C) := by unfold push; legal
@[legal] theorem legal_pull : Legal (@pull G kx C) := by unfold pull; legal

@[hx_mem] theorem mem_push {U : X.Sub} {y : Y.El s} :
    y ∈ₕ h.push U ↔ ∃ x ∈ₕ U, h.act x = y := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    change p ∈ₕ U.zone.image f ⊔ Y.den at hp
    obtain ⟨_,ha,q,hq,rfl⟩ := Zone.mem_sup.mp hp
    obtain ⟨p,k,rfl⟩ := Zone.mem_image.mp ha
    exact ⟨X.view p (U.hi k), Sub.view_mem.mpr k, by simpa⟩
  · rintro ⟨_,⟨p,k,rfl⟩,rfl⟩
    rw [act_view, Sub.view_mem]
    exact (show U.zone.image f ≤ (h.push U).zone from le_sup_left) (Zone.act_mem_image f k)

@[simp] theorem mem_pull {V : Y.Sub} {x : X.El s} :
    x ∈ₕ h.pull V ↔ h.act x ∈ₕ V := by
  induction x using El.ind with
  | view p k =>
    rw [Sub.view_mem,act_view,Sub.view_mem]
    simp [pull,k]

theorem dim (U : X.Sub) :
    (U ⊓ h.pull ⊥).dim + (h.push U).dim = U.dim := by
  have e : (U ⊓ h.pull ⊥).zone = U.zone.whereIn f Y.den := by
    ext
    simp [pull]
    exact fun hx _ => U.hi hx
  unfold Sub.dim
  rw [e, Zone.dim_whereIn, Zone.leak_eq]
  change _ + ((U.zone.image f ⊔ Y.den).dim - _) = _
  abel

end Descends
end OAI.NumberTheory.RankCircuits.HX
