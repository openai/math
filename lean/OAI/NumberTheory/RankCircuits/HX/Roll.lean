/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.External

/-!
# Rolls
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

/-- A rolling action on an HX system. Times are residue field
elements (clamping negatives to zero). The action on subspaces,
both forward and backward, is legal jointly in time. On *elements*
we do not assume this.

The action takes every subspace into itself; its graph need not
be a subspace. Think of a semilinear shift with image and preimage
operations and rank-nullity. -/
class Rolls {G : Scale} {kx : Sig G} (C : HX G kx) where
  run : ∀ {s A}, C.Pin s A → G.R → C.Pin s A
  push : ∀ {A}, C.Zone A → G.R → C.Zone A
  pull : ∀ {A}, C.Zone A → G.R → C.Zone A → C.Zone A
  -- pull within a specified source zone

  run_nonpos {s A} (x : C.Pin s A) (t) : t ≤ 0 → run x t = x
  run_run {s A} (x : C.Pin s A) (t u) :
    0 ≤ t → 0 ≤ u → run (run x t) u = run x (t+u)
  run_add {s A} (x y : C.Pin s A) (t) : run (x+y) t = run x t + run y t
  act_run {s A B} (f : kx.Arr A B) (x : C.Pin s A) (t) :
    C.act f (run x t) = run (C.act f x) t

  run_mem {s A} (x : C.Pin s A) (t) (U : C.Zone A) :
    x ∈ₕ U → run x t ∈ₕ U

  mem_push {s A} (x : C.Pin s A) (t) (U : C.Zone A) :
    x ∈ₕ push U t ↔ ∃ y ∈ₕ U, run y t = x
  mem_pull {s A} (x : C.Pin s A) (t) (U V : C.Zone A) :
    x ∈ₕ pull U t V ↔ x ∈ₕ U ∧ run x t ∈ₕ V
  dim_pull {A} (t) (U V : C.Zone A) :
    (pull U t V).dim = U.dim - (push U t).leak V

  legal_run (s) (t) : Legal (fun A (x : C.Pin s A) => run x t)
  legal_push : Legal (@push)
  legal_pull : Legal (@pull)

variable {G : Scale} {kx : Sig G} {C : HX G kx} [C.Rolls] {s : Obs G}
variable {A B : kx.Wire} {X Y : C.Obj} {t u : G.R}

namespace Pin

def roll (x : C.Pin s A) (t : G.R) : C.Pin s A := Rolls.run x t

@[legal] theorem legal_roll (t : G.R) :
    Legal (fun A (x : C.Pin s A) => x.roll t) := Rolls.legal_run s t

variable (x y : C.Pin s A)

theorem roll_nonpos (h : t ≤ 0) : x.roll t = x := Rolls.run_nonpos _ _ h
@[simp] theorem roll_zero : x.roll 0 = x := x.roll_nonpos le_rfl

theorem roll_roll (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (x.roll t).roll u = x.roll (t+u) := Rolls.run_run _ _ _ ht hu

variable (t)
@[simp] theorem add_roll : (x+y).roll t = x.roll t + y.roll t := Rolls.run_add ..

@[simp] theorem zero_roll : (0 : C.Pin s A).roll t = 0 := by
  simpa using add_roll (C := C) (A := A) (s := s) (x := 0) (y := 0) t

@[simp] theorem neg_roll : (-x).roll t = -(x.roll t) :=
  eq_neg_of_add_eq_zero_left (by rw [← add_roll]; simp)

@[simp] theorem sub_roll : (x-y).roll t = x.roll t - y.roll t := by
  simp [sub_eq_add_neg]

@[simp] theorem act_roll (f : kx.Arr A B) : C.act f (x.roll t) = (C.act f x).roll t :=
  Rolls.act_run ..

end Pin

namespace Zone

def roll (U : C.Zone A) (t : G.R) : C.Zone A := Rolls.push U t

/-- Restrict U to preimage. -/
def rollPre (U : C.Zone A) (t : G.R) (V : C.Zone A) : C.Zone A := Rolls.pull U t V

@[legal] theorem legal_roll : Legal (@roll G kx C _) := Rolls.legal_push
@[legal] theorem legal_rollPre : Legal (@rollPre G kx C _) := Rolls.legal_pull

variable {U V : C.Zone A} {x : C.Pin s A}

theorem roll_mem (U : C.Zone A) (t : G.R) (h : x ∈ₕ U) : x.roll t ∈ₕ U := Rolls.run_mem _ _ _ h

@[hx_mem] theorem mem_roll :
    x ∈ₕ U.roll t ↔ ∃ y ∈ₕ U, y.roll t = x := Rolls.mem_push ..

@[simp] theorem mem_rollPre :
    x ∈ₕ U.rollPre t V ↔ x ∈ₕ U ∧ x.roll t ∈ₕ V := Rolls.mem_pull ..


theorem dim_rollPre (U : C.Zone A) (t : G.R) (V : C.Zone A) :
    (U.rollPre t V).dim = U.dim - (U.roll t).leak V := Rolls.dim_pull ..

theorem roll_mem_roll (U : C.Zone A) (t : G.R) (h : x ∈ₕ U) :
    x.roll t ∈ₕ U.roll t :=
  mem_roll.mpr ⟨x,h,rfl⟩

theorem roll_le_self (U : C.Zone A) (t : G.R) : U.roll t ≤ U := by
  intro s x hx
  obtain ⟨_,h,rfl⟩ := mem_roll.mp hx
  exact U.roll_mem t h

theorem roll_mono (h : U ≤ V) (t : G.R) : U.roll t ≤ V.roll t := by
  intro s x hx
  obtain ⟨_,h',rfl⟩ := mem_roll.mp hx
  exact V.roll_mem_roll t (h h')

end Zone

namespace Obj.El

def roll (x : X.El s) (t : G.R) : X.El s :=
  Obj.lift (fun p hp => X.view (p.roll t) (X.num.roll_mem t hp))
    (fun _ _ _ _ e => view_eq.mpr (by rw [← Pin.sub_roll]; exact X.den.roll_mem t e)) x

@[simp] theorem view_roll (p : C.Pin s X.wire) (hp : p ∈ₕ X.num) (t : G.R) :
    (X.view p hp).roll t = X.view (p.roll t) (X.num.roll_mem t hp) := rfl


@[legal] theorem legal_roll (t : G.R) :
    Legal (fun (X : C.Obj) (x : X.El s) => x.roll t) := by
  legal_intro I X hX x hx
  obtain ⟨p,hp,k,rfl⟩ := plot_el hx
  simp only [view_roll]; legal

variable (x y : X.El s)

theorem roll_nonpos (h : t ≤ 0) : x.roll t = x := by
  induction x using El.ind; simp [Pin.roll_nonpos _ h]

@[simp] theorem roll_zero : x.roll 0 = x := x.roll_nonpos le_rfl

theorem roll_roll (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (x.roll t).roll u = x.roll (t+u) := by
  induction x using El.ind; simp [Pin.roll_roll _ ht hu]

variable (t)
@[simp] theorem add_roll : (x+y).roll t = x.roll t + y.roll t := by
  induction x using El.ind; induction y using El.ind; simp
@[simp] theorem zero_roll : (0 : X.El s).roll t = 0 := by
  simpa using add_roll (x := (0 : X.El s)) (y := 0) t
@[simp] theorem neg_roll : (-x).roll t = -(x.roll t) := by induction x using El.ind; simp
@[simp] theorem sub_roll : (x-y).roll t = x.roll t - y.roll t := by simp [sub_eq_add_neg]

theorem roll_comm (u : G.R) : (x.roll t).roll u = (x.roll u).roll t := by
  rcases le_total t 0 with h|h
  · simp [roll_nonpos _ h]
  rcases le_total u 0 with k|k
  · simp [roll_nonpos _ k]
  rw [roll_roll _ h k,roll_roll _ k h,add_comm]


end Obj.El

namespace Obj.Sub

def roll (U : X.Sub) (t : G.R) : X.Sub :=
  ⟨U.zone.roll t ⊔ X.den, le_sup_right,
    sup_le ((U.zone.roll_le_self t).trans U.hi) X.le⟩

def back (U : X.Sub) (t : G.R) : X.Sub :=
  ⟨X.num.rollPre t U.zone,
    by intro s x hx; exact Zone.mem_rollPre.mpr ⟨X.le hx,U.lo (X.den.roll_mem t hx)⟩,
    by intro s x hx; exact (Zone.mem_rollPre.mp hx).1⟩

@[legal] theorem legal_roll : Legal (@roll G kx C _) := by unfold roll; legal
@[legal] theorem legal_back : Legal (@back G kx C _) := by unfold back; legal

theorem zone_roll (U : X.Sub) (t : G.R) :
    (U.roll t).zone = U.zone.roll t ⊔ X.den := rfl

theorem zone_back (U : X.Sub) (t : G.R) :
    (U.back t).zone = X.num.rollPre t U.zone := rfl

variable {U V : X.Sub} {x : X.El s}

theorem roll_mem (U : X.Sub) (t : G.R) (h : x ∈ₕ U) : x.roll t ∈ₕ U := by
  obtain ⟨p,k,rfl⟩ := h
  rw [El.view_roll,view_mem]
  exact U.zone.roll_mem t k

theorem roll_mem_roll (U : X.Sub) (t : G.R) (h : x ∈ₕ U) :
    x.roll t ∈ₕ U.roll t := by
  obtain ⟨p,k,rfl⟩ := h
  rw [El.view_roll,view_mem]
  exact (show U.zone.roll t ≤ (U.roll t).zone from le_sup_left)
    (U.zone.roll_mem_roll t k)


@[hx_mem] theorem mem_roll :
    x ∈ₕ U.roll t ↔ ∃ y ∈ₕ U, y.roll t = x := by
  constructor
  · rintro ⟨p,h,rfl⟩
    obtain ⟨q,hq,r,hr,rfl⟩ := Zone.mem_sup.mp
      (show p ∈ₕ U.zone.roll t ⊔ X.den from h)
    obtain ⟨q,k,rfl⟩ := Zone.mem_roll.mp hq
    exact ⟨X.view q (U.hi k),view_mem.mpr k,by simpa⟩
  · rintro ⟨_,h,rfl⟩; exact U.roll_mem_roll t h

@[simp] theorem mem_back : x ∈ₕ U.back t ↔ x.roll t ∈ₕ U := by
  induction x using El.ind with | view p hp => simp [zone_back,hp]

theorem zone_inf_back (U V : X.Sub) (t : G.R) :
    (U ⊓ V.back t).zone = U.zone.rollPre t V.zone := by
  ext; simp [zone_back]; exact fun hx _ => U.hi hx

/-- Quantitative adjunction for rolling. -/
theorem leak_roll (U V : X.Sub) (t : G.R) :
    (U.roll t).leak V = U.leak (V.back t) := by
  rw [← leak_zone, zone_roll, Zone.leak_eq, sup_assoc, sup_eq_right.mpr V.lo]
  simp [-zone_inf,leak,dim,zone_inf_back, Zone.dim_rollPre, Zone.leak_eq]

end Obj.Sub
end OAI.NumberTheory.RankCircuits.HX
