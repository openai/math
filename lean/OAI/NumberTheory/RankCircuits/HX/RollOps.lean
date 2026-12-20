/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Roll
public import OAI.NumberTheory.RankCircuits.HX.Leak

/-!
# Roll calculus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} [C.Rolls] {s : Obs G}
variable {A B : kx.Wire} {X Y : C.Obj} {t u : G.R}


namespace Obj.Sub

variable {U V : X.Sub}

theorem roll_leAt : U.roll t ⊆[s] V ↔ U ⊆[s] V.back t := by
  simp [leAt_iff,hx_mem]

theorem roll_le : U.roll t ≤ V ↔ U ≤ V.back t := by
  rw [← leAt_top,roll_leAt,leAt_top]

theorem roll_gc (X : C.Obj) (t : G.R) :
    GaloisConnection (fun U : X.Sub => U.roll t) (fun V => V.back t) :=
  fun _ _ => roll_le

theorem roll_mono (t : G.R) (h : U ≤ V) : U.roll t ≤ V.roll t :=
  (roll_gc X t).monotone_l h

theorem back_mono (t : G.R) (h : U ≤ V) : U.back t ≤ V.back t :=
  (roll_gc X t).monotone_u h

variable (U V)

@[simp] theorem roll_bot : (⊥ : X.Sub).roll t = ⊥ := (roll_gc X t).l_bot
@[simp] theorem back_top : (⊤ : X.Sub).back t = ⊤ := (roll_gc X t).u_top

theorem le_back (t : G.R) : U ≤ U.back t :=
  fun _ _ hx => mem_back.mpr (U.roll_mem t hx)
theorem roll_le_self (t : G.R) : U.roll t ≤ U := roll_le.mpr (U.le_back t)

theorem roll_sup (t : G.R) : (U ⊔ V).roll t = U.roll t ⊔ V.roll t :=
  (roll_gc X t).l_sup
theorem back_inf (t : G.R) : (U ⊓ V).back t = U.back t ⊓ V.back t :=
  (roll_gc X t).u_inf


theorem roll_inf_back (t : G.R) : (U ⊓ V.back t).roll t = U.roll t ⊓ V := by
  ext; simp [hx_mem]
  exact ⟨by rintro ⟨_,⟨h,k⟩,rfl⟩; exact ⟨⟨_,h,rfl⟩,k⟩,
    by rintro ⟨⟨_,h,rfl⟩,k⟩; exact ⟨_,⟨h,k⟩,rfl⟩⟩

theorem back_sup_roll (t : G.R) : (U ⊔ V.roll t).back t = U.back t ⊔ V := by
  ext x; simp only [mem_back,mem_sup,mem_roll]
  constructor
  · rintro ⟨y,hy,_,⟨z,hz,rfl⟩,e⟩
    exact ⟨x-z,by simp [← e,hy],z,hz,sub_add_cancel ..⟩
  · rintro ⟨y,hy,z,hz,rfl⟩
    exact ⟨_,hy,_,⟨z,hz,rfl⟩,by simp⟩

theorem roll_nonpos (h : t ≤ 0) : U.roll t = U := by
  ext; simp [hx_mem,El.roll_nonpos _ h]
theorem back_nonpos (h : t ≤ 0) : U.back t = U := by
  ext; simp [El.roll_nonpos _ h]
@[simp] theorem roll_zero : U.roll 0 = U := U.roll_nonpos le_rfl
@[simp] theorem back_zero : U.back 0 = U := U.back_nonpos le_rfl

theorem roll_roll (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (U.roll t).roll u = U.roll (t+u) := by
  ext; simp [hx_mem,El.roll_roll _ ht hu]


theorem back_back (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (U.back t).back u = U.back (t+u) := by
  ext; simp [El.roll_roll _ hu ht,add_comm]

theorem roll_anti (h : t ≤ u) : U.roll u ≤ U.roll t := by
  rcases le_total t 0 with ht|ht
  · rw [roll_nonpos _ ht]; exact roll_le_self ..
  · rw [← add_sub_cancel t u, ← roll_roll _ ht (sub_nonneg.mpr h)]
    exact roll_le_self ..

theorem back_mono_time (h : t ≤ u) : U.back t ≤ U.back u :=
  roll_le.mp ((roll_anti _ h).trans (roll_le.mpr le_rfl))

theorem leak_roll_le (t : G.R) : (U.roll t).leak (V.roll t) ≤ U.leak V := by
  rw [leak_roll]
  exact leak_anti_right _ (roll_le.mp le_rfl)


theorem leak_back_le (t : G.R) : (U.back t).leak (V.back t) ≤ U.leak V := by
  rw [← leak_roll]
  exact leak_mono_left (roll_le.mpr le_rfl) _

end Obj.Sub

namespace Obj

def rollKer (X : C.Obj) (t : G.R) : X.Sub := (⊥ : X.Sub).back t
def rollIm (X : C.Obj) (t : G.R) : X.Sub := (⊤ : X.Sub).roll t

@[legal] theorem legal_rollKer : Legal (@rollKer G kx C _) := by unfold rollKer; legal
@[legal] theorem legal_rollIm : Legal (@rollIm G kx C _) := by unfold rollIm; legal

@[simp] theorem mem_rollKer {x : X.El s} :
    x ∈ₕ X.rollKer t ↔ x.roll t = 0 := by simp [rollKer]
@[hx_mem] theorem mem_rollIm {x : X.El s} :
    x ∈ₕ X.rollIm t ↔ ∃ y : X.El s, y.roll t = x := by simp [rollIm,hx_mem]
theorem roll_mem_rollIm (x : X.El s) (t : G.R) : x.roll t ∈ₕ X.rollIm t :=
  mem_rollIm.mpr ⟨_,rfl⟩

theorem rollIm_anti (X : C.Obj) (h : t ≤ u) : X.rollIm u ≤ X.rollIm t :=
  Sub.roll_anti _ h
theorem rollKer_mono (X : C.Obj) (h : t ≤ u) : X.rollKer t ≤ X.rollKer u :=
  Sub.back_mono_time _ h


@[simp] theorem rollIm_zero : X.rollIm 0 = ⊤ := by simp [rollIm]
@[simp] theorem rollKer_zero : X.rollKer 0 = ⊥ := by simp [rollKer]

namespace Sub

variable (U : X.Sub) (t : G.R)

theorem roll_top : (⊤ : X.Sub).roll t = X.rollIm t := rfl
theorem back_bot : (⊥ : X.Sub).back t = X.rollKer t := rfl

theorem roll_le_rollIm : U.roll t ≤ X.rollIm t := roll_mono t le_top
theorem rollKer_le_back : X.rollKer t ≤ U.back t := back_mono t bot_le

theorem roll_back : (U.back t).roll t = X.rollIm t ⊓ U := by
  simpa using! roll_inf_back ⊤ U t
theorem back_roll : (U.roll t).back t = X.rollKer t ⊔ U := by
  simpa using! back_sup_roll ⊥ U t

theorem dim_roll : (U.roll t).dim = U.dim - (U ⊓ X.rollKer t).dim := by
  rw [← leak_bot, leak_roll]
  rfl

theorem dim_back : (U.back t).dim = X.dim - (X.rollIm t).leak U := by
  rw [rollIm,leak_roll,leak]; simp

end Sub

theorem dim_rollKer_add_rollIm (X : C.Obj) (t : G.R) :
    (X.rollKer t).dim + (X.rollIm t).dim = X.dim := by
  rw [rollIm,Sub.dim_roll]; simp

end Obj


theorem Descends.hom_roll {f : kx.Arr X.wire Y.wire} (h : Descends X Y f)
    (x : X.El s) (t : G.R) :
    h.hom (x.roll t) = (h.hom x).roll t := by
  induction x using Obj.El.ind; simp

namespace Obj.El

variable (z : (X ×ₕ Y).El s) (t : G.R)

@[simp] theorem fst_roll : (z.roll t).fst = z.fst.roll t := by
  rw [← Hom.fst_apply, ← Hom.fst_apply z]
  exact (Descends.fst X Y).hom_roll z t

@[simp] theorem snd_roll : (z.roll t).snd = z.snd.roll t := by
  rw [← Hom.snd_apply, ← Hom.snd_apply z]
  exact (Descends.snd X Y).hom_roll z t

theorem pair_roll (x : X.El s) (y : Y.El s) :
    (x.pair y).roll t = (x.roll t).pair (y.roll t) := by ext <;> simp

end Obj.El

namespace Hom
open Obj

@[simp] theorem apply_roll (f : X ⟶ₕ Y) (x : X.El s) (t : G.R) :
    f (x.roll t) = (f x).roll t := by
  simpa using f.graph.roll_mem t (x := x.pair (f x)) (by simp)

theorem image_roll (f : X ⟶ₕ Y) (U : X.Sub) (t : G.R) :
    f.image (U.roll t) = (f.image U).roll t := by
  ext; simp [hx_mem]


theorem preimage_back (f : X ⟶ₕ Y) (V : Y.Sub) (t : G.R) :
    f.preimage (V.back t) = (f.preimage V).back t := by
  ext; simp

theorem image_rollIm (f : X ⟶ₕ Y) (t : G.R) :
    f.image (X.rollIm t) = f.range.roll t :=
  f.image_roll ⊤ t

theorem preimage_rollKer (f : X ⟶ₕ Y) (t : G.R) :
    f.preimage (Y.rollKer t) = f.ker.back t :=
  f.preimage_back ⊥ t

theorem apply_mem_rollKer (f : X ⟶ₕ Y) {x : X.El s} (h : x ∈ₕ X.rollKer t) :
    f x ∈ₕ Y.rollKer t := by
  rw [mem_rollKer, ← apply_roll, mem_rollKer.mp h]; simp

theorem apply_mem_rollIm (f : X ⟶ₕ Y) {x : X.El s} (h : x ∈ₕ X.rollIm t) :
    f x ∈ₕ Y.rollIm t := by
  obtain ⟨_,rfl⟩ := mem_rollIm.mp h; rw [apply_roll]; exact roll_mem_rollIm ..

end Hom
end OAI.NumberTheory.RankCircuits.HX
