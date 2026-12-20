module
public import OAI.NumberTheory.ShaFiniteness.Initial.Strip
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Transport

/-!
# Tracking a section shift

Canonical identification between any two strips with the same standard
width. Indeed a narrow-to-wide prefix is an injection (use evaluations)
of equal-volume semistables. This allows us to realize a shift under
standard cost hypotheses by first working on an infinitesimally wider strip.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)


variable {u : Cutting} {x y : ℝˢ}

namespace Strip
variable (X : Strip u x) (Y : Strip u y) {T : u.d.R}

structure Align extends iso : X.B.obj ≅ₒ Y.B.obj where
  integral : X.B.Integral Y.B iso.hom
  eval (s a) : Y.ev s (iso.hom a) = X.ev s a

structure Track (T : u.d.R) (f : X.B.obj ⟶ₒ Y.B.obj) : Prop where
  integral : X.B.Integral Y.B f
  eval (s) : (Y.ev s).comp f = ((u.plate s).vert T).comp (X.ev s)

def vx (A : u.z.mat) :=
  X.link.cold.map Y.link.cold (u.z.vx x y A)

def vy (A : u.z.mat) (v : FinPlace u.d.K) :=
  (X.link.hot v).map (Y.link.hot v) (u.z.vy (std v.1) x y A)

theorem exact_sync {A} (h : u.z.Pass x y A) (v) :
    X.B.Sync Y.B (X.vx Y A) v (X.vy Y A v) :=
  X.link.sync Y.link v ((u.z.sec_arrow h).spec (u.has v.1))

theorem exact_track {A} (h : u.z.Pass x y A) (e : u.send T = A) :
    X.Track Y T (X.vx Y A) where
  integral := X.link.integral Y.link _ (by rtrop only [(u.z.sec_arrow h).pole])
  eval s := by
    change (Y.link.cold.map (u.tile s).cold _).comp (X.link.cold.map Y.link.cold (u.z.vx x y A)) =
      ((u.tile s).cold.map (u.tile s).cold (u.playX _ (u.d.lift T))).comp
        (X.link.cold.map (u.tile s).cold _)
    rw [← RC.Cold.Link.map_comp, ← RC.Cold.Link.map_comp, u.playX_lift,e,
      u.z.ev_vx (u.lip_live s) h]

theorem aligned_of_le (h : x ≤ y) (k : x =ₐ[2] y) : Nonempty (X.Align Y) := by
  have g := X.exact_track Y (X.width.pass Y.width (.of_le h)) u.send_one
  have e (s a) : Y.ev s (X.vx Y 1 a) = X.ev s a := by
    have j := g.eval s; rw [(u.plate s).vert_one] at j
    exact DFunLike.congr_fun j a
  have inj : Function.Injective (X.vx Y 1) := by
    obtain ⟨s,hs⟩ := X.faithful
    exact fun a b h => hs (by rw [← e, ← e, h])
  exact ⟨⟨⟨_, inj, Stage.Obj.Hom.surjective_of_injective inj ((X.vol.eq Y.vol).mpr k)⟩,
    g.integral, e⟩⟩

def Align.refl : X.Align X :=
  ⟨.refl _, X.B.integral_id, fun _ _ => rfl⟩

def Align.flip {X : Strip u x} {Y : Strip u y} (i : X.Align Y) : Y.Align X where
  iso := i.iso.symm
  integral := i.integral.inverse i.iso.symm_apply_apply i.iso.apply_symm_apply (by
    rw [X.semistable.mass, Y.semistable.mass])
  eval s a := (i.eval s _).symm.trans (congrArg (Y.ev s) (i.iso.apply_symm_apply a))

theorem aligned (k : x =ₐ[2] y) : Nonempty (X.Align Y) := by
  rcases le_total x y with h|h
  · exact X.aligned_of_le Y h k
  · exact (Y.aligned_of_le X h k.symm).map Align.flip

namespace Track
variable {X Y}
variable {f : X.B.obj ⟶ₒ Y.B.obj}
    {x' y'} {X' : Strip u x'} {Y' : Strip u y'}

theorem ev_apply (h : X.Track Y T f) (s a) :
    Y.ev s (f a) = (u.plate s).vert T (X.ev s a) :=
  DFunLike.congr_fun (h.eval s) a

theorem post (h : X.Track Y T f) (i : Y.Align Y') : X.Track Y' T (i.hom.comp f) :=
  ⟨i.integral.comp h.integral, fun s => Stage.Obj.Hom.ext (fun a =>
    (i.eval s _).trans (h.ev_apply s a))⟩

theorem sq {g} (h : X.Track Y T f) (k : X'.Track Y' T g)
    (i : X.Align X') (j : Y.Align Y') (a) :
    j.hom (f a) = g (i.hom a) := by
  obtain ⟨s,b⟩ := Y'.faithful
  apply b; rw [j.eval, h.ev_apply, k.ev_apply, i.eval]

end Track

theorem tracking (h : T.Good u.d.n) (k : x + std (T.cost u.d.n) ≤ₐ[2] y) :
    ∃ f, X.Track Y T f := by
  let p := u.z.ht (u.send T)
  have hp : p ≤ₐ[2] std (T.cost u.d.n) := u.send_ht h
  have eq : max y (x+p) =ₐ[2] y := by trop
  obtain ⟨Z⟩ := exists_of u (Y.width.1.trans (le_max_left y (x+p))) (by trop [Y.bdd])
  obtain ⟨i⟩ := Z.aligned Y eq
  exact ⟨_, (X.exact_track Z ⟨X.width,Z.width,u.send_ok h.integral,.of_le (le_max_right ..)⟩ rfl).post i⟩

end Strip

namespace Cutting
open Classical
variable (u : Cutting)

def scroll (T : u.d.R) (w w' : ℝ) :=
  epsilon ((u.band w).Track (u.band w') T)

theorem tracking {T : u.d.R} (h : T.Good u.d.n) {w w' : ℝ} (k : w + T.cost u.d.n ≤ w') :
    (u.band w).Track (u.band w') T (u.scroll T w w') := by
  apply epsilon_spec
  rcases le_total 0 w with h0|h0
  · exact (u.band w).tracking (u.band w') h (.of_le (by
      unfold screen; rw [max_eq_left h0]; standardize; exact k.trans (le_max_left ..)))
  · exact ⟨0, WC.Bundle.integral_zero .., fun s => by rw [u.vanish h0]; simp⟩

end OAI.NumberTheory.ShaFiniteness.Init.Cutting
