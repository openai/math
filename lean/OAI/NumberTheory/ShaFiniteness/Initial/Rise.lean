module
public import OAI.NumberTheory.ShaFiniteness.Initial.Play
public import OAI.NumberTheory.ShaFiniteness.Initial.Part
public import OAI.NumberTheory.ShaFiniteness.Initial.SendFull

/-!
# Station representatives of rational operators
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth Square HX

set_option synthInstance.maxSize 4096

variable (u : Play)

def playX (s : Slot) (T : u.d.Bop) : u.z.X s ⟶ₕ u.z.X s :=
  u.z.br s (u.sendB T)

theorem playX_lift (s : Slot) (A : u.d.R) :
    u.playX s (u.d.lift A) = u.z.ver s (u.send A) := by
  rw [playX, Setup.sendB_lift]

variable {s : Slot} (hs : u.z.Live s)
include hs

theorem playX_one : u.playX s 1 = Hom.id _ := by
  rw [playX, Setup.sendB_one]
  exact u.z.br_one hs

theorem playX_add {T U : u.d.Bop} (h : T.Rat) (k : U.Rat) :
    u.playX s (T+U) = u.playX s T + u.playX s U := by
  rw [playX, Setup.sendB_add]
  exact u.z.br_add hs (u.sendB_cheap h) (u.sendB_cheap k)

theorem playX_mul {T U : u.d.Bop} (h : T.Rat) (k : U.Rat) :
    u.playX s (T*U) = (u.playX s T).comp (u.playX s U) := by
  rw [playX, Setup.sendB_mul _ (fun σ => (h σ).supp) (fun σ => (k σ).supp)]
  exact u.z.br_mul hs (u.sendB_cheap h) (u.sendB_cheap k)

theorem playX_full {A : u.d.R} (p : A.Pure) (h : A.Rat u.d.n) (k : IsUnit A) :
    (u.playX s (u.d.lift A)).Bijective := by
  refine u.z.br_full hs (u.sendB_cheap (fun _ => h)) ?_
  intro σ
  rw [u.sendB_lift, Params.vert_apply]
  exact u.send_full p k

theorem playX_res {t} (ht : t ≤ s) {T : u.d.Bop} (h : T.Rat) :
    (u.z.res s t).comp (u.playX s T) = (u.playX t T).comp (u.z.res s t) :=
  u.z.res_br hs ht (u.sendB_cheap h)

omit hs

def playY (s : Slot) (p : Nat.Primes) (m n : Mode) (T : u.d.Bop) :
    u.z.Y s (std p) m ⟶ₕ u.z.Y s (std p) n :=
  u.z.brY s (std p) m n (u.sendB T)

theorem playY_lift (s : Slot) (p : Nat.Primes) (m n : Mode) (A : u.d.R) :
    u.playY s p m n (u.d.lift A) = u.z.verY s (std p) m n (u.send A) := by
  rw [playY, Setup.sendB_lift]

end OAI.NumberTheory.ShaFiniteness.Init.Play
