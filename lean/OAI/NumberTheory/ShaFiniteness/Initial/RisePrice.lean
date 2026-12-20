module
public import OAI.NumberTheory.ShaFiniteness.Initial.RiseRange
public import OAI.NumberTheory.RankCircuits.Square.STA.Width

/-!
# Endpoint price on vertical operators
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

variable (u : Play)

theorem vertical_price (s : Stamp) {A : u.d.R} (h : A.Good u.d.n) (x y : ℝ)
    (w : x + A.cost u.d.n ≤ y) :
    (u.z.slot (lip s) (std x) .canon).pole (u.z.slot (lip s) (std y) .canon)
      (u.playX (lip s) (u.d.lift A)) ≤ₐ[2] (0 : u.z.G.R) := by
  rw [u.playX_lift]
  let a := u.z.ht (u.send A)
  have ha : a ≤ₐ[2] std (A.cost u.d.n) := u.send_ht h
  have az : 0 ≤ a := u.z.ht_nonneg _
  have ma : u.z.u.Mod (std x + a) := by trop
  have ok : u.z.OK (u.send A) := u.send_ok h.integral
  have p := u.z.slot_ver (x := std x) (u.lip_mod s) (by trop) ma
    u.z.worn_canon u.z.worn_canon ok (.of_le le_rfl) (fun _ _ => ok.flies ..)
  have q := (u.z.slot_price_width (y := std y) (u.lip_live s) ma (by trop)
    u.z.worn_canon).comp p
  rw [Hom.id_comp, zero_add] at q
  have hw := (((HasSt.of_std x).add (HasSt.of_std _)).le (HasSt.of_std y)).mp w
  rw [show (lip s).nu = std s.nu by standardize; rfl] at q
  rtrop only [q.pole,hw,ha]

end OAI.NumberTheory.ShaFiniteness.Init.Play
