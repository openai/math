/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.HX.Iso

public import OAI.NumberTheory.RankCircuits.MW.Cabinet.Quiet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Cabinet

open Square NSA Growth
open scoped Igneous

set_option synthInstance.maxSize 4096

variable (C : Cabinet)

open HX HX.Obj

private abbrev read (s : Slot) (x : C.Line) : (C.z.X s).End := C.z.ver s (C.mat x)

open Classical in
@[no_expose] private def must (s : Slot) (x : C.Line) : (C.z.X s).Aut :=
  if h : C.z.Live s ∧ C.Bright x ∧ C.z.price (C.mat x) ≤ C.z.d.v then
    ⟨C.read s x, C.z.ver_full h.1 (by trop only [h.2.2]) h.2.1.full⟩
  else 1

@[legal] theorem legal_bright : Legal C.Bright := by
  legal_intro I x hx
  obtain ⟨x,rfl⟩ := hx.internal
  apply (plot_prop _).mpr
  unfold IsPredicate
  standardize
  exact ⟨_,fun _ => Iff.rfl⟩

@[local legal] private theorem legal_must : Legal C.must := by unfold must read; legal

/-- Spectral action for arrays with pointwise reasonable prices. -/
@[no_expose] def listen (s : Slot) (x : C.Line) : (C.z.X s).End :=
  (C.must s (C.mask x)).symm.hom * C.read s (C.mask x * x)

@[legal] theorem legal_listen : Legal C.listen := by unfold listen read; legal

/-- Spectral iso for unit-valued arrays with pointwise reasonable prices. -/
@[no_expose] def play (s : Slot) (x : C.Line) : (C.z.X s).Aut :=
  (C.must s (C.mask x)).symm * C.must s (C.mask x * x)

@[legal] theorem legal_play : Legal C.play := by unfold play; legal

variable {C} {s : Slot} (l : C.z.Live s) {x y : C.Line}
include l


private theorem must_hom (h : C.Clear x) (n : C.Bright x) :
    (C.must s x).hom = C.read s x := by
  rw [must,dite_eq_left ⟨l,n,by trop⟩]

private theorem mul (hx : C.Clear x) (hy : C.Clear y) :
    C.read s (x*y) = C.read s x * C.read s y := by
  unfold read; rw [mat_mul]; exact C.z.ver_mul l (by trop) (by trop)

private theorem comm (hx : C.Clear x) (hy : C.Clear y) :
    C.read s x * C.read s y = C.read s y * C.read s x := by
  rw [← mul l hx hy, ← mul l hy hx,show x*y = y*x by standardize; exact mul_comm ..]

private theorem unit (h : C.Clear x) (n : C.Bright x) :
    IsUnit (C.read s x) :=
  Hom.isUnit_iff.mpr (C.z.ver_full l (by trop) n.full)

variable [PlaceAPI]

theorem play_hom (h : C.Soft x) (n : C.Bright x) : (C.play s x).hom = C.listen s x := by
  rw [play,listen,Iso.hom_mul,must_hom l h.reads.num (h.reads.bright.mul n)]

private theorem raw (h : C.Soft x) :
    C.read s (C.mask x) * C.listen s x = C.read s (C.mask x*x) := by
  rw [listen, ← must_hom l h.reads.den h.reads.bright]
  ext; simp

private theorem rel {a b : C.Line} (h : C.Soft x) (pa : C.Clear a) (pb : C.Clear b) (e : a*x = b) :
    C.read s a * C.listen s x = C.read s b := by
  apply (unit l h.reads.den h.reads.bright).mul_right_inj.mp
  rw [← mul_assoc,comm l h.reads.den pa,mul_assoc,raw l h, ← mul l pa h.reads.num,
    ← mul l h.reads.den pb, ← e,
    show a*(C.mask x*x) = C.mask x*(a*x) by standardize; ac_rfl]

theorem listen_mul (hx : C.Soft x) (hy : C.Soft y) :
    C.listen s (x*y) = C.listen s x * C.listen s y := by
  have d := hx.reads.den.mul hy.reads.den
  apply (unit l d (hx.reads.bright.mul hy.reads.bright)).mul_right_inj.mp
  rw [rel l (hx.mul hy) d (hx.reads.num.mul hy.reads.num) (by standardize; ac_rfl),
      ← mul_assoc,rel l hx d (hx.reads.num.mul hy.reads.den) (by standardize; ac_rfl),
      rel l hy (hx.reads.num.mul hy.reads.den) (hx.reads.num.mul hy.reads.num)
        (by standardize; ac_rfl)]


theorem listen_add (hx : C.Soft x) (hy : C.Soft y) :
    C.listen s (x+y) = C.listen s x + C.listen s y := by
  have d := hx.reads.den.mul hy.reads.den
  have a := hx.reads.num.mul hy.reads.den
  have b := hx.reads.den.mul hy.reads.num
  apply (unit l d (hx.reads.bright.mul hy.reads.bright)).mul_right_inj.mp
  rw [rel l (hx.add hy) d (a.add b) (by standardize; ring),
      mul_add,rel l hx d a (by standardize; ring),rel l hy d b (by standardize; ring)]
  unfold read
  rw [mat_add]; exact C.z.ver_add l (by trop only [a]) (by trop only [b])

theorem listen_ver (h : C.Soft x) (m : C.z.Cheap (C.mat x)) :
    C.listen s x = C.z.ver s (C.mat x) := by
  apply (unit l h.reads.den h.reads.bright).mul_right_inj.mp
  rw [raw l h]
  unfold read; rw [mat_mul]; exact C.z.ver_mul l (by trop only [h.reads.den]) m

theorem listen_zero : C.listen s 0 = 0 := by
  rw [listen_ver l C.quiet_zero (by rw [mat_zero]; trop),mat_zero,C.z.ver_zero l]

theorem listen_one : C.listen s 1 = 1 := by
  rw [listen_ver l C.quiet_one (by rw [mat_one]; trop),mat_one]
  exact C.z.ver_one l


theorem listen_const {a} (h : C.u.Mod (Tariff.logHt a / C.n)) :
    C.listen s (C.const a) = C.z.ver s (C.z.scalar a) := by
  rw [listen_ver l (C.quiet_const h) (by trop only [C.clear_const h]),mat_const]

theorem listen_neg (hx : C.Soft x) : C.listen s (-x) = -C.listen s x := by
  rw [eq_neg_iff_add_eq_zero, ← listen_add l hx.neg hx,show -x+x = 0 by standardize; simp,listen_zero l]

theorem listen_sub (hx : C.Soft x) (hy : C.Soft y) :
    C.listen s (x-y) = C.listen s x - C.listen s y := by
  rw [show x-y = x + -y by standardize; rw [sub_eq_add_neg],
    listen_add l hx hy.neg,listen_neg l hy,sub_eq_add_neg]

theorem comm_listen (hx : C.Soft x) (hy : C.Soft y) :
    Commute (C.listen s x) (C.listen s y) := by
  unfold Commute SemiconjBy
  rw [← listen_mul l hx hy, ← listen_mul l hy hx,
    show x*y = y*x by standardize; rw [mul_comm]]

structure Works (C : Cabinet) (x : C.Line) : Prop where
  soft : C.Soft x
  bright : C.Bright x

section
omit l [PlaceAPI]
theorem Works.mul (hx : C.Works x) (hy : C.Works y) : C.Works (x*y) :=
  ⟨hx.soft.mul hy.soft,hx.bright.mul hy.bright⟩


theorem works_one (C : Cabinet) : C.Works 1 := ⟨C.quiet_one,C.bright_one⟩

theorem Works.inv (hx : C.Works x) : C.Works x⁻¹ := ⟨hx.soft.inv,hx.bright.inv⟩
end

theorem Works.sound (hx : C.Works x) : (C.play s x).hom = C.listen s x := play_hom l hx.soft hx.bright

theorem play_one : C.play s 1 = 1 :=
  Iso.hom_injective ((C.works_one.sound l).trans (listen_one l))

theorem play_mul (hx : C.Works x) (hy : C.Works y) :
    C.play s (x*y) = C.play s x * C.play s y := by
  apply Iso.hom_injective
  rw [Iso.hom_mul, hx.sound l, hy.sound l,(hx.mul hy).sound l]; exact listen_mul l hx.soft hy.soft

theorem play_inv (hx : C.Works x) : C.play s (x⁻¹) = (C.play s x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← play_mul l hx.inv hx,hx.bright.inv_mul,play_one l]

theorem comm_play (hx : C.Works x) (hy : C.Works y) : Commute (C.play s x) (C.play s y) := by
  unfold Commute SemiconjBy
  rw [← play_mul l hx hy, ← play_mul l hy hx,show x*y = y*x by standardize; rw [mul_comm]]
