module
public import OAI.NumberTheory.RankCircuits.MW.Cabinet.Ratio
public import OAI.NumberTheory.RankCircuits.EC.Paint

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Cabinet

open Square NSA Growth
open scoped Igneous

set_option synthInstance.maxSize 4096

variable (C : Cabinet)


open EC Tariff

abbrev Ink := Hy Z

scoped instance : SMul ℤˢ Ink := ⟨fun n z => ★(n • z)⟩

variable (E : Env)

@[internal] def tint (z : Ink) : ℝˢ := ★(E.height (pr z))

@[internal] def Main (z : Ink) := ★[j := Igneous.job E](pr z ∈ j.main)
@[internal] def Paint (z : Ink) := ★[j := Igneous.job E](pr z ∈ j.paint)
@[internal] def Seed (z : Ink) := ★[j := Igneous.job E](pr z ∈ E.level j.d)

@[internal] def dye (z : Ink) : Card E := ★[j := Igneous.job E](fun x => j.lamp z x.val)

@[scoped trop_trigger tint] theorem tint_nn (z : Ink) : 0 ≤ tint E z := by standardize; exact E.height_nonneg _

@[simp] theorem tint_zero : tint E 0 = 0 := by standardize; simp
@[simp] theorem tint_neg (z : Ink) : tint E (-z) = tint E z := by standardize; simp
theorem tint_add (z w : Ink) : tint E (z+w) ≤ 2*(tint E z + tint E w) := by
  standardize; rw [map_add]; exact E.height_add_le ..
theorem tint_nsmul (j : ℕˢ) (z : Ink) : tint E (j • z) = (j:ℝˢ)^2 * tint E z := by
  standardize; rw [map_nsmul,E.height_nsmul]


theorem tint_zsmul (j : ℤˢ) (z : Ink) : tint E (j • z) = (j:ℝˢ)^2 * tint E z := by
  standardize; rw [map_zsmul,E.height_zsmul]

@[simp] theorem dye_zero : dye E 0 = 1 := by
  standardize; funext x; exact Job.lamp_zero _ (Job.grid_main _ x)

theorem seed_zero : Seed E 0 := by standardize; simp

variable {E} {z w : Ink}

theorem Seed.paint (h : Seed E z) : Paint E z := by
  standardize with h
  exact E.level_mono (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _) h

theorem Paint.main (h : Paint E z) : Main E z := by
  standardize with h; exact Job.paint_main _ h


theorem Seed.add (a : Seed E z) (b : Seed E w) : Seed E (z+w) := by
  standardize with a b; rw [map_add]; exact add_mem a b
theorem Seed.neg (a : Seed E z) : Seed E (-z) := by
  standardize with a; rw [map_neg]; exact neg_mem a
theorem Seed.sub (a : Seed E z) (b : Seed E w) : Seed E (z-w) := by
  standardize with a b; rw [map_sub]; exact sub_mem a b

theorem Paint.add (a : Paint E z) (b : Paint E w) : Paint E (z+w) := by
  standardize with a b; rw [map_add]; exact add_mem a b
theorem Paint.neg (a : Paint E z) : Paint E (-z) := by
  standardize with a; rw [map_neg]; exact neg_mem a
theorem Paint.sub (a : Paint E z) (b : Paint E w) : Paint E (z-w) := by
  standardize with a b; rw [map_sub]; exact sub_mem a b

theorem Main.add (a : Main E z) (b : Main E w) : Main E (z+w) := by
  standardize with a b; rw [map_add]; exact add_mem a b
theorem Main.neg (a : Main E z) : Main E (-z) := by
  standardize with a; rw [map_neg]; exact neg_mem a
theorem Main.sub (a : Main E z) (b : Main E w) : Main E (z-w) := by
  standardize with a b; rw [map_sub]; exact sub_mem a b

theorem Main.ratio (h : Main E z) : Ratio 1 z (dye E z) := by
  standardize with h; exact Job.lamp_ratio _ h

variable (E)

@[internal] def post (t : ℝˢ) : Tariff (Igneous.field E) :=
  ★[j := Igneous.job E](j.postage t)

theorem post_eq (t : ℝˢ) : post E t = arch t + post E 0 := by standardize; simp [Job.postage]

theorem post_nn {t : ℝˢ} (h : 0 ≤ t) : 0 ≤ post E t := by
  standardize with h; exact Job.postage_nonneg _ h

theorem post_zero_tiny : C.G.Tiny ((post C.E 0).deg / C.n) := by
  have p : (post C.E 0).deg ≤ 0 + (Igneous.depthN C.E : ℝˢ)^7 := by
    standardize; exact Job.postage_deg ..
  trop [deg_nn (post_nn C.E le_rfl),C.depth]

@[internal] def lamp (x : C.Loop) (z : Ink) : C.Line := C.draw x (dye C.E z)

theorem sign_lamp (x : C.Loop) (h : Main C.E z) :
    C.Sign (post C.E (tint C.E z)) (C.lamp x z) := by
  standardize with h
  exact fun i => (Job.lamp_stamp _ h (grid_mono (Job.d_dvd _) (x i).property)).cost

theorem price_lamp (x : C.Loop) (h : Main C.E z) :
    C.z.price (C.mat (C.lamp x z)) ≤ₐ[C.G.v] tint C.E z / C.n := by
  have p := (C.sign_lamp x h).price (post_nn _ (tint_nn ..))
  rw [post_eq,deg_add,deg_arch,add_div] at p
  trop only [p,C.post_zero_tiny]

theorem quiet_lamp {g : Scale} (x : C.Loop) (h : Main C.E z)
    (p : g.Mod (tint C.E z / C.n)) : C.Quiet g (C.lamp x z) := by
  refine (C.sign_lamp x h).quiet ?_
  rw [posD_eq (post_nn _ (tint_nn ..)),post_eq,deg_add,deg_arch,add_div]
  trop only [p,C.post_zero_tiny]

theorem works_lamp (x : C.Loop) (h : Main C.E z)
    (p : C.u.Mod (tint C.E z / C.n)) : C.Works (C.lamp x z) :=
  ⟨C.quiet_lamp x h p, h.ratio.bright x⟩

@[simp] theorem lamp_zero (x : C.Loop) : C.lamp x 0 = 1 := by
  rw [lamp,dye_zero]; standardize; rfl
