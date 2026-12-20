module
public import OAI.NumberTheory.RankCircuits.Flags.Arena

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Joint

open NSA
variable {g : Scale} {A : Arena g} {V : A.Obj} {X Y : V.Pt} (j : X.Apt Y)
variable {Z U : V.Pt} {a b : g.R} {f k : g.R → g.R → g.R} {p q : g.R → g.R → Prop}

theorem ae_mono (h : j.AE p) (imp : ∀ x y, p x y → q x y) : j.AE q :=
  j.mp h (j.of_all imp)

theorem ae_and : j.AE (fun x y => p x y ∧ q x y) ↔ j.AE p ∧ j.AE q :=
  ⟨fun h => ⟨j.ae_mono h (fun _ _ => And.left), j.ae_mono h (fun _ _ => And.right)⟩,
    fun h => j.mp h.2 (j.ae_mono h.1 (fun _ _ => And.intro))⟩

theorem rep_eq (hf : j.Rep Z f) (hk : j.Rep U k) :
    Z = U ↔ j.AE (fun x y => f x y = k x y) := by
  simp only [le_antisymm_iff,j.ae_and,j.rep_le hf hk,j.rep_le hk hf]

theorem rep_box (a : g.R) (hf : j.Rep Z f) :
    Z.box a ↔ j.AE (fun x y => |f x y| ≤ a) := by
  simp only [Pt.box,abs_le,j.ae_and,j.rep_le (j.rep_const _) hf,j.rep_le hf (j.rep_const _)]

theorem rep_zero : j.Rep 0 (fun _ _ => 0) := j.rep_const _

theorem rep_shift (a : g.R) (hf : j.Rep Z f) :
    j.Rep (Z.shift a) (fun x y => f x y + a) :=
  j.rep_add hf (j.rep_const a)

theorem rep_clip (a : g.R) (hf : j.Rep Z f) :
    j.Rep (Z.clip a) (fun x y => min (max (f x y) (-a)) a) :=
  j.rep_inf (j.rep_sup hf (j.rep_const _)) (j.rep_const _)

theorem rep_seg (t : g.R) (hf : j.Rep Z f) (hk : j.Rep U k) :
    j.Rep (Z.seg U t) (fun x y =>
      (1 - min (max t 0) 1) * f x y + min (max t 0) 1 * k x y) := by
  let s := min (max t 0) 1
  have pos : 0 ≤ s := le_min (le_max_right ..) zero_le_one
  have aux := j.rep_add (j.rep_smul (1-s) hf) (j.rep_smul s hk)
  rw [max_eq_left pos,max_eq_left (sub_nonneg.mpr (min_le_right ..))] at aux
  exact aux

theorem stat_eq (hf : j.Stat a f) (hk : j.Stat b k)
    (h : j.AE (fun x y => f x y = k x y)) : a = b :=
  (j.stat_le hf hk (j.ae_mono h (fun _ _ => Eq.le))).antisymm
    (j.stat_le hk hf (j.ae_mono h (fun _ _ => Eq.ge)))

theorem stat_zero : j.Stat 0 (fun _ _ => 0) := by
  simpa using j.stat_mul 0 j.stat_mass

theorem stat_const (m : V.mass = 1) (t : g.R) : j.Stat t (fun _ _ => t) := by
  simpa only [m,mul_one] using j.stat_mul t j.stat_mass

theorem stat_mul_right (b : g.R) (hf : j.Stat a f) :
    j.Stat (a*b) (fun x y => f x y * b) := by
  simpa only [mul_comm b] using j.stat_mul b hf

theorem stat_div (b : g.R) (hf : j.Stat a f) :
    j.Stat (a/b) (fun x y => f x y / b) := by
  simpa only [div_eq_mul_inv] using j.stat_mul_right b⁻¹ hf

theorem stat_neg (hf : j.Stat a f) : j.Stat (-a) (fun x y => -f x y) := by
  simpa using j.stat_mul (-1) hf

theorem stat_sub (hf : j.Stat a f) (hk : j.Stat b k) :
    j.Stat (a-b) (fun x y => f x y - k x y) := by
  simpa only [sub_eq_add_neg] using j.stat_add hf (j.stat_neg hk)

theorem stat_tr (hf : j.Rep Z f) : j.Stat Z.tr f := by
  simpa only [mul_one,Pt.tr] using j.stat_pair hf (j.rep_const 1)

theorem stat_d (hf : j.Rep Z f) (hk : j.Rep U k) :
    j.Stat (Z.d U ^ 2) (fun x y => (f x y - k x y)^2) := by
  let a := Z.pair Z + U.pair U - 2 * Z.pair U
  have s : j.Stat a (fun x y => (f x y - k x y)^2) := by
    have := j.stat_sub (j.stat_add (j.stat_pair hf hf) (j.stat_pair hk hk))
      (j.stat_mul 2 (j.stat_pair hf hk))
    convert this using 1
    ext
    ring
  have n := j.stat_le j.stat_zero s (j.of_all (fun _ _ => sq_nonneg _))
  change j.Stat (a.sqrt ^ 2) _
  rwa [a.sqrt_props.2,max_eq_left n]

theorem stat_norm (hf : j.Rep Z f) :
    j.Stat (Z.norm ^ 2) (fun x y => f x y ^ 2) := by
  simpa only [sub_zero,Pt.norm] using j.stat_d hf j.rep_zero

private theorem hinge (x y a : g.R) :
    max (x+a) y - y = max (x-y+a) 0 := by
  trop

theorem stat_owe (a : g.R) (hf : j.Rep Z f) (hk : j.Rep U k) :
    j.Stat (Z.owe U a) (fun x y => max (f x y - k x y + a) 0) := by
  simpa only [hinge,Pt.owe] using
    j.stat_sub (j.stat_tr (j.rep_sup (j.rep_shift a hf) hk)) (j.stat_tr hk)

theorem stat_tail (a : g.R) (hf : j.Rep Z f) (hk : j.Rep U k) :
    j.Stat (Z.tail U a ^ 2) (fun x y => max (f x y - k x y + a) 0 ^ 2) := by
  simpa only [hinge,Pt.tail] using j.stat_d (j.rep_sup (j.rep_shift a hf) hk) hk

theorem stat_d₁ (hf : j.Rep Z f) (hk : j.Rep U k) :
    j.Stat (Z.d₁ U) (fun x y => |f x y - k x y|) := by
  unfold Pt.d₁
  convert j.stat_add (j.stat_owe 0 hf hk) (j.stat_owe 0 hk hf) using 1
  ext
  trop

end OAI.NumberTheory.RankCircuits.Arena.Joint
