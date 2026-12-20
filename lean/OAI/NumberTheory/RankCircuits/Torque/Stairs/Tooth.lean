module

public import OAI.NumberTheory.RankCircuits.Flags.Mesh
public import OAI.NumberTheory.RankCircuits.ScaleSeq
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Stairs

open Tally NSA Growth ScaleSeq HX HX.Obj
set_option synthInstance.maxSize 4096

variable (G : Scale)

open Classical in
def count : ℕˢ := if G.Mod (Q 400000) then QN 400000 else 1

lemma count_of (h : G.Mod (Q 400000)) : count G = QN 400000 := by simp [count,h]

lemma count_pos : 0 < count G := by unfold count; split; exact QN_pos _; simp

@[trop_trigger hnatCast]
lemma count_spec : 1 ≤ (count G : ℝˢ) ∧ G.Mod (count G : ℝˢ) := by
  unfold count; split
  · trop
  · rw [show ((1:ℕˢ):ℝˢ)=1 by standardize; norm_cast]; trop

@[trop_unfold] def step : ℝˢ := (count G : ℝˢ)⁻¹

lemma step_of (h : G.Mod (Q 400000)) : step G = (Q 400000)⁻¹ := by
  rw [step,count_of G h]; rfl

def grid : Grain G := .line G (-(1/2)) (step G) (count G)

lemma grid_mesh : (grid G).HasMesh (-(1/2)) (1/2) (step G) (step G) := by
  nth_rw 2 [show (1/2 : ℝˢ) = -(1/2) + count G * step G by rw [step,mul_inv_cancel₀ (by trop)]; ring]
  exact Grain.line_mesh (by trop)

@[simp] lemma lo : (grid G).lo = -(1/2) := (grid_mesh G).lo

@[simp] lemma hi : (grid G).hi = 1/2 := (grid_mesh G).hi

variable {G} (i : (grid G).cell)

lemma width : (grid G).width i = step G :=
  le_antisymm ((grid_mesh G).upper i) ((grid_mesh G).lower i)

lemma mass : (grid G).mass i = G.res (step G) := by rw [Grain.mass_eq,width]

@[internal] def frac : ℝˢ :=
  ((grid G).left i + (grid G).right i)/2 + 1/2

@[trop_unfold] def StairFrac (r : ℝˢ) := 0 < r ∧ r < 1

lemma frac_spec :
    frac i = (grid G).right i + 1/2 - step G / 2 ∧
    step G / 2 ≤ frac i ∧ frac i ≤ 1 - step G / 2 := by
  have w := width i
  unfold Grain.width at w
  have l := (grid G).lo_le_left i
  have r := (grid G).right_le_hi i
  rw [lo] at l; rw [hi] at r
  unfold frac; constructor
  · linarith
  · constructor <;> linarith

@[trop_trigger frac] lemma part : StairFrac (frac i) := by
  obtain ⟨_,l,r⟩ := frac_spec i
  have : 0 < step G := by trop
  constructor <;> linarith

lemma frac_mono {i j : (grid G).cell} (h : (grid G).right i ≤ (grid G).right j) :
    frac i ≤ frac j := by rw [(frac_spec i).1,(frac_spec j).1]; gcongr

lemma minus_mem {t} (h : t ∈ grid G) : -t ∈ grid G := by
  obtain ⟨j,le,rfl⟩ := Grain.line_mem.mp h
  apply Grain.line_mem.mpr
  refine ⟨count G - j, by standardize; omega, ?_⟩
  have e : ((count G - j : ℕˢ):ℝˢ) = count G - (j:ℝˢ) := by standardize with le; exact Nat.cast_sub le
  rw [e,sub_mul,show (count G:ℝˢ) * step G = 1 by rw [step,mul_inv_cancel₀ (by trop)]]
  ring

def mirror : (grid G).cell :=
  (grid G).cellAt (-(grid G).left i) (by
    constructor <;> linarith [lo G,hi G,(grid G).cell_bounds i])

@[legal] lemma legal_mirror : Legal (@mirror G) := by unfold mirror; legal

lemma mirror_right : (grid G).right (mirror i) = -(grid G).left i := by
  rw [mirror,Grain.right_cellAt,Grain.ceil_of_mem (minus_mem ((grid G).left_mem i))]

lemma mirror_left : (grid G).left (mirror i) = -(grid G).right i := by
  have a := width i
  have b := width (mirror i)
  unfold Grain.width at a b
  linarith [mirror_right i]

lemma mirror_invol : Function.Involutive (@mirror G) := by
  intro j; apply Grain.right_injective; rw [mirror_right,mirror_left,neg_neg]

lemma mirror_frac : frac (mirror i) = 1 - frac i := by
  rw [frac,frac,mirror_left,mirror_right]
  ring

def wish : G.R := 1 - G.res' (frac i) (by trop)

@[legal] lemma legal_wish : Legal (@wish G) := by unfold wish; legal

def avg (f : (grid G).cell → G.R) : G.R := Scale.sum (fun i => (grid G).mass i * f i)

@[legal] lemma legal_avg : Legal (@avg G) := by unfold avg; legal

lemma wish_eq : wish i = 1 - G.res (frac i) := rfl

lemma mirror_wish : wish (mirror i) = 1 - wish i := by
  rw [wish_eq,wish_eq,mirror_frac,Scale.res_sub (by trop) (by trop),Scale.res_one]

@[simp] lemma res_lo : G.res (grid G).lo = -(1/2) := by rw [lo]; rtrop

@[simp] lemma res_hi : G.res (grid G).hi = 1/2 := by rw [hi]; rtrop

lemma avg_const (c : G.R) : avg (fun _ => c) = c := by
  have h : Scale.sum (grid G).mass = 1 := by
    rw [Grain.sum_mass,res_hi,res_lo]; ring
  calc
    _ = Scale.sum (grid G).mass * c := by unfold avg; focus_sum; intro; rfl
    _ = c := by rw [h,one_mul]

lemma avg_mul (f : (grid G).cell → G.R) (c : G.R) (hf : Legal f := by legal) :
    avg (fun i => f i * c) = avg f * c := by
  unfold avg
  focus_sum; intro; ring

lemma avg_sub (f g : (grid G).cell → G.R)
    (hf : Legal f := by legal) (hg : Legal g := by legal) :
    avg (fun i => f i - g i) = avg f - avg g := by
  unfold avg
  focus_sum; intro; ring

lemma avg_wish : avg (@wish G) = 1/2 := by
  have e : avg (fun i => 1 - wish i) = avg (@wish G) := by
    unfold avg
    refine Scale.sum_bij mirror legal_mirror mirror_invol.bijective (by legal) ?_
    intro i
    rw [mirror_wish,mass,mass]
  rw [avg_sub (fun _ => 1) wish,avg_const] at e
  linarith

lemma avg_mono {f g : (grid G).cell → G.R} (h : ∀ i, f i ≤ g i)
    (hf : Legal f := by legal) (hg : Legal g := by legal) : avg f ≤ avg g := by
  unfold avg
  focus_sum
  exact fun i => mul_le_mul_of_nonneg_left (h i) (Grain.mass_nonneg _ _)

lemma avg_abs {f : (grid G).cell → G.R} {d : G.R} (h : ∀ i, |f i| ≤ d)
    (hf : Legal f := by legal) : |avg f| ≤ d := by
  rw [abs_le]
  exact ⟨(avg_const _).symm.le.trans (avg_mono fun i => neg_le_of_abs_le (h i)),
    (avg_mono (g := fun _ => d) (fun i => le_of_abs_le (h i))).trans (avg_const _).le⟩

end OAI.NumberTheory.RankCircuits.Stairs
