module

public import OAI.NumberTheory.Langlands.Probe.Reindex

/-!
# Nested meshes and restrictions
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory DG

variable {ι : Type}

lemma Affine.ext_level {G H : Type} [AddCommGroup G] [LinearOrder G]
    [AddCommGroup H] [LinearOrder H] {F F' : Affine ι G H}
    (eq : ∀ x, F.level x = F'.level x) : F = F' := by
  have e : F.shift = F'.shift := funext fun i => by
    simpa using congrFun (eq 0) i
  refine Affine.ext ?_ e
  ext i a
  have := congrFun (eq (fun _ => a)) i
  simpa [e] using this

namespace Zoom

variable (u v w : Zoom ι)

lemma level_le {x y} : u.level x ≤ u.level y ↔ x ≤ y :=
  forall_congr' fun i => by simp [level_apply, mul_le_mul_iff_right₀ (u.pos i)]

lemma index_le {x y} : u.index x ≤ u.index y ↔ x ≤ y := by
  rw [index,index,level_le]
  exact forall_congr' fun i => Int.cast_le

lemma injective : Function.Injective u.index :=
  fun _ _ e => le_antisymm (u.index_le.mp e.le) (u.index_le.mp e.ge)

/-- First mesh refines to second. The restriction functor goes backward. -/
def Sub : Prop := Set.range u.index ⊆ Set.range v.index

lemma Sub.refl : u.Sub u := Set.Subset.rfl

variable {u v w}

lemma Sub.trans (h : u.Sub v) (k : v.Sub w) : u.Sub w := Set.Subset.trans h k

lemma sub_of_coordinates (a b : ι → ℤ)
    (step : ∀ i, u.step i = a i * v.step i)
    (origin : ∀ i, u.origin i = v.step i * b i + v.origin i) :
    u.Sub v := by
  rintro _ ⟨x,rfl⟩
  refine ⟨a*x+b,?_⟩
  ext i
  simp [index_apply,step,origin]; ring


variable (h : u.Sub v)

include h in
lemma Sub.exists_affine : ∃ F : Affine ι ℤ ℤ, ∀ x, v.index (F.level x) = u.index x := by
  obtain ⟨b,b0⟩ := h (Set.mem_range_self 0)
  obtain ⟨c,c1⟩ := h (Set.mem_range_self 1)
  have gap : b ≤ c := by
    rw [← v.index_le,b0,c1,u.index_le]
    exact fun _ => zero_le_one
  refine ⟨⟨fun i => AddMonoidHom.mulLeft (c i - b i), b,
    fun i x hx => mul_nonneg (sub_nonneg.mpr (gap i)) hx⟩, fun x => ?_⟩
  ext i
  have hb := congrFun b0 i
  have hc := congrFun c1 i
  simp [index_apply] at hb hc ⊢
  linear_combination hb + (x i : ℚ) * (hc - hb)

/-- Integer indexing transform. -/
def Sub.affine : Affine ι ℤ ℤ := h.exists_affine.choose

lemma Sub.index (x) : v.index (h.affine.level x) = u.index x :=
  h.exists_affine.choose_spec x

lemma Sub.affine_unique (F : Affine ι ℤ ℤ) (eq : ∀ x, v.index (F.level x) = u.index x) :
    h.affine = F :=
  Affine.ext_level fun x => v.injective ((h.index x).trans (eq x).symm)


lemma Sub.affine_refl (u : Zoom ι) :
    (refl u).affine = Affine.translate 0 :=
  (refl u).affine_unique _ (fun _ => by simp)

lemma Sub.affine_trans (k : v.Sub w) :
    (h.trans k).affine = h.affine.trans k.affine :=
  (h.trans k).affine_unique _ (fun x => by rw [Affine.trans_level, k.index, h.index])

lemma Sub.trans_ints : h.affine.trans v.ints = u.ints :=
  Affine.ext_level fun x => by rw [Affine.trans_level, ints_level, ints_level, h.index]

lemma Sub.level_le {x y} : h.affine.level x ≤ h.affine.level y ↔ x ≤ y := by
  rw [← v.index_le,h.index,h.index,u.index_le]

variable (d : ι → ℕ)

/-- Restrict from finer mesh. -/
abbrev Sub.res (T : DGCat) : Strict (cat ℤ d T) (cat ℤ d T) :=
  h.affine.res d T

lemma Sub.eval_res (T : DGCat) (x) :
    (h.res d T).h ⋙ eval ℤ d T x = eval ℤ d T (h.affine.level x) :=
  h.affine.eval_res ..

lemma Sub.res_mesh (T : DGCat) : (h.res d T).comp (v.mesh d T) = u.mesh d T := by
  rw [Sub.res,mesh,← Affine.res_trans,h.trans_ints]

lemma Sub.res_refl (u : Zoom ι) (T : DGCat) :
    (refl u).res d T = .id _ := by
  rw [Sub.res,affine_refl,Affine.res_translate_zero]

lemma Sub.res_trans (k : v.Sub w) (T : DGCat) :
    (h.trans k).res d T = (h.res d T).comp (k.res d T) := by
  rw [Sub.res,h.affine_trans,Affine.res_trans]


open Filter

/-- Cofinal family by factorial denominators. -/
def factorial (ι : Type) (n : ℕ) : Zoom ι where
  step _ := (n.factorial : ℚ)⁻¹
  origin := 0
  pos _ := inv_pos.mpr (by exact_mod_cast n.factorial_pos)

lemma factorial_index (n) (x : ι → ℤ) (i) :
    (factorial ι n).index x i = x i / (n.factorial : ℚ) := by
  simp [factorial,index_apply,div_eq_mul_inv,mul_comm]

lemma factorial_sub (ι : Type) {m n : ℕ} (le : m ≤ n) :
    (factorial ι m).Sub (factorial ι n) := by
  obtain ⟨k,hk⟩ := Nat.factorial_dvd_factorial le
  refine sub_of_coordinates (fun _ => k) 0 (fun i => ?_) (fun _ => by simp [factorial])
  have mpos : 0 < (m.factorial : ℚ) := by exact_mod_cast m.factorial_pos
  have npos : 0 < (n.factorial : ℚ) := by exact_mod_cast n.factorial_pos
  simp only [factorial,Int.cast_natCast]
  field_simp
  rw [hk]
  push_cast
  ring

lemma factorial_fraction (q : ℚ) :
    ∀ᶠ n : ℕ in atTop, ∃ a : ℤ, q = a * (n.factorial : ℚ)⁻¹ := by
  filter_upwards [eventually_ge_atTop q.den] with n hn
  obtain ⟨k,hk⟩ := Nat.dvd_factorial q.den_pos hn
  have npos : 0 < (n.factorial : ℚ) := by exact_mod_cast n.factorial_pos
  use q.num * k
  field_simp
  rw [hk]
  push_cast
  rw [← mul_assoc,Rat.mul_den_eq_num]


lemma eventually_factorial [Finite ι] (u : Zoom ι) :
    ∀ᶠ n in atTop, u.Sub (factorial ι n) := by
  filter_upwards [eventually_all.mpr (fun i => factorial_fraction (u.step i)),
    eventually_all.mpr (fun i => factorial_fraction (u.origin i))] with n st org
  choose a ah using st
  choose b bh using org
  exact sub_of_coordinates a b ah (fun i => by simpa [factorial,mul_comm] using bh i)

lemma eventually_factorial_index [Finite ι] (x : ι → ℚ) :
    ∀ᶠ n in atTop, ∃ a, (factorial ι n).index a = x := by
  filter_upwards [eventually_all.mpr (fun i => factorial_fraction (x i))] with n t
  choose a e using t
  exact ⟨a,funext fun i => by rw [factorial_index,div_eq_mul_inv]; exact (e i).symm⟩

lemma tendsto_factorial_im {z : ι → ℂ} (hz : z ∈ upper) (i : ι) :
    Tendsto (fun n => ((factorial ι n).param z i).im) atTop atTop := by
  have f : Tendsto (fun n : ℕ => (n.factorial : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.cast_le (α := ℝ)).mpr (Nat.self_le_factorial n))
      tendsto_natCast_atTop_atTop
  simpa [param_im, factorial] using f.const_mul_atTop (hz i)

end Zoom
end OAI.NumberTheory.Langlands.Probe
