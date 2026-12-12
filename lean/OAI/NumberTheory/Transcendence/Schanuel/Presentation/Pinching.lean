module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Teleportation
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Disk

/-!
# Pinching at the shuttle output
-/

@[expose] public noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
open scoped ComplexConjugate
namespace TensorBound.Cross

variable {X Y : Type}

abbrev Tag (m : PortLayout) := m.sites → Bool
abbrev Seat (m : PortLayout) (X : Type) := Option X × Tag m

abbrev tagL (m : PortLayout) : Layout Plane (Tag m) :=
  Layout.pi (fun i => Layout.atom (wall i) Bool)
abbrev seatL (m : PortLayout) (X : Type) (p : Plane) : Layout Plane (Seat m X) :=
  (Layout.atom p (Option X)).prod (tagL m)

abbrev lobby (m : PortLayout) (p : Plane) := insert p (m.sites.image wall)
abbrev hall (m : PortLayout) (p q : Plane) := insert q (lobby m p)

variable (g : Gen (X ⊕ Y))

abbrev input (p : Plane) := (seatL g.portLayout X p).prod (control g.portLayout)
abbrev output (p q : Plane) := (seatL g.portLayout X p).prod (g.portLayout.scene q (X ⊕ Y))

lemma seatL_supp (m : PortLayout) (X : Type) (p : Plane) : (seatL m X p).supp ⊆ lobby m p := by
  apply (Layout.supp_prod ..).trans
  refine Set.union_subset ((Layout.supp_atom ..).trans (by simp [lobby])) ?_
  apply (Layout.supp_pi ..).trans
  refine Set.iUnion_subset (fun i => (Layout.supp_atom ..).trans ?_)
  simp [lobby]
  exact Or.inr ⟨_,i.property,rfl⟩

lemma input_supp (p : Plane) : (input g p).supp ⊆ lobby g.portLayout p :=
  (Layout.supp_prod ..).trans (Set.union_subset (seatL_supp ..)
    ((control_supp ..).trans (by simp [lobby])))

lemma output_supp (p q : Plane) : (output g p q).supp ⊆ hall g.portLayout p q :=
  (Layout.supp_prod ..).trans (Set.union_subset ((seatL_supp ..).trans (by simp [hall]))
    ((PortLayout.scene_supp ..).trans (by simp [hall,lobby]; exact Set.insert_subset_insert (Set.subset_insert ..))))

abbrev Src := Matrix (Seat g.portLayout X) (Bool × g.portLayout.port) ℂ
abbrev Dst := Matrix (Seat g.portLayout X) ((X ⊕ Y) × g.portLayout.port) ℂ

variable (v : g.portLayout.port)

/-- Input raw resource sector. -/
def raw : Src g :=
  Matrix.of fun u w => u.1.elim 0 (fun x =>
    if u.2 = (fun _ => false) ∧ w.1 = false then g.mat (.inl x) w.2 else 0)

/-- Input vacuum sector. -/
def vac : Src g :=
  Matrix.of fun u w => if u = (none,fun _ => true) ∧ w = (true,v) then 1 else 0

/-- Transmitted wire. -/
def signal : Dst g :=
  Matrix.of fun u w => u.1.elim 0 (fun x =>
    if u.2 = (fun _ => false) ∧ w.1 = .inl x ∧ w.2 = v then 1 else 0)

def phase (z : ℂ) (i : X ⊕ Y) := Sum.elim (fun _ => z) (fun _ => 1) i

def bar (z : ℂ) : Matrix (X ⊕ Y) g.portLayout.port ℂ :=
  Matrix.of fun i j => phase z i * conj (g.mat i j)

/-- Remote resource (before normalization), with selected rows attenuated by z. -/
def remote (z : ℂ) : Dst g :=
  Matrix.of fun u w => if u = (none, fun _ => true) then bar g z w.1 w.2 else 0

variable [Fintype X] [Fintype Y]

lemma route_raw (h : OrthonormalRows g.mat) (z : ℂ) :
    raw g * (shuttle (bar g z) v)ᵀ = z • signal g v := by
  have h' (i j) : ∑ k, g.mat i k * conj (g.mat j k) = if j = i then 1 else 0 := by
    simpa [Matrix.mul_apply,Matrix.one_apply,@eq_comm _ i] using
      congr_fun (congr_fun h.eq i) j
  ext ⟨x,t⟩ ⟨j,w⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  cases x with
  | none => simp [raw,signal]
  | some x =>
    by_cases ht : t = fun _ => false
    swap
    · simp [raw,signal,ht]
    by_cases hw : w = v
    swap
    · simp [raw,shuttle,signal,ht,hw]
    simp [raw,shuttle,signal,ht,hw,bar]
    simp_rw [mul_left_comm _ (phase _ _), ← Finset.mul_sum, h']
    split
    · subst j; simp [phase]
    · simp

lemma route_vac (z : ℂ) :
    vac g v * (shuttle (bar g z) v)ᵀ = (atten (X ⊕ Y) : ℂ) • remote g z := by
  ext u w
  by_cases hu : u = (none, fun _ => true) <;>
    simp [vac,hu,Matrix.mul_apply,remote]
  simp [shuttle]

variable [Nonempty (X ⊕ Y)]

def price (a : ℝ) (k : ℝ) :=
  far g.portLayout k * bits (X ⊕ Y) + a / Real.log 2 + 2 * g.portLayout.rad

lemma bar_ok {a k : ℝ} (tg : g.Thread a) {z : ℂ} (hz : ‖z‖ = 1)
    (s : Side) (hk : 0 < k) :
    TP ((g.portLayout.scene (s.hub k) (X ⊕ Y)).prod (control g.portLayout))
      (vec (shuttle (bar g z) v)) (price g a k) ∧ Op (shuttle (bar g z) v) 2 := by
  let D : Matrix (X ⊕ Y) (X ⊕ Y) ℂ := diagonal (phase z)
  have d : OrthonormalRows D := by
    rw [fresh_iff]
    ext i j
    by_cases e : j = i
    · subst j
      cases i <;> simp [D,phase,Complex.mul_conj',hz]
    · simp [D,Ne.symm e]
  have eq : bar g z = D * g.shadow.mat := by
    ext; simp [D,bar,Gen.shadow]
  rw [eq]
  exact ⟨shuttle_tp _ _ ((tp_mul (tp_site _ _) (tg.shadow.tp s hk)).mono (zero_add _).le) v,
    shuttle_op (d.mul tg.shadow.fresh) v⟩

variable (b : VolumeData)

/-- Choose amplitudes so the input price ≤ 1 uniformly under relative phase.
Then after transmission and deletion of the overlapping sector,
the output costs only the kernel price plus a cheap operator norm. -/
lemma exchange {a k : ℝ} (tg : g.Thread a) (p : Plane) (hk : 0 < k) (c d : ℂ)

    (low : ∀ u : ℂ, ‖u‖ = ‖c‖ →
      b.price.ρ (input g p) (u • vec (raw g) + d • vec (vac g v)) ≤ 1) :
    b.price.ρ (output g p (b.flip.hub k))
      (c • vec (signal g v) + (d * atten (X ⊕ Y)) • vec (remote g 0)) ≤
      2 ^ price g a k * 2 ^ b.t := by
  let f z := c • vec (signal g v) + (d * atten (X ⊕ Y)) • vec (remote g z)
  refine b.price.disk _ (c := 0) (r := 1) zero_lt_one (f := f)
    (Differentiable.diffContOnCl ?_) ?_ (by simp)
  · refine (differentiable_const _).add ?_
    apply differentiable_pi.mpr
    rintro ⟨u,i,w⟩
    by_cases h : u = (none, fun _ => true) <;>
      cases i <;> simp [vec,remote,h,bar,phase]
  · intro z hz
    simp at hz
    let M := (c/z) • raw g + d • vac g v
    have eq : f z = vec (M * (shuttle (bar g z) v)ᵀ) := by
      unfold M
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, route_raw _ _ tg.fresh,
        route_vac, smul_smul, div_mul_cancel₀ _ (by intro h; simp [h] at hz), smul_smul]
      rfl
    obtain ⟨tp,op⟩ := bar_ok g v tg hz b.side.flip hk
    rw [eq]
    exact (b.price.kernel_right (tp_transpose tp) op.transpose _ M).trans
      (mul_le_of_le_one_right (by positivity) (low (c/z) (by simp [hz])))
