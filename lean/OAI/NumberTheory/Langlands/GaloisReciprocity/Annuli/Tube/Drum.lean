module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Index.LocalBasic
public import OAI.ArithmeticGeometry.Langlands.Depth

/-!
# Balls modulo principal ideals
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Tube

open ArithmeticGeometry.Langlands

open Index

variable (p : ℕ) [Fact p.Prime] (R : Type) [NormedCommRing R] [Algebra (AinfC p) R]

/-- A disc algebra with enough integrality for balls to be submodules. -/
class Potable : Prop where
  add : ∀ a b : R, ‖a + b‖ ≤ max ‖a‖ ‖b‖
  clean : ∀ a, ‖algebraMap (AinfC p) R a‖ ≤ 1

variable {R}

def twist (z : R) : R →ₗ[AinfC p] R := LinearMap.mulLeft _ z

@[simp] lemma twist_apply (z a : R) : twist p z a = z * a := rfl

def core (z : R) : Plane p R := (twist p z).range

def drum [Potable p R] (a : ℝ) : Plane p R where
  carrier := {x | ‖x‖ ≤ pRad p a}
  zero_mem' := by simp [pRad_nonneg]
  add_mem' hx hy := (Potable.add p ..).trans (max_le hx hy)
  smul_mem' c x hx := by
    change ‖c • x‖ ≤ _
    rw [Algebra.smul_def]
    exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (Potable.clean c)).trans hx)

variable {p}

lemma mem_core {x z : R} : x ∈ core p z ↔ z ∣ x :=
  exists_congr fun _ => eq_comm

lemma core_mono {x y : R} (h : x ∣ y) : core p y ≤ core p x :=
  fun _ e => mem_core.mpr (h.trans (mem_core.mp e))

@[simp] lemma core_one : core p (1:R) = ⊤ := by ext; simp [mem_core]

variable (p) in
lemma core_mul (x y : R) : core p (x * y) = (core p y).map (twist p x) := by
  rw [core, core, ←LinearMap.range_comp]
  congr 1; ext; simp [mul_assoc]

def Tight (z : R) : Prop := ∀ a, ‖z * a‖ = ‖a‖

variable {x y z : R}

lemma Tight.mul (hx : Tight x) (hy : Tight y) : Tight (x * y) := by
  intro a; rw [mul_assoc, hx, hy]

lemma tight_one : Tight (1:R) := fun _ => by rw [one_mul]

lemma Tight.pow (hx : Tight x) (n : ℕ) : Tight (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact tight_one
  | succ n ih => rw [pow_succ]; exact ih.mul hx

lemma Tight.reg (h : Tight z) : IsLeftRegular z := by
  intro a b e
  rw [←sub_eq_zero, ←norm_eq_zero, ←h, mul_sub]
  change z * a = z * b at e
  simp [e]

variable [Potable p R] {a b : ℝ}

lemma mem_drum : x ∈ drum p a ↔ ‖x‖ ≤ pRad p a := Iff.rfl

lemma smaller (h : a ≤ b) : drum p (R:=R) b ≤ drum p a :=
  fun _ e => (mem_drum.mp e).trans (pRad_le_pRad.mpr h)

lemma drum_mul (hx : x ∈ drum p a) (hy : y ∈ drum p b) :
    x * y ∈ drum p (a + b) := by
  rw [mem_drum, pRad_add]
  exact (norm_mul_le ..).trans (mul_le_mul hx hy (norm_nonneg _) (pRad_nonneg ..))

lemma Tight.drum (h : Tight z) : z * x ∈ drum p a ↔ x ∈ drum p a := by
  simp [mem_drum, h _]

variable (p)

def filt (z : R) (a : ℝ) := drum p a ⊔ core p z

structure Gauge (z : R) : Prop where
  tight : Tight z
  read : ∀ a b, gap (filt p z a) (filt p z b) = ENNReal.ofReal (b - a)

variable {p}

lemma filt_less (h : a ≤ b) : filt p z b ≤ filt p z a :=
  sup_le_sup (smaller h) le_rfl

lemma filt_mul (hx : x ∈ drum p a) (hy : y ∈ filt p z b) : x * y ∈ filt p z (a + b) := by
  rcases Submodule.mem_sup.mp hy with ⟨u, hu, v, hv, rfl⟩
  rw [mul_add]
  exact Submodule.add_mem_sup (drum_mul hx hu)
    (mem_core.mpr (dvd_mul_of_dvd_right (mem_core.mp hv) _))

/-- Measure on increments of depth at most one extends. -/
lemma short [Laws] (hz : Tight z)
    (h : ∀ a b, a ≤ b → b ≤ a + 1 →
      gap (filt p z a) (filt p z b) = ENNReal.ofReal (b - a)) :
    Gauge p z := by
  refine ⟨hz, fun a b => ?_⟩
  rcases le_total b a with e | e
  · rw [Laws.zero (filt_less e), ENNReal.ofReal_of_nonpos (sub_nonpos.mpr e)]
  obtain ⟨n, hn⟩ := exists_nat_gt (b - a)
  induction n generalizing a with
  | zero => push_cast at hn; linarith
  | succ n ih =>
    rcases le_total b (a + 1) with s | s
    · exact h _ _ e s
    have r : a ≤ a + 1 := by linarith
    rw [Laws.trans (filt_less s) (filt_less r), h _ _ r le_rfl, ih _ s (by push_cast at hn; linarith),
      ←ENNReal.ofReal_add (sub_nonneg.mpr r) (sub_nonneg.mpr s)]
    congr 1
    ring

lemma filt_near {t} (hx : Tight x) (d : x - y ∈ drum p t) (e : a ≤ b) (f : b ≤ a + t) :
    drum p a ⊓ filt p x b ≤ filt p y b := by
  rintro z ⟨hz, hz'⟩
  obtain ⟨u, hu, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz'
  rw [twist_apply] at hz ⊢
  have hv : v ∈ drum p a := hx.drum.mp <| by
    simpa using (drum p (R:=R) a).sub_mem hz (smaller e hu)
  rw [show u + x * v = u + (x - y) * v + y * v by ring]
  exact Submodule.add_mem_sup ((drum p b).add_mem hu
    (smaller (by linarith) (drum_mul d hv))) ⟨v, rfl⟩

lemma gap_filt [Laws] (z : R) (a b) :
    gap (filt p z a) (filt p z b) = gap (drum p a) (filt p z b) := by
  unfold filt
  rw [←Laws.sup, sup_assoc, sup_eq_right.mpr le_sup_right, Laws.sup]

lemma Gauge.near [Laws] (hx : Gauge p x) (hy : Tight y) (d : x - y ∈ drum p 1) :
    Gauge p y := by
  refine short hy fun a b e f => ?_
  rw [←hx.read, gap_filt, gap_filt]
  refine le_antisymm (gap.of_le_inf (filt_near hx.tight d e f))
    (gap.of_le_inf (filt_near hy ?_ e f))
  rw [←neg_sub x y]
  exact Submodule.neg_mem _ d

variable {X Y : Plane p R}

def layer (z : R) (a : ℝ) (X : Plane p R) := X.map (twist p z) ⊔ drum p a

lemma layer_sup : layer z a X ⊔ layer z b Y = layer z (min a b) (X ⊔ Y) := by
  unfold layer
  rw [sup_sup_sup_comm, Submodule.map_sup]
  rcases le_total a b with h | h
  · rw [min_eq_left h, sup_eq_left.mpr (smaller h)]
  · rw [min_eq_right h, sup_eq_right.mpr (smaller h)]

lemma layer_bulk : layer z a X ⊔ core p z = filt p z a := by
  unfold layer filt
  have h : X.map (twist p z) ≤ core p z := by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  rw [sup_comm _ (drum p a), sup_assoc, sup_eq_right.mpr h]

lemma layer_div (hz : Tight z) (h : drum p a ≤ X) : (layer z a X).comap (twist p z) = X := by
  rw [layer, gap.comap_conv]
  exact sup_eq_left.mpr fun _ hx => h (hz.drum.mp hx)

lemma layer_inf (hz : Tight z) (h : drum p a ≤ X) :
    layer z a X ⊓ core p z = X.map (twist p z) := by
  rw [inf_comm, core, ←Submodule.map_comap_eq, layer_div hz h]

lemma layer_gap [Laws] (hz : Gauge p z) (hx : drum p a ≤ X) (hy : drum p b ≤ Y) :
    gap (layer z a X) (layer z b Y) = ENNReal.ofReal (b - a) + gap X Y := by
  rw [←Laws.sup, gap.inf_slice le_sup_right (core p z)]
  congr 1
  · rw [←Laws.sup, sup_assoc, sup_eq_right.mpr le_sup_left, sup_comm (layer z b Y),
      ←sup_assoc, layer_bulk, ←Laws.sup, sup_assoc, sup_eq_right.mpr le_sup_right, Laws.sup,
      sup_comm (core p z), layer_bulk, hz.read]
  · have h : drum p (min a b) ≤ X ⊔ Y := by
      rcases le_total a b with g | g
      · rw [min_eq_left g]; exact hx.trans le_sup_left
      · rw [min_eq_right g]; exact hy.trans le_sup_right
    rw [layer_sup, layer_inf hz.tight h, layer_inf hz.tight hy,
      gap.injective (f:=twist p z) hz.tight.reg, Laws.sup]

/-- Adjacent generators may be exchanged as long as they are close at the
slope in the levels. -/
lemma layer_swap_le (h : x - y ∈ drum p (a - b)) :
    layer x a (layer y b X) ≤ layer y a (layer x b X) := by
  apply sup_le _ le_sup_right
  rintro _ ⟨_, hu, rfl⟩
  rcases Submodule.mem_sup.mp hu with ⟨_, ⟨v, hv, rfl⟩, w, hw, rfl⟩
  rw [twist_apply, twist_apply, show x * (y * v + w) = y * (x * v + w) + (x - y) * w by ring]
  refine Submodule.add_mem_sup ⟨_, ?_, rfl⟩ (smaller (by linarith) (drum_mul h hw))
  exact Submodule.add_mem_sup ⟨_, hv, rfl⟩ hw

lemma layer_swap (h : x - y ∈ drum p (a - b)) :
    layer x a (layer y b X) = layer y a (layer x b X) := by
  refine le_antisymm (layer_swap_le h) (layer_swap_le ?_)
  rw [←neg_sub x y]
  exact Submodule.neg_mem _ h

lemma layer_filt (hx : Tight x) :
    layer x a (filt p y a) = filt p (x * y) a := by
  have h : (drum p a).map (twist p x) ≤ drum p a := by
    rintro _ ⟨_, hu, rfl⟩; exact hx.drum.mpr hu
  unfold layer filt
  rw [core_mul, Submodule.map_sup, sup_right_comm, sup_eq_right.mpr h]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Tube
