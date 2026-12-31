module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Tube.Drum

/-!
# Tilted lattice on two-point jets
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped ENNReal
open Finset

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Tube

open Index

variable {p : ℕ} [Fact p.Prime] {R : Type} [NormedCommRing R] [Algebra (AinfC p) R]
variable [Potable p R]
variable {a b s t : ℝ} {l : List R}

variable (p) in
def tube (s : ℝ) : List R → ℝ → Plane p R
  | [], _ => ⊤
  | z::l, a => layer z a (tube s l (a - s))

lemma drum_tube : drum p a ≤ tube p s l a := by
  cases l
  · rw [tube]; exact le_top
  · rw [tube]; exact le_sup_right

lemma slope_drum (hs : 0 ≤ s) : drum p a ≤ tube p s l (a - s) :=
  (smaller (by linarith)).trans drum_tube

lemma tube_mul {x y : R} (hx : x ∈ drum p 0) (hy : y ∈ tube p s l a) :
    x * y ∈ tube p s l a := by
  induction l generalizing y a with
  | nil => simp [tube]
  | cons z l ih =>
    rw [tube] at *
    rcases Submodule.mem_sup.mp hy with ⟨_, ⟨u, hu, rfl⟩, v, hv, rfl⟩
    rw [mul_add, twist_apply, mul_left_comm]
    exact Submodule.add_mem_sup ⟨_, ih hu, rfl⟩ (by simpa using drum_mul hx hv)

lemma tube_horiz (h : ∀ z ∈ l, Tight z) : tube p 0 l a = filt p l.prod a := by
  induction l with
  | nil => simp [tube, filt]
  | cons z l ih =>
    simp only [List.forall_mem_cons] at h
    rw [tube, List.prod_cons, sub_zero, ih h.2, layer_filt h.1]

lemma tube_perm {m : List R} (h : l.Perm m)
    (d : ∀ x ∈ l, ∀ y ∈ l, x - y ∈ drum p s) : tube p s l a = tube p s m a := by
  induction h generalizing a with
  | nil => rfl
  | cons z _ ih =>
    rw [tube, tube, ih]
    exact fun x hx y hy => d _ (List.mem_cons_of_mem _ hx) _ (List.mem_cons_of_mem _ hy)
  | swap x y l =>
    simp only [tube]
    refine layer_swap ?_
    rw [sub_sub_cancel]
    exact d _ (by simp) _ (by simp)
  | trans h _ ih jh =>
    rw [ih d, jh]
    exact fun x hx y hy => d _ (h.mem_iff.mpr hx) _ (h.mem_iff.mpr hy)

lemma tube_gap [Laws] (hs : 0 ≤ s) (ht : 0 ≤ t) (h : ∀ z ∈ l, Gauge p z) :
    gap (tube p s l a) (tube p t l b) =
      ∑ i ∈ range l.length, ENNReal.ofReal ((b - i * t) - (a - i * s)) := by
  induction l generalizing a b with
  | nil => simp [tube, Laws.zero]
  | cons z l ih =>
    simp only [List.forall_mem_cons] at h
    rw [tube, tube, layer_gap h.1 (slope_drum hs) (slope_drum ht), ih h.2,
      List.length_cons, sum_range_succ', add_comm]
    simp [add_mul, sub_sub, add_comm]

lemma suffix_gap [Laws] (hs : 0 ≤ s) (ht : 0 ≤ t) (m : List R)
    (h : ∀ z ∈ m++l, Gauge p z) :
    gap (tube p s (m++l) a ⊓ core p m.prod)
      (tube p t (m++l) b ⊓ core p m.prod) =
      gap (tube p s l (a - m.length * s)) (tube p t l (b - m.length * t)) := by
  induction m generalizing a b with
  | nil => simp
  | cons z m ih =>
    simp only [List.cons_append, List.forall_mem_cons] at h
    rw [List.cons_append, tube, tube, List.prod_cons, core_mul]
    have e (X Y : Plane p R) :
        X ⊓ Y.map (twist p z) = ((X.comap (twist p z)) ⊓ Y).map (twist p z) := by
      rw [inf_comm, Submodule.map_inf_eq_map_inf_comap, inf_comm]
    rw [e, e, layer_div h.1.tight (slope_drum hs), layer_div h.1.tight (slope_drum ht),
      gap.injective (f:=twist p z) h.1.tight.reg, ih h.2]
    simp [sub_sub, add_mul, add_comm]

variable (p R) in
structure Pair where
  x : R
  y : R
  t : ℝ
  large : 1 ≤ t
  near : x - y ∈ drum p t
  gx : Gauge p x
  gy : Gauge p y

namespace Pair

variable (q : Pair p R)

lemma pos : 0 ≤ q.t := zero_le_one.trans q.large

def punch (k w : ℕ) := q.x ^ (k - w) * q.y ^ w

def blank (k : ℕ) := q.x ^ k * q.y ^ k

lemma tight (k w) : Tight (q.punch k w) := (q.gx.tight.pow _).mul (q.gy.tight.pow _)

@[simp] lemma punch_zero (k) : q.punch k 0 = q.x ^ k := by simp [punch]

def script (k : ℕ) := List.replicate k q.x ++ List.replicate k q.y

def slant (k : ℕ) := tube p q.t (q.script k)
def flat (k : ℕ) := filt p (q.blank k)

lemma gauges (k) : ∀ z ∈ q.script k, Gauge p z := by
  simp only [script, List.mem_append, List.mem_replicate]
  rintro z (⟨_, rfl⟩|⟨_, rfl⟩)
  · exact q.gx
  · exact q.gy

lemma close (k) : ∀ x ∈ q.script k, ∀ y ∈ q.script k, x - y ∈ drum p q.t := by
  simp only [script, List.mem_append, List.mem_replicate]
  rintro x (⟨_, rfl⟩|⟨_, rfl⟩) y (⟨_, rfl⟩|⟨_, rfl⟩)
  · simp
  · exact q.near
  · rw [←neg_sub]; exact Submodule.neg_mem _ q.near
  · simp

lemma script_prod (k) : (q.script k).prod = q.blank k := by simp [script, blank]

lemma horiz {m k} (e : (q.script k).Perm m) : q.flat k a = tube p 0 m a := by
  rw [tube_horiz, ←e.prod_eq, q.script_prod]; rfl
  exact fun z hz => (q.gauges _ _ (e.mem_iff.mpr hz)).tight

lemma arrange {w k} (h : w ≤ k) :
    ∃ m l : List R, (q.script k).Perm (m++l) ∧ m.prod = q.punch k w ∧
      m.length = k ∧ l.length = k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨List.replicate n q.x ++ List.replicate w q.y,
    List.replicate w q.x ++ List.replicate n q.y, ?_, by simp [punch], by simp [add_comm], by simp⟩
  rw [script, List.replicate_add, List.replicate_add, ←List.append_assoc, ←List.append_assoc,
    List.append_assoc (List.replicate w q.x)]
  exact List.perm_append_comm.append (.refl _)

lemma blank_dvd {w k} (h : w ≤ k) : q.punch k w ∣ q.blank k :=
  mul_dvd_mul (pow_dvd_pow _ (Nat.sub_le ..)) (pow_dvd_pow _ h)

variable [Laws]

lemma all_gap (k) :
    gap (q.slant k a) (q.flat k b) =
      ∑ i ∈ range (k + k), ENNReal.ofReal (b - (a - i * q.t)) := by
  rw [q.horiz (.refl _), slant, tube_gap q.pos le_rfl (q.gauges _)]
  simp [script]

lemma tail_gap {w k} (h : w ≤ k) :
    gap (q.slant k a ⊓ core p (q.punch k w)) (q.flat k b ⊓ core p (q.punch k w)) =
      ∑ i ∈ range k, ENNReal.ofReal (b - (a - (k + i) * q.t)) := by
  obtain ⟨m, l, e, em, ek, el⟩ := q.arrange h
  have g := fun z hz => q.gauges _ z (e.mem_iff.mpr hz)
  rw [q.horiz e, slant, tube_perm e (q.close _), ←em, suffix_gap q.pos le_rfl _ g,
    tube_gap q.pos le_rfl (fun z hz => g z (List.mem_append_right _ hz))]
  simp [ek, el, sub_sub, add_mul]

lemma start_gap (k) :
    gap (q.flat k a ⊓ core p (q.x ^ k)) (q.flat k b ⊓ core p (q.x ^ k)) =
      k * ENNReal.ofReal (b - a) := by
  obtain ⟨m, l, e, em, _, el⟩ := q.arrange (Nat.zero_le k)
  have g := fun z hz => q.gauges _ z (e.mem_iff.mpr hz)
  rw [q.horiz e, q.horiz e, ←punch_zero, ←em, suffix_gap le_rfl le_rfl _ g,
    tube_gap le_rfl le_rfl (fun z hz => g z (List.mem_append_right _ hz))]
  simp [el]

omit [Laws]

lemma near_pow {z : R} (hz : z ∈ drum p a) (w : ℕ) :
    (q.x ^ w - q.y ^ w) * z ∈ drum p (q.t + a) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [show (q.x ^ (w + 1) - q.y ^ (w + 1)) * z =
      q.x * ((q.x ^ w - q.y ^ w) * z) + (q.x - q.y) * (q.y ^ w * z) by ring]
    exact Submodule.add_mem _ (q.gx.tight.drum.mpr ih)
      (drum_mul q.near ((q.gy.tight.pow w).drum.mpr hz))

/-- At great depth, the initial punch can be replaced by the final one
without disturbing the lattice. -/
lemma replace {w k} (h : w ≤ k) :
    q.flat k a ⊓ core p (q.x ^ k) ≤ core p (q.punch k w) ⊔ drum p (q.t + a) := by
  rintro z ⟨hz, hz'⟩
  rcases Submodule.mem_sup.mp hz with ⟨u, hu, v, hv, rfl⟩
  refine Submodule.add_mem _ ?_
    ((core_mono (q.blank_dvd h)).trans le_sup_left hv)
  have k0 := q.blank_dvd (Nat.zero_le k)
  rw [punch_zero] at k0
  have hu' : u ∈ core p (q.x ^ k) := by
    simpa using Submodule.sub_mem _ hz' (core_mono k0 hv)
  obtain ⟨b, rfl⟩ := mem_core.mp hu'
  rw [show q.x ^ k * b = q.punch k w * b + q.x ^ (k - w) * ((q.x ^ w - q.y ^ w) * b) by
    unfold punch
    nth_rw 1 [←Nat.sub_add_cancel h]
    ring]
  exact Submodule.add_mem_sup ⟨b, rfl⟩
    ((q.gx.tight.pow _).drum.mpr (q.near_pow ((q.gx.tight.pow k).drum.mp hu) _))

end Pair

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Tube
