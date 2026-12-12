module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Flags

/-!
# Flag chart partial action
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Flags

open Matrix Exponential.Siegel

variable {g : ℕ} {R : Type} [CommRing R]

abbrev GLFlag (g : ℕ) := GL (Idx g) ℂ

theorem graph_mul (z w : Flag g R) :
    graph z * w = fromRows w (-(z*w)) := by
  simp [graph, fromRows_mul]

variable [Algebra ℂ R]

@[simp] theorem panes (a : GLFlag g) (z : Flag g R) :
    fromRows (top a z) (bottom a z) = image a z := by
  ext (i | i) j <;> rfl

theorem image_mul (a b : GLFlag g) (z : Flag g R) :
    image (a*b) z = a.val.map (algebraMap ℂ R) * image b z := by
  simp [image, Matrix.map_mul, Matrix.mul_assoc]

@[simp] theorem image_one (z : Flag g R) :
    image 1 z = graph z := by
  simp [image]

@[simp] theorem top_one (z : Flag g R) : top 1 z = 1 := by
  rw [top,image_one]; rfl

@[simp] theorem bottom_one (z : Flag g R) : bottom 1 z = -z := by
  rw [bottom,image_one]; rfl

@[simp] theorem admissible_one (z : Flag g R) : Admissible 1 z := by simp [Admissible]

@[simp] theorem act_one (z : Flag g R) : act 1 z = z := by simp [act]

variable {a b : GLFlag g} {x y : Flag g R}

theorem admissible_iff :
    Admissible a x ↔ IsUnit (top a x).det := isUnit_iff_isUnit_det _

theorem Admissible.bottom_eq (ha : Admissible a x) :
    bottom a x = -(act a x * top a x) := by
  rw [act, neg_mul,neg_neg,Matrix.mul_assoc, nonsing_inv_mul _ (admissible_iff.mp ha), Matrix.mul_one]

theorem Admissible.image_eq (ha : Admissible a x) :
    image a x = graph (act a x) * top a x := by rw [graph_mul,← ha.bottom_eq,panes]

theorem image_mul_eq {w : Flag g R} (h : image b x = graph y * w) (a : GLFlag g) :
    image (a*b) x = image a y * w := by
  rw [image_mul,h,← Matrix.mul_assoc]; rfl

theorem top_mul_eq {w : Flag g R} (h : image b x = graph y * w) (a : GLFlag g) :
    top (a*b) x = top a y * w := by
  rw [top,image_mul_eq h]; rfl

theorem act_graph :
    Admissible a x ∧ act a x = y ↔ bottom a x = -(y * top a x) := by
  constructor
  · rintro ⟨h,rfl⟩; exact h.bottom_eq
  intro h
  have hi : image a x = graph y * top a x := by rw [graph_mul,← h,panes]
  have ht := top_mul_eq hi a⁻¹
  rw [inv_mul_cancel,top_one] at ht
  have ha : Admissible a x := IsUnit.of_mul_eq_one_right _ ht.symm
  exact ⟨ha, (IsUnit.mul_left_inj ha).mp (neg_inj.mp (ha.bottom_eq.symm.trans h))⟩

theorem act_of_image_eq {w : Flag g R} (h : image a x = graph y * w) :
    Admissible a x ∧ act a x = y := by
  rw [act_graph,top,bottom,h,graph_mul]; rfl

theorem act_comp (hb : Admissible b x) (ha : Admissible a (act b x)) :
    Admissible (a*b) x ∧ act (a*b) x = act a (act b x) := by
  apply act_of_image_eq (w := top a (act b x) * top b x)
  rw [image_mul_eq hb.image_eq, ha.image_eq, Matrix.mul_assoc]

theorem admissible_mul (hb : Admissible b x) :
    Admissible (a*b) x ↔ Admissible a (act b x) := by
  rw [admissible_iff,admissible_iff, top_mul_eq hb.image_eq, det_mul]
  simp [admissible_iff.mp hb]

theorem act_mul (hab : Admissible (a*b) x) (hb : Admissible b x) :
    act (a*b) x = act a (act b x) :=
  (act_comp hb ((admissible_mul hb).mp hab)).2

theorem Admissible.inv (ha : Admissible a x) : Admissible a⁻¹ (act a x) :=
  (admissible_mul ha).mp (by simp)

theorem act_inv (ha : Admissible a x) : act a⁻¹ (act a x) = x := by
  simpa using (act_comp ha ha.inv).2.symm

theorem mem_orbit_one {H : Subgroup (GLFlag g)} :
    y ∈ orbit 1 H x ↔ ∃ h ∈ H, Admissible h x ∧ act h x = y := by simp [orbit]

theorem Admissible.mem_orbit (ha : Admissible a x) (H : Subgroup (GLFlag g)) :
    act a x ∈ orbit a H x := ⟨1,H.one_mem,by rw [mul_one]; exact ⟨ha,rfl⟩⟩

theorem mem_orbit_self (H : Subgroup (GLFlag g)) (x : Flag g R) : x ∈ orbit 1 H x := by
  simpa using (admissible_one x).mem_orbit H

theorem act_mem_orbit {H : Subgroup (GLFlag g)}
    (hy : y ∈ orbit b H x) (ha : Admissible a y) :
    act a y ∈ orbit (a*b) H x := by
  obtain ⟨h,hh,hb,rfl⟩ := hy
  exact ⟨_, hh, by rw [mul_assoc]; exact act_comp hb ha⟩

section map

variable {S : Type} [CommRing S] [Algebra ℂ S]

omit [Algebra ℂ R] [Algebra ℂ S] in
theorem map_graph (φ : R →+* S) (x : Flag g R) :
    (graph x).map φ = graph (x.map φ) := by
  ext (i | i) j <;> simp [graph, Matrix.one_apply,apply_ite φ]

theorem map_image_general (φ : R →+* S)
    (hab : ∀ i j, φ (algebraMap ℂ R (a i j)) = algebraMap ℂ S (b i j))
    (x : Flag g R) :
    (image a x).map φ = image b (x.map φ) := by
  rw [image,image,Matrix.map_mul,map_graph]
  congr 1; ext i j; exact hab i j

theorem act_map_general (φ : R →+* S)
    (hab : ∀ i j, φ (algebraMap ℂ R (a i j)) = algebraMap ℂ S (b i j))
    (ha : Admissible a x) :
    Admissible b (x.map φ) ∧ act b (x.map φ) = (act a x).map φ := by
  apply act_of_image_eq (w := (top a x).map φ)
  rw [← map_image_general φ hab, ha.image_eq,Matrix.map_mul,map_graph]

variable (φ : R →ₐ[ℂ] S)

theorem map_image (a : GLFlag g) (x : Flag g R) :
    (image a x).map φ = image a (x.map φ) :=
  map_image_general φ.toRingHom (fun _ _ => φ.commutes _) x

theorem map_top (a : GLFlag g) (x : Flag g R) :
    (top a x).map φ = top a (x.map φ) := by
  rw [top,top,← map_image]; rfl

theorem act_map (ha : Admissible a x) : act a (x.map φ) = (act a x).map φ :=
  (act_map_general φ.toRingHom (fun _ _ => φ.commutes _) ha).2

theorem Admissible.map (ha : Admissible a x) : Admissible a (x.map φ) :=
  (act_map_general φ.toRingHom (fun _ _ => φ.commutes _) ha).1

theorem admissible_map_iff [IsLocalHom φ] : Admissible a (x.map φ) ↔ Admissible a x := by
  rw [admissible_iff, admissible_iff, ← map_top]
  change IsUnit (φ.mapMatrix _).det ↔ _
  rw [← φ.map_det]
  exact isUnit_map_iff φ _

end map

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Flags
