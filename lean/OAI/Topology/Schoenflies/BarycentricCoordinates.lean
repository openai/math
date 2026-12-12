import OAI.Topology.Schoenflies.PolygonalApproximation

/-!
Barycentric coordinates at a polygon vertex locate a diagonal that avoids the other edges.
-/

namespace OAI.Topology.Schoenflies.BarycentricCoordinates

open Set Function Filter _root_.Topology Metric Module Complex
open scoped ContDiff NNReal _root_.Topology Function Complex Real
noncomputable section

section Affine
variable {A B C x : ℂ}
variable (A B C)

def left (x : ℂ) : ℝ := cross (x-B) (C-B) / cross (A-B) (C-B)

def right (x : ℂ) : ℝ := left C B A x

def height (x : ℂ) : ℝ := left A B C x + right A B C x

def InOpenCone (x : ℂ) : Prop := 0 < left A B C x ∧ 0 < right A B C x

def InOpenTriangle (x : ℂ) : Prop := InOpenCone A B C x ∧ height A B C x < 1

variable {A B C}

lemma cross_skew (x y) : cross x y = -cross y x := by unfold cross; ring

lemma cross_ne_zero_swap (k : cross (A-B) (C-B) ≠ 0) : cross (C-B) (A-B) ≠ 0 := by
  rwa [cross_skew, neg_ne_zero]

@[simp] lemma left_origin : left A B C B = 0 := by simp [left, cross]

lemma left_first (k : cross (A-B) (C-B) ≠ 0) : left A B C A = 1 := div_self k

@[simp] lemma left_third : left A B C C = 0 := by simp [left, cross]; ring_nf; tauto

lemma left_affine (P Q : ℂ) (a c : ℝ) (k : a+c = 1) :
    left A B C (a • P + c • Q) = a * left A B C P+c * left A B C Q := by
 unfold left; rw [← mul_div_assoc, ←mul_div_assoc, ←add_div]
 congr 1; simp only [cross, add_re, add_im, sub_re, sub_im, smul_re, smul_im, smul_eq_mul]
 rw [eq_sub_of_add_eq k]; ring

lemma right_affine (P Q : ℂ) (a c : ℝ) (k : a+c = 1) :
    right A B C (a • P+c • Q) = a*right A B C P+c*right A B C Q :=
  left_affine P Q a c k

lemma height_affine (P Q : ℂ) (a c : ℝ) (k : a+c = 1) :
    height A B C (a • P+c • Q) = a*height A B C P+c*height A B C Q := by
 unfold height; rw [left_affine _ _ _ _ k, right_affine _ _ _ _ k]; ring

lemma decompose (k : cross (A-B) (C-B) ≠ 0) (x : ℂ) :
    x-B = left A B C x • (A-B)+right A B C x • (C-B) := by
 have w (x:ℂ) : right A B C x= cross (A-B) (x-B) / cross (A-B) (C-B) := by rw[right,left,cross_skew (x-B),cross_skew (C-B),neg_div_neg_eq]
 rw [w, left]; apply Complex.ext
 · simp only [add_re, smul_re, smul_eq_mul]; field_simp; unfold cross; ring
 simp only [add_im, smul_im, smul_eq_mul]; field_simp; unfold cross; ring

lemma height_first (k : cross (A-B) (C-B) ≠ 0) : height A B C A = 1 := by
  unfold height right; rw[left_first k, left_third, add_zero]

lemma mem_right_side (k : cross (A-B) (C-B) ≠ 0) {y} (v : left A B C y = 0)
 (m : 0 ≤ right A B C y) (n : height A B C y ≤ 1) : y ∈ segment ℝ B C := by
 have w : y-B=right A B C y • (C-B) := by rw [decompose k y,v,zero_smul,zero_add]
 refine ⟨1-right A B C y, right A B C y, ?_, m, ?_, ?_⟩
 · rwa [height, v, zero_add, ←sub_nonneg] at n
 · ring
 rw [sub_smul, one_smul]; rw [smul_sub] at w; grind

end Affine

variable {A B C x P Q : ℂ} {E : Set (ℂ × ℂ)} {V : Set ℂ}

private lemma height_swap (x : ℂ) : height A B C x = height C B A x := add_comm ..

private lemma inOpenCone_iff (k : cross (A-B) (C-B) ≠ 0) (h : height A B C x < 1)
 (a : ∀s ∈ segment ℝ B A, s ∈ segment ℝ P Q → s = A)
 (c : ∀s ∈ segment ℝ B C, s ∈ segment ℝ P Q → s = C)
 (p : x ∈ segment ℝ P Q) :
      InOpenCone A B C x ↔ 0 ≤ left A B C x ∧ 0 ≤ right A B C x := by
 refine ⟨fun t => ⟨t.1.le, t.2.le⟩, ?_⟩
 rintro ⟨q, l⟩
 rcases eq_or_lt_of_le q with q|q
 · have w := c x (mem_right_side k q.symm l h.le) p
   exact (not_lt_of_ge ((height_swap (A := C) (C := A) (B := B) x).symm.trans (by
             rw [w]; exact height_first (cross_ne_zero_swap k))).ge h).elim
 rcases eq_or_lt_of_le l with l|l
 · have w :=
     a x (mem_right_side (cross_ne_zero_swap k) l.symm q.le ((height_swap x).trans_lt h).le) p
   exact (not_lt_of_ge ((show height A B C x = 1 by rw [w]; exact height_first k).ge) h).elim
 exact ⟨q, l⟩

@[simp] private lemma continuous_left (A B C) : Continuous (left A B C) := by
  unfold left cross; fun_prop

private lemma inOpenTriangle_of_segment {s r : ℂ} (k : cross (A-B) (C-B) ≠ 0)
 (a : ∀s ∈ segment ℝ B A, s ∈ segment ℝ P Q → s = A)
 (c : ∀s ∈ segment ℝ B C, s ∈ segment ℝ P Q → s = C)
 (q : s ∈ segment ℝ P Q) (v : r ∈ segment ℝ P Q) (j : InOpenTriangle A B C s)
 (m : height A B C r ≤ height A B C s) : InOpenTriangle A B C r := by
 let T := segment ℝ s r
 have t : T ⊆ segment ℝ P Q := (convex_segment ..).segment_subset q v
 have H : ∀z : T, height A B C z.val < 1 := by
   rintro ⟨z, α, β, u, w, e, rfl⟩
   rw [height_affine _ _ _ _ e]
   nlinarith [j.2]
 let U : Set T := {z | InOpenCone A B C z.val}
 let : PreconnectedSpace T :=
   isPreconnected_iff_preconnectedSpace.mp (convex_segment ..).isPreconnected
 have V : ∀z : T, z ∈ U := fun z => (?_ : U = univ) ▸ trivial
 · exact ⟨V ⟨r, right_mem_segment ..⟩, m.trans_lt j.2⟩
 apply IsClopen.eq_univ ?_ ⟨⟨s, left_mem_segment ..⟩, j.1⟩
 have D : U={z:T| 0≤left A B C z.val ∧ 0≤right A B C z.val} := by
    ext z; exact inOpenCone_iff k (H z) a c (t z.prop)
 refine ⟨D ▸ ?_, ?_⟩
 · exact (isClosed_le continuous_const ((continuous_left ..).comp continuous_subtype_val)).inter
     (isClosed_le continuous_const ((continuous_left ..).comp continuous_subtype_val))
 exact (isOpen_lt continuous_const ((continuous_left ..).comp continuous_subtype_val)).inter
     (isOpen_lt continuous_const ((continuous_left ..).comp continuous_subtype_val))

structure IncidentEdges (B A C : ℂ) (V : Set ℂ) (E : Set (ℂ × ℂ)) : Prop where
 noncollinear : cross (A-B) (C-B) ≠ 0
 finite : V.Finite
 endpoints_mem (p q : ℂ) : (p, q) ∈ E → p ∈ V ∧ q ∈ V
 incident_or_disjoint (p q : ℂ) : (p, q) ∈ E → segment ℝ p q ⊆ segment ℝ B A ∨ segment ℝ p q ⊆ segment ℝ B C ∨
        (∀y ∈ segment ℝ B A, y ∈ segment ℝ p q → y = A) ∧
        (∀y ∈ segment ℝ B C, y ∈ segment ℝ p q → y = C)
 endpoint_of_height_one (p : ℂ) : p ∈ V → height A B C p = 1 → p = A ∨ p = C
 not_both_height_one (p q : ℂ) : (p, q) ∈ E → ¬(height A B C p = 1 ∧ height A B C q = 1)

def OffEdges (E : Set (ℂ × ℂ)) (x : ℂ) : Prop := ∀ p q : ℂ, (p, q) ∈ E→ x ∉ segment ℝ p q

lemma notMem_right_side (k : InOpenCone A B C x) : x ∉ segment ℝ B C := by
 rintro ⟨e, f, d, h, u, r⟩
 have l := left_affine (A := A) B C e f u (B := B) (C := C)
 rw [r] at l; simp only [left_origin, left_third, mul_zero, add_zero] at l; exact ne_of_gt k.1 l

lemma notMem_left_side (k : InOpenCone A B C x) : x ∉ segment ℝ B A :=
  notMem_right_side (A := C) (C := A) (show InOpenCone C B A x from ⟨k.2, k.1⟩)

private lemma segment_meets_openTriangle (_t : cross (A-B) (C-B) ≠ 0) (hx : InOpenCone A B C x)
    (hp : height A B C P < 1) (w : height A B C x = 1) :
 ∃ y ∈ segment ℝ P x, InOpenTriangle A B C y := by
 let U : ℝ→ℂ := fun t => t • P+(1-t) • x
 have k := (show Continuous U by unfold U; fun_prop)
 have m : U 0=x := by simp [U]
 have q : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 ∧ 0 < t ∧ InOpenCone A B C (U t) := by
    have h : IsOpen {z| InOpenCone A B C z} := (isOpen_lt continuous_const (continuous_left ..)).inter
                 (isOpen_lt continuous_const (continuous_left ..))
    have k₁ : ∀ᶠ t in 𝓝 0, InOpenCone A B C (U t) :=
      k.continuousAt (h.mem_nhds (x := U 0) (m.symm ▸ hx))
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (0 : ℝ) <
            1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds,
        k₁.filter_mono nhdsWithin_le_nhds] with u u' v i
    exact ⟨v, u', i⟩
 obtain ⟨v, h, n, Q⟩ := q.exists
 refine ⟨_, ⟨v, 1-v, n.le, by linarith, by ring, rfl⟩, Q, ?_⟩
 rw [height_affine _ _ _ _ (by ring), w]
 nlinarith

private lemma offEdges_or_lower_vertex (H : IncidentEdges B A C V E) (k : InOpenTriangle A B C x) :
    (OffEdges E x) ∨ ∃ p ∈ V, InOpenTriangle A B C p ∧ height A B C p ≤ height A B C x := by
 by_cases M : OffEdges E x
 · left; exact M
 unfold OffEdges at M
 push Not at M
 obtain ⟨p, q, m, b⟩ := M
 obtain (a|c|⟨a,c⟩) := H.incident_or_disjoint p q m
 · exact absurd (a b) (notMem_left_side k.1)
 · exact absurd (c b) (notMem_right_side k.1)
 right
 have l : height A B C p ≤ height A B C x ∨ height A B C q ≤ height A B C x := by
   obtain ⟨i, j, e, h, s, r⟩ := b; rw [←r, height_affine _ _ _ _ s]
   by_contra! R; obtain ⟨R, S⟩ := R
   rcases le_total (height A B C p) (height A B C q) with u|u
   · rw [eq_sub_of_add_eq s] at R; nlinarith [mul_nonneg h (sub_nonneg.mpr u)]
   rw [eq_sub_of_add_eq (show j+i = 1 by linarith)] at S; nlinarith [mul_nonneg e (sub_nonneg.mpr u)]
 cases l with
 | inl l=> exact ⟨_,(H.endpoints_mem p q m).1,inOpenTriangle_of_segment H.noncollinear a c b (left_mem_segment ..) k l,l⟩
 | inr l=> exact ⟨_,(H.endpoints_mem p q m).2,inOpenTriangle_of_segment H.noncollinear a c b (right_mem_segment ..) k l,l⟩

lemma collinear_of_height (d : cross (A-B) (C-B) ≠ 0) (h : height A B C x = 1) :
    cross (x-A) (C-A) = 0 := by
 unfold height right left at h
 rw [cross_skew (C-B), div_neg_eq_neg_div] at h
 field_simp at h
 unfold cross at *
 simp only [Complex.sub_re, Complex.sub_im] at *
 nlinarith [h]

lemma height_diagonal (d : cross (A-B) (C-B) ≠ 0) (h : x ∈ openSegment ℝ A C) :
    InOpenCone A B C x ∧ height A B C x = 1 := by
 obtain ⟨i, j, u, v, e, rfl⟩ := h
 have l : left A B C (i • A+j • C) = i := by rw [left_affine _ _ _ _ e,left_third,left_first d]; ring
 have r : right A B C (i • A+j • C)=j := by rw [right_affine _ _ _ _ e]; unfold right; rw [left_third,left_first (cross_ne_zero_swap d)]; ring
 exact ⟨⟨lt_of_lt_of_le u l.ge, lt_of_lt_of_le v r.ge⟩, by rw [height, l, r]; exact e⟩

lemma inOpenCone_ray {p} (k : InOpenCone A B C x) (h : p ∈ openSegment ℝ B x) :
    InOpenCone A B C p ∧ height A B C p < height A B C x := by
 obtain ⟨i, j, u, v, e, rfl⟩ := h
 have l : left A B C (i • B+j • x)=j * left A B C x := by rw [left_affine _ _ _ _ e,left_origin]; ring
 have w : right A B C (i • B+j • x)=j * right A B C x := by rw [right,left_affine _ _ _ _ e,left_origin]; simp [right]
 refine ⟨⟨?_, ?_⟩, ?_⟩
 · exact l ▸ mul_pos v k.1
 · exact w ▸ mul_pos v k.2
 rw[height, l, w, ←mul_add]; exact mul_lt_of_lt_one_left (add_pos k.1 k.2) (by linarith)

include B V E in
lemma diagonal_offEdges (F : IncidentEdges B A C V E) (u : ∀x, InOpenTriangle A B C x →
      OffEdges E x) (k : x ∈ openSegment ℝ A C) :
    OffEdges E x := by
 obtain ⟨c, e⟩ := height_diagonal F.noncollinear k
 intro p q y h
 by_cases a : height A B C p < 1
 · obtain ⟨t, v, l⟩ := segment_meets_openTriangle F.noncollinear c a e
   exact u t l p q y ((convex_segment ..).segment_subset (left_mem_segment ..) h v)
 by_cases b : height A B C q < 1
 · obtain ⟨t, v, l⟩ := segment_meets_openTriangle F.noncollinear c b e
   exact u t l p q y ((convex_segment ..).segment_subset (right_mem_segment ..) h v)
 have N : x ∉ V := by
    intro t
    obtain f|f:= F.endpoint_of_height_one x t e
    · subst x; exact notMem_left_side c (right_mem_segment ..)
    · subst x; exact notMem_right_side c (right_mem_segment ..)
 exact F.not_both_height_one p q y (by
   obtain ⟨i, j, w, t, s, rfl⟩ := h
   have l : 0 < i := w.lt_of_ne fun l => N (by
     have n : i = 0 := l.symm
     rw [n, zero_smul, zero_add, show j = 1 by linarith, one_smul]
     exact (F.endpoints_mem p q y).2)
   have m : 0 < j := t.lt_of_ne fun l => N (by
     have n : j = 0 := l.symm
     rw [n,zero_smul, add_zero, show i=1 by linarith,one_smul]; exact (F.endpoints_mem p q y).1)
   have e1 : 1 ≤ height A B C p := le_of_not_gt a
   have e2 : 1 ≤ height A B C q := le_of_not_gt b
   rw [height_affine _ _ _ _ s] at e
   constructor
   · by_contra n
     nlinarith [e1.lt_of_ne (Ne.symm n), mul_le_mul_of_nonneg_left e2 t]
   by_contra n
   nlinarith [e2.lt_of_ne (Ne.symm n), mul_le_mul_of_nonneg_left e1 w])

/-- Main diagonal criterion. -/
lemma exists_clear_diagonal (F : IncidentEdges B A C V E) :
   (∀ z ∈ openSegment ℝ A C, InOpenCone A B C z ∧ OffEdges E z ∧
     ∀ y ∈ openSegment ℝ B z, InOpenTriangle A B C y ∧ OffEdges E y) ∨
   ∃ p ∈ V, InOpenTriangle A B C p ∧ ∀ z ∈ openSegment ℝ B p, InOpenTriangle A B C z ∧
     OffEdges E z := by
 classical
 let s := V ∩ {x | InOpenTriangle A B C x}
 rcases s.eq_empty_or_nonempty with n|n
 · left
   have H (p) (d : InOpenTriangle A B C p) : OffEdges E p := by
      obtain e|⟨p,x,h,k⟩ := offEdges_or_lower_vertex F d; exact e
      exact False.elim ((n ▸ (And.intro x h : p ∈ s) : p ∈ (∅:Set ℂ)))
   refine fun z t => ⟨(height_diagonal F.noncollinear t).1, diagonal_offEdges F H t, fun y v => ?_⟩
   let r := inOpenCone_ray (height_diagonal F.noncollinear t).1 v; let e : InOpenTriangle A B C y := ⟨r.1, r.2.trans_le (height_diagonal F.noncollinear t).2.le⟩
   exact ⟨e, H _ e⟩
 right
 let k := F.finite.inter_of_left {x| InOpenTriangle A B C x}
 let p := k.toFinset
 obtain ⟨z, m, l⟩ := Finset.exists_min_image p (height A B C) (by obtain ⟨v, h⟩ := n; exact ⟨v, k.mem_toFinset.mpr h⟩)
 have e : z ∈ s := k.mem_toFinset.mp m; have t : InOpenTriangle A B C z := e.2
 refine ⟨z, e.1, t, fun x hx => ?_⟩
 obtain ⟨a, c⟩ := inOpenCone_ray t.1 hx
 let h : InOpenTriangle A B C x := ⟨a, c.trans t.2⟩
 refine ⟨h, ?_⟩; by_contra d
 obtain H|⟨q,v,r,k'⟩:= offEdges_or_lower_vertex F h
 · exact d H
 exact (l _ (k.mem_toFinset.mpr ⟨v, r⟩)).not_gt (k'.trans_lt c)

end

end OAI.Topology.Schoenflies.BarycentricCoordinates
