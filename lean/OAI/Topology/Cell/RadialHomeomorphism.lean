import OAI.Geometry.DifferentialTopology.LocalSmoothMaps
import OAI.Topology.Cell.Basic

/-!
Extend a homeomorphism between unit spheres along rays. Piecewise linear changes of radius move
an inner surface and fix points beyond an outer surface.
-/

/-! Heights and changes of angle. -/

namespace OAI.Topology.Cell.RadialHomeomorphism

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {X : Type} [TopologicalSpace X] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

-- Standard directions with compact angular factor.
abbrev Directions(E : Type)[NormedAddCommGroup E] := sphere (0 : E) 1

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma norm_direction (s : Directions E) : ‖s.val‖ = 1 := mem_sphere_zero_iff_norm.mp s.prop

omit [FiniteDimensional ℝ E] in
lemma norm_ray (s : Directions E) (r : ℝ) (h : 0 ≤ r) : ‖r•s.val‖ = r := by
 rw [norm_smul_of_nonneg h, norm_direction, mul_one]

def dir {x : E} (h : x ≠ 0) : Directions E :=
 ⟨‖x‖⁻¹•x, mem_sphere_zero_iff_norm.mpr (by simp[norm_smul, norm_ne_zero_iff.mpr h])⟩

omit [FiniteDimensional ℝ E] in
theorem norm_smul_dir {x : E} (h : x ≠ 0) : x = ‖x‖•(dir h).val :=
   (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _).symm

omit [FiniteDimensional ℝ E] in
theorem dir_smul {x : E} (h : x ≠ 0) (u : Directions E) (r : ℝ) (a : 0 ≤ r) (b : x = r•u.val) :
    dir h = u :=
 Subtype.ext ((smul_right_injective _ (norm_ne_zero_iff.mpr h)) ((norm_smul_dir h).symm.trans (by
    conv_lhs => rw [b]
    rw [show ‖x‖=r by rw[b]; exact norm_ray u r a])))

open scoped Classical

def ofPolar (f : Directions E→ℝ→F) (x : E) : F := if h : x = 0 then 0 else f (dir h) ‖x‖

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
@[simp] lemma ofPolar_zero (f : Directions E→ℝ→F) : ofPolar f 0 = 0 := by
  rw [ofPolar, dite_eq_left rfl]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
lemma ofPolar_ray {f : Directions E→ℝ→F} (u : Directions E) (h : f u 0 = 0) (r : ℝ) (a : 0 ≤ r) :
    ofPolar f (r•u.val) = f u r := by
 rw [ofPolar]; split_ifs with e
 · rw [show r = 0 by rw [← norm_ray u r a, e, norm_zero], h]
 rw [dir_smul e u r a rfl, norm_ray u r a]

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem continuous_family {f : X→Directions E→ℝ→F}
    (c : Continuous fun z : X×Directions E×ℝ => f z.1 z.2.1 z.2.2) (z : ∀ x u, f x u 0 = 0) :
    Continuous fun p : X×E => ofPolar (f p.1) p.2 := by
 rw [continuous_iff_continuousAt]
 rintro ⟨x, a⟩
 rcases eq_or_ne a 0 with rfl|n
 · rw [ContinuousAt, ofPolar_zero]
   intro S h
   change ∀ᶠ p : X×E in 𝓝 (x, 0), ofPolar (f p.1) p.2 ∈ S
   filter_upwards [OAI.Topology.Compactness.eventually_forall_of_prod_nhds
         (isCompact_univ (X := Directions E))
       (q := fun p u => f p.1 u ‖p.2‖ ∈ S) (y := (x, (0 : E))) fun u _ =>
       show ∀ᶠ v : (X×E)×Directions E in 𝓝 ((x, 0), u), f v.1.1 v.2 ‖v.1.2‖ ∈ S from
       (c.comp (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd.norm))).tendsto _ (by simpa [z] using h)] with p d
   unfold ofPolar; split_ifs
   · exact mem_of_mem_nhds h
   exact d _ trivial
 let T: Set (X×E):={p|p.2≠0}
 have m : IsOpen T := isOpen_ne_fun continuous_snd continuous_const
 apply ContinuousOn.continuousAt (s := T) _ (m.mem_nhds n)

 rw [continuousOn_iff_continuous_domRestrict]
 have u : Continuous fun p : T => dir (show p.val.2 ≠ 0 from p.prop) := by
   unfold dir; exact Continuous.subtype_mk (by fun_prop (disch := intros t; exact norm_ne_zero_iff.mpr t.prop)) _
 refine (c.comp (continuous_subtype_val.fst.prodMk
       (u.prodMk continuous_subtype_val.snd.norm))).congr ?_
 intro t; symm; unfold Set.domRestrict ofPolar
 exact dite_eq_right (show t.val.2 ≠ 0 from t.prop)

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem continuous_ofPolar {f : Directions E→ℝ→F} (c : Continuous (uncurry f))
    (z : ∀ u, f u 0 = 0) :
    Continuous (ofPolar f) :=
 (continuous_family (f := fun _ : E => f) (c.comp continuous_snd) (fun _ => z)).comp
   (continuous_id.prodMk continuous_id)

/-- Map a ray by changing its direction while preserving its radial coordinate. -/
private def mapRay (g : Directions E ≃ₜ Directions F) : Directions E→ ℝ→ F :=
  fun s r => r• (g s).val

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma mapRay_apply (g : Directions E ≃ₜDirections F) (s : Directions E) (r : ℝ)
    (h : 0 ≤ r) :
   ofPolar (mapRay g) (r•s.val) = r•(g s).val := ofPolar_ray s (zero_smul ..) r h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma mapRay_inverse (g : Directions E≃ₜDirections F) (x : E) :
   ofPolar (mapRay g.symm) (ofPolar (mapRay g) x) = x := by
 rcases eq_or_ne x 0 with rfl|n
 · simp
 rw [norm_smul_dir n, mapRay_apply g _ _ (norm_nonneg _), mapRay_apply _ _ _ (norm_nonneg _),
       g.symm_apply_apply]

omit [FiniteDimensional ℝ F] in
private lemma continuous_mapRay (g : Directions E≃ₜDirections F) :
    Continuous (ofPolar (mapRay g)) :=
    continuous_ofPolar (by unfold uncurry mapRay;fun_prop) (fun _ => zero_smul ..)

def cone (g : Directions E≃ₜDirections F) : E≃ₜF :=
 ⟨⟨_, _, mapRay_inverse g, mapRay_inverse g.symm⟩, continuous_mapRay _, continuous_mapRay _⟩

@[simp] lemma cone_zero(g : Directions E≃ₜDirections F) : (cone g) 0 = 0 := ofPolar_zero _

lemma cone_smul(g : Directions E≃ₜDirections F) (s : Directions E) (r : ℝ) (h : 0 ≤ r) :
    (cone g) (r•s.val) = r•(g s).val :=
 mapRay_apply _ _ _ h

@[simp] lemma cone_dir(g : Directions E≃ₜDirections F) (s : Directions E) :
    cone g s.val = (g s).val := by
 rw [← one_smul ℝ s.val, cone_smul _ _ _ zero_le_one, one_smul]

@[simp] lemma norm_cone(g : Directions E≃ₜDirections F) (x : E) : ‖cone g x‖ = ‖x‖ := by
 rcases eq_or_ne x 0 with rfl|n
 · simp
 rw [norm_smul_dir n, cone_smul _ _ _ (norm_nonneg _), norm_ray _ _ (norm_nonneg _),
     norm_ray _ _ (norm_nonneg _)]

theorem continuous_cone_family {g : X→Directions E≃ₜDirections F}
    (c : Continuous fun z : X×Directions E => g z.1 z.2) :
    Continuous fun z : X×E => cone (g z.1) z.2 :=
 continuous_family (f := fun x => mapRay (g x))
  (continuous_snd.snd.smul (continuous_subtype_val.comp
        (c.comp (continuous_fst.prodMk continuous_snd.fst))))
  (fun _ _ => zero_smul ..)

/-- A radial adjustment sending `a` to `b` and fixing radii beyond `m` when `0 < a < m`. -/
def adjust (a b m r : ℝ) := r+(b-a) * min (r/a) (max 0 ((m-r)/(m-a)))

section
variable {a b m r : ℝ}

@[simp] theorem adjust_zero (a b m) : adjust a b m 0 = 0 := by
 rw[adjust, zero_div, min_eq_left (le_max_left ..)];ring

lemma adjust_lo (p : 0 < a) (q : a < m) (l : r ≤ a) :
    adjust a b m r = b*(r/a) := by
 rw[adjust, min_eq_left (le_trans (div_le_one p|>.mpr l) (le_max_of_le_right
        ((one_le_div (show 0<m-a by linarith)).mpr (by linarith))))]
 rw [sub_mul, ←mul_div_assoc a, mul_div_cancel_left₀ _ p.ne'];ring

lemma adjust_mid (p : 0 < a) (q : a < m) (l : a ≤ r) (u : r ≤ m) :
  adjust a b m r = b+ (m-b)*((r-a)/(m-a)) := by
 rw [adjust, max_eq_right (div_nonneg (sub_nonneg.mpr u) (by linarith)),
     min_eq_right (le_trans ((div_le_one (show 0 < m-a by linarith)).mpr (by linarith))
              ((one_le_div p).mpr l))]
 have : m-a ≠ 0 := sub_ne_zero.mpr q.ne'
 field_simp;ring

lemma adjust_hi (p : 0 < a) (q : a < m) (l : m ≤ r) :
 adjust a b m r = r := by
 rw[adjust, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l) (by linarith)),
  min_eq_right (show 0 ≤ r/a from div_nonneg (by linarith) p.le)];ring

lemma adjust_at_inner (b) (p : 0 < a) (q : a < m) : adjust a b m a = b := by
 rw [adjust_lo p q le_rfl, div_self p.ne', mul_one]

lemma strictMono_adjust (p : 0 < a) (q : a < m) (k : 0 < b) (i : b < m) :
    StrictMono (adjust a b m) := by
 intro x y h
 have r0 : 0< m-a:=by linarith
 have r1 : 0<m-b:=by linarith
 rcases le_or_gt x a with u|u
 · rw [adjust_lo p q u]
   rcases le_or_gt y a with t|t
   · rw[adjust_lo p q t];gcongr
   apply lt_of_le_of_lt (mul_le_of_le_one_right k.le ((div_le_one p).mpr u))
   rcases le_or_gt y m with v|v
   · rw [adjust_mid p q t.le v]
     exact lt_add_of_pos_right _ (by have : 0 < y-a := sub_pos.mpr t; positivity)
   rw [adjust_hi p q v.le];linarith
 rcases le_or_gt x m with v|v
 · rw [adjust_mid p q u.le v]
   rcases le_or_gt y m with t|t
   · rw [adjust_mid p q (u.trans h).le t]; gcongr
   rw[adjust_hi p q t.le]
   have :=
     mul_le_of_le_one_right r1.le (show (x-a)/(m-a) ≤ 1 from (div_le_one r0).mpr (by linarith))
   linarith
 rw [adjust_hi p q v.le, adjust_hi p q (v.trans h).le];exact h

lemma adjust_inverse (p : 0 < a) (q : a < m) (k : 0 < b) (i : b < m) :
  LeftInverse (adjust b a m) (adjust a b m) := by
 intro x
 have d : 0 < m-a := sub_pos.mpr q
 have j : 0 < m-b := sub_pos.mpr i
 rcases le_or_gt x a with u|u
 · rw [adjust_lo k i ((strictMono_adjust p q k i).monotone u |>.trans_eq (adjust_at_inner b p q)),
       adjust_lo p q u]
   field_simp
 rcases le_or_gt x m with v|v
 · rw [adjust_mid k i ((adjust_at_inner b p q).symm.le.trans
         ((strictMono_adjust p q k i).monotone u.le))
    ((strictMono_adjust p q k i).monotone v |>.trans_eq (adjust_hi p q le_rfl)),
      adjust_mid p q u.le v]
   field_simp;ring
 rw [adjust_hi p q v.le, adjust_hi k i v.le]

lemma adjust_nonneg (p : 0 < a) (q : a < m) (k : 0 < b) (i : b < m) (h : 0 ≤ r) :
    0 ≤ adjust a b m r :=
  (adjust_zero ..) ▸ (strictMono_adjust p q k i).monotone h

end

structure Height (k m : Directions E→ℝ) : Prop where
  cont : Continuous k
  pos(s) : 0 < k s
  lt(s) : k s < m s
  outer : Continuous m

variable {k l m : Directions E→ℝ}

def resizeRay (k l m : Directions E→ℝ) (u : Directions E) (r : ℝ) : E :=
  adjust (k u) (l u) (m u) r • u.val

omit [FiniteDimensional ℝ E] in
lemma resizeRay_zero (k l m : Directions E→ℝ) (u) : resizeRay k l m u 0 = 0 := by simp [resizeRay]

lemma continuous_resizeRay (p : Height k m) (l : Directions E→ℝ) (b : Continuous l) :
   Continuous (ofPolar (resizeRay k l m)) := by
 refine continuous_ofPolar ?_ (resizeRay_zero _ _ _)
 have hp := p.cont; have ho := p.outer
 have n (s) : k s ≠ 0 := (p.pos s).ne'
 have j (s) : m s-k s ≠ 0 := sub_ne_zero.mpr (p.lt s).ne'
 unfold uncurry resizeRay adjust; fun_prop (disch:= intros;first|apply n|apply j)

omit [FiniteDimensional ℝ E] in
lemma resizeRay_inverse (p : Height k m) (q : Height l m) :
    LeftInverse (ofPolar (resizeRay l k m)) (ofPolar (resizeRay k l m)) := fun x => by
 rcases eq_or_ne x 0 with rfl|n
 · simp
 rw [norm_smul_dir n, ofPolar_ray _ (resizeRay_zero ..) _ (norm_nonneg _)]
 rw [resizeRay, ofPolar_ray _ (resizeRay_zero ..) _
       (adjust_nonneg (p.pos _) (p.lt _) (q.pos _) (q.lt _) (norm_nonneg _))]
 rw [resizeRay, adjust_inverse (p.pos _) (p.lt _) (q.pos _) (q.lt _)]

def shift (p : Height k m) (q : Height l m) : E ≃ₜ E :=
   ⟨⟨_, _, resizeRay_inverse p q, resizeRay_inverse q p⟩, continuous_resizeRay p l q.cont,
       continuous_resizeRay q k p.cont⟩

@[simp] lemma shift_symm (p : Height k m) (q : Height l m) : (shift p q).symm = shift q p := rfl

lemma shift_axis (p : Height k m) (q : Height l m) (s : Directions E) (r : ℝ) (h : 0 ≤ r) :
  shift p q (r•s.val) = adjust (k s) (l s) (m s) r • s.val := ofPolar_ray s (resizeRay_zero ..) r h

@[simp] lemma shift_zero (p : Height k m) (q : Height l m) : shift p q 0 = 0 := ofPolar_zero _

lemma norm_shift (p : Height k m) (q : Height l m) (s : Directions E) (r : ℝ) (h : 0 ≤ r) :
  ‖shift p q (r•s.val)‖ = adjust (k s) (l s) (m s) r := by
 rw [shift_axis p q s r h]
 exact norm_ray s _ (adjust_nonneg (p.pos _) (p.lt _) (q.pos _) (q.lt _) h)

end

end OAI.Topology.Cell.RadialHomeomorphism
