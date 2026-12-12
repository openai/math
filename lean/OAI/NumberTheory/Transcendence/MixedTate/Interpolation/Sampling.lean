module

public import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Count

/-!
# Building a label cube for arithmetic interpolation

We complete the sampling proof.

* Start with a sampler ready at the two necessary lengths.
* Make a fine coordinate grid. Each column comes with grid costs
  for the log-ratios of rows to the denominator row (see `col_close`
  for the precise approximation).
* We do this both with columns filling out the grid and with
  suffix columns distributed according to our sampler.
* Pinning the total cost on an initial segment sets us up for
  the counting results.
* `Labeling.criterion` gives the finite targets to prove slice
  coverage by those counts; `samples` concludes.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation

open CurvePeriods.Pair.Ultra Scales Filter Topology Finset NumberField

variable {F : Type} [Field F] [NumberField F]

namespace Labeling

/-! ## Grid -/

/-- Positive mesh size. It's harmless to take very fine grids. -/
theorem exists_resolution [Step] (F : Type) [Field F] [NumberField F] :
    ∃ n : ℕ, T ≤ n ∧ ∀ s : Position F, ‖s‖ ≤ (n:ℝ)⁻¹ → ‖shape s - 1‖ ≤ δ^2 := by
  obtain ⟨d,hd,h⟩ := Metric.continuousAt_iff.mp
    ((shape_continuous (F:=F)).continuousAt (x:=0)) _ (pow_pos δ_pos 2)
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop T).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop d⁻¹))).exists
  refine ⟨n,hn,fun s hs => ?_⟩
  simpa [dist_eq_norm] using (h (x:=s) (by
    simpa using hs.trans_lt (inv_lt_of_inv_lt₀ hd hn'))).le

section
variable [Step]

def resolution (F : Type) [Field F] [NumberField F] := (exists_resolution F).choose

theorem lower (F : Type) [Field F] [NumberField F] : T ≤ resolution F :=
  (exists_resolution F).choose_spec.1

theorem positive (F : Type) [Field F] [NumberField F] : 0 < resolution F :=
  lt_of_lt_of_le (Nat.pos_of_neZero T) (lower F)

def pos : (Axis F → ℤ) →+ Position F where
  toFun n i := n i / (resolution F : ℝ)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [add_div]

def Small (a : Axis F → ℤ) (R : ℕ := 2) := ∀ i, |a i| ≤ R * resolution F

theorem small_iff {a : Axis F → ℤ} {R : ℕ} :
    Small a R ↔ ‖pos a‖ ≤ R := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  refine forall_congr' fun i => ?_
  have h := Nat.cast_pos (α:=ℝ) |>.mpr (positive F)
  rw [Real.norm_eq_abs, pos,AddMonoidHom.coe_mk,ZeroHom.coe_mk,abs_div,abs_of_pos h,
    div_le_iff₀ h]
  norm_cast

def snap (s : Position F) (i : Axis F) : ℤ :=
  ⌊s i / (resolution F : ℝ)⁻¹⌋

def approx (s : Position F) := pos (snap s)

theorem approx_err (s : Position F) : ‖s - approx s‖ ≤ (resolution F : ℝ)⁻¹ := by
  have h := inv_pos.mpr (Nat.cast_pos (α:=ℝ) |>.mpr (positive F))
  refine (pi_norm_le_iff_of_nonneg h.le).mpr fun i => ?_
  change ‖s i - (snap s i:ℝ) / resolution F‖ ≤ _
  rw [div_eq_mul_inv,snap,Real.norm_of_nonneg (Int.sub_floor_div_mul_nonneg _ h)]
  exact (Int.sub_floor_div_mul_lt _ h).le

end

theorem approx_limit {s : Fam (Position F)} {s₀} (hs : ToLimit s s₀) :
    ToLimit (approx s) s₀ := by
  refine Close.limit (C:=base) (Close.symm ?_) hs
  exact (Price.of_norm_le (always (by
    intro
    exact (approx_err s).trans (inv_anti₀
      (Nat.cast_pos.mpr (Nat.pos_of_neZero T)) (by exact_mod_cast lower F))))).trans_saving smallδ

theorem approx_small {s : Fam (Position F)} {s₀} (hs : ToLimit s s₀) {R : ℕ} (hr : ‖s₀‖ < R) :
    Ev (Small (snap s) R) :=
  ((approx_limit hs).norm.eventually (gt_mem_nhds hr)).mono fun _ hi => small_iff.mpr hi.le

theorem shape_bound {s : Fam (Position F)} (hs : ‖s‖ ≪[base] 1) (i : Row) :
    ‖shape s i‖ ≪[base] 1 := by
  obtain ⟨_,ht⟩ := hs.exists_tendsto_of_norm
  exact Price.norm_of_tendsto (tendsto_pi_nhds.mp ((shape_continuous.tendsto _).comp ht) i)

theorem approx_shape {s : Fam (Position F)} (hs : ‖s‖ ≪[base] 1) (i : Row) :
    Close base δ (shape (approx s) i) (shape s i) := by
  have h : Close base δ (shape (approx s - s) i) 1 :=
    (Price.of_norm_le (always (by
      intro
      exact (norm_le_pi_norm (shape (approx s - s) - 1) i).trans
        ((exists_resolution F).choose_spec.2 _ (by rw [norm_sub_rev]; exact approx_err s))))).trans_saving
      (by price [δ_specs])
  simpa only [← Pi.mul_apply, ← shape_add, sub_add_cancel,one_mul] using h.mul_by (shape_bound hs i)

/-! ## Coordinates for suffix columns -/

section
omit [NumberField F]

def locate (v : Row → Arch F) : Position F :=
  pack fun b w => Complex.log (v (num b) w / v 2 w)

@[simp] theorem locate_one : locate (1 : Row → Arch F) = 0 := by
  ext ⟨_,_ | _,_⟩ <;> simp [locate,pack]

theorem continuousAt_locate : ContinuousAt (locate (F:=F)) 1 := by
  unfold locate
  refine pack_continuous.continuousAt.comp
    (continuousAt_pi.mpr fun b => continuousAt_pi.mpr fun w => ?_)
  have h (i : Row) : ContinuousAt (fun v : Row → Arch F => v i w) 1 :=
    ((continuous_apply w).comp (continuous_apply i)).continuousAt
  exact ((h _).div (h 2) one_ne_zero).clog (by simp)

theorem locate_spec {v : Row → Arch F} (hv : ∀ i w, v i w ≠ 0) :
    ∀ i, shape (locate v) i * v 2 = v i :=
  all_rows (fun b => by
    funext w
    rw [Pi.mul_apply,shape_num,locate,unpack_pack,
      Complex.exp_log (div_ne_zero (hv _ _) (hv _ _)),div_mul_cancel₀ _ (hv _ _)])
    (by simp)

end

/-! ## Finding a column -/

theorem search [Step] (p : Palette) (i : Row) (t : Arch F) :
    ∃ x, Allowed p i x ∧ ∀ y, Allowed p i y →
      ‖scaled x X - t‖ ≤ ‖scaled y X - t‖ + δ^2 := by
  let I := {x : 𝓞 F // Allowed p i x}
  have : Nonempty I := ⟨⟨1,.one ..⟩⟩
  let f (x : I) := ‖scaled x.val X - t‖
  obtain ⟨x,hx⟩ := exists_lt_of_ciInf_lt
    (lt_add_of_pos_right (iInf f) (pow_pos δ_pos 2))
  exact ⟨_,x.prop,fun y hy => hx.le.trans (add_le_add_left
    (ciInf_le (by exact ⟨0,Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩)
      (⟨y,hy⟩ : I)) _)⟩

def pick [Step] (p : Palette) (i : Row) (t : Arch F) := (search p i t).choose

theorem pick_close {p : Fam Palette} (h : Broad F p) (i : Row)
    {t : Fam (Arch F)} (ht : ‖t‖ ≪[base] 1) :
    Close base δ (scaled (pick p i t) X) t := by
  obtain ⟨y,hy,he⟩ := h i t ht
  exact (Price.of_norm_le (hy.mono fun _ => (search p i t).choose_spec.2 y)).trans_saving
    (he.saving.add (by price [δ_specs]))

/-! ## Labels

A label consists of grid coordinates and a sample from the suffix
support. The sample supplies a common scaling factor v close to 1.
When the coordinates match the sample, the column is that very
sample (eventually). Otherwise we pick a new column in the target
shape (adjusted by v) using the broad property.
-/

section
variable [Step]

abbrev Grid (F : Type) [Field F] [NumberField F] := {a : Axis F → ℤ // Small a}

local instance : Finite (Grid F) :=
  Set.finite_coe_iff.mpr ((Set.Finite.pi (fun _ => Set.finite_Icc _ _)).subset
    (fun _ h i _ => abs_le.mp (h i)))

abbrev A (μ : Fleet F) := Grid F × (Law.pi μ).supp

def box (μ : Fleet F) : Cube (Axis F) (A μ) where
  N := resolution F
  pos := positive F
  coord a := a.1.val
  bound a i := by simpa using a.1.prop i
  full a ha := by
    obtain ⟨b,hb⟩ := (Law.pi μ).nonempty
    exact ⟨(⟨a,fun i => by simpa using ha i⟩,⟨b,hb⟩),rfl⟩

variable {μ : Fleet F}

def v (x : Row → 𝓞 F) (i : Row) := scaled (x i) X

def factor (a : A μ) := v a.2.val 2

def ideal (a : A μ) (i : Row) :=
  shape ((box μ).posn a) i * factor a

def labelCoord (x : Row → 𝓞 F) := snap (locate (v x))

def Match (p : Palette) (a : A μ) :=
  (box μ).coord a = labelCoord a.2.val ∧ ∀ i, Allowed p i (a.2.val i)

open Classical in
def col (p : Palette) (a : A μ) : Row → 𝓞 F :=
  if Match p a then a.2.val else fun i => pick p i (ideal a i)

theorem col_allowed (p : Palette) (a : A μ) (i) : Allowed p i (col p a i) := by
  rw [col]
  split
  · rename_i h; exact h.2 i
  · exact (search ..).choose_spec.1

def labels (p : Palette) (μ : Fleet F) : Labels F where
  A := A μ
  finite := inferInstance
  box := box μ
  col := col p
  nz a i := (col_allowed p a i).rough.ne
  scale := X
  pos := Nat.cast_pos.mpr (Nat.pos_of_neZero _)

open Classical in
def draw (μ : Fleet F) (x : Row → 𝓞 F) : A μ :=
  if h : Small (labelCoord x) ∧ x ∈ (Law.pi μ).supp then
    (⟨_,h.1⟩,⟨x,h.2⟩)
  else (box μ).p0

def source (μ : Fleet F) := (Law.pi μ).map (draw μ)

end

variable [IsTotallyComplex F] {p : Fam Palette} {μ : Fam (Fleet F)}
variable (hs : Sampler p μ)

section
variable {a : [Step] → A μ} {x : Fam (Row → 𝓞 F)}
include hs

theorem near (hx : Ev (x ∈ (Law.pi μ).supp)) (i : Row) :
    Near (x i) ↑X :=
  (hs.slot i).near _ (hx.mono fun _ hi => Law.mem_supp_pi.mp hi i)

theorem centered (hx : Ev (x ∈ (Law.pi μ).supp)) :
    ToLimit (locate (v x)) 0 := by
  rw [← locate_one]
  exact continuousAt_locate.tendsto.comp (tendsto_pi_nhds.mpr (fun i => (near hs hx i).limit))

theorem factor_center (a : [Step] → A μ) : ToLimit (factor a) 1 :=
  (near hs (always a.2.prop) 2).limit

theorem draw_spec (hx : Ev (x ∈ (Law.pi μ).supp)) :
    Ev (Match p (draw μ x) ∧ col p (draw μ x) = x) := by
  have h := approx_small (centered hs hx) (R:=2) (by simp)
  filter_upwards [h,hx,ev_forall_static.mpr hs.supports] with _ h hx he
  have h' : Small (labelCoord x) ∧ x ∈ (Law.pi μ).supp := ⟨h,hx⟩
  rw [draw,dite_eq_left h']
  refine (and_iff_left_of_imp ?_).2 ?_
  · intro hm; rw [col,ite_eq_left hm]
  · exact ⟨rfl,fun i => he i _ (Law.mem_supp_pi.mp hx i)⟩

theorem source_specs :
    Ev ((source μ).map (col p) = Law.pi μ ∧
      ∀ a ∈ (source μ).supp, Match p a) := by
  have h : Ev (∀ x ∈ (Law.pi μ).supp, Match p (draw μ x) ∧ col p (draw μ x) = x) :=
    ev_forall.mpr fun _ => ev_imp.mpr (draw_spec hs)
  filter_upwards [h] with _ h
  rw [source,Law.map_map]
  refine ⟨(Law.map_congr (fun x hx => (h x hx).2)).trans (Law.map_id _), fun a ha => ?_⟩
  obtain ⟨x,hx,rfl⟩ := Law.mem_supp_map.mp ha
  exact (h x hx).1

omit hs [IsTotallyComplex F] in
theorem match_pos [Step] {p : Palette} {μ : Fleet F} {a : A μ} (ha : Match p a) :
    (box μ).posn a = approx (locate (v a.2.val)) := congrArg pos ha.1

theorem src_match (ha : Ev (a ∈ (source μ).supp)) : Ev (Match p a) :=
  ((source_specs hs).and ha).mono fun _ h => h.1.2 _ h.2

theorem src_pos (ha : Ev (a ∈ (source μ).supp)) : ToLimit ((box μ).posn a) 0 :=
  (approx_limit (centered hs (always a.2.prop))).congr'
    ((src_match hs ha).mono fun _ h => (match_pos h).symm)

theorem src_near (ha : Ev (a ∈ (source μ).supp)) (i : Row) :
    Near (col p a i) ↑X :=
  (near hs (always a.2.prop) i).congr
    ((src_match hs ha).mono fun _ h => by rw [col,ite_eq_left h])

theorem ideal_bound (a : [Step] → A μ) (i : Row) : ‖ideal a i‖ ≪[base] 1 :=
  price_mul_bound (shape_bound
    ((Price.of_norm_le (always (small_iff.mp a.1.prop))).trans (.const _)) i)
    (.norm_of_tendsto (factor_center hs a))

theorem col_close (a : [Step] → A μ) (i : Row) :
    Close base δ (scaled (col p a i) X) (ideal a i) := by
  by_cases hm : Ev (Match p a)
  · have hv : Ev (∀ i w, v a.2.val i w ≠ 0) := by
      refine ev_forall_static.mpr fun j => ev_forall_static.mpr fun w =>
        (tendsto_pi_nhds.mp (near hs (always a.2.prop) j).limit w).eventually_ne one_ne_zero
    have h := (approx_shape (.norm_of_tendsto (centered hs (always a.2.prop))) i).symm.mul_by
      (.norm_of_tendsto (factor_center hs a))
    refine (h.congr_left ?_).congr_right ?_
    · filter_upwards [hm,hv] with _ hm hv
      rw [factor,locate_spec hv,col,ite_eq_left hm]
      rfl
    · filter_upwards [hm] with _ hm
      rw [ideal,match_pos hm]
  · exact (pick_close hs.broad i (ideal_bound hs a i)).congr_left
      ((ev_not.mpr hm).mono fun _ h => by rw [col,ite_eq_right h])

end

/-! ## Tuples -/

variable {m n d : ℕ} {r : Request F}

section
omit [IsTotallyComplex F]

variable [Step] {μ : Fleet F} (p : Palette)

abbrev Tuple (μ : Fleet F) (m : ℕ) := Fin m → A μ

def stamp (x : Tuple μ m) := ∏ j, col p (x j)

def D (r : Request F) (x : Tuple μ m) := r.c * stamp p x

def cost (x : Tuple μ m) := ∑ j, (box μ).posn (x j)

def Pinned (r : Request F) (x : Tuple μ m) :=
  (box μ).Pin (snap r.s) x

def Tail (x : Tuple μ m) := ∀ j, x j ∈ (source μ).supp

theorem stamp_ok (x : Tuple μ m) (i) : Allowed p i (stamp p x i) := by
  rw [stamp,prod_apply]
  exact .prod (fun _ _ => col_allowed ..)

theorem pinned_cost {x : Tuple μ m} (hx : Pinned r x) :
    cost x = approx r.s := by
  rw [approx,← hx,map_sum]; rfl

theorem cost_append (x : Tuple μ m) (y : Tuple μ n) :
    cost (Fin.append x y) = cost x + cost y := by
  simp [cost,Fin.sum_univ_add]

theorem stamp_append (x : Tuple μ m) (y : Tuple μ n) :
    stamp p (Fin.append x y) = stamp p x * stamp p y := by
  simp [stamp,Fin.prod_univ_add]

theorem D_append (r : Request F) (x : Tuple μ m) (y : Tuple μ n) :
    D p r (Fin.append x y) = D p r x * stamp p y := by
  rw [D,D,stamp_append,mul_assoc]

def readings (r : Request F) (x : Tuple μ m) :=
  (cost x, fun i => scaled (D p r x i) (X^m))

theorem law_stamp (he : (source μ).map (col p) = Law.pi μ) (n : ℕ) :
    ((source μ).iid n).map (stamp p) = blocks μ n := by
  have swap : ((Law.pi μ).iid n).map (fun x i j => x j i) =
      Law.pi (fun i => (μ i).iid n) :=
    Law.pi_swap _
  rw [← he,Law.iid_map] at swap
  unfold blocks block
  rw [← Law.pi_map, ← swap,Law.map_map,Law.map_map]
  exact Law.map_congr fun _ _ => funext fun _ => by rw [stamp,prod_apply]

open Classical in
def weight (h : ℕ) (c : Row → 𝓞 F) (y : Tuple μ n) : ℝ :=
  scaleCount (h+n) ^ dim F * if total c (stamp p y) = 0 then 1 else 0

theorem sym (h : ℕ) (c : Row → 𝓞 F) :
    MarginalClose.Sym (n:=n) (weight (μ:=μ) p h c) := by
  intro e y
  have : stamp p (y ∘ e) = stamp p y := Equiv.prod_comp e (fun i => col p (y i))
  rw [weight,weight,this]

theorem wt_append (h : ℕ) (c : Row → 𝓞 F) (z : Tuple μ d) (y : Tuple μ n) :
    weight p h c (Fin.append z y) = weight p (h+d) (c * stamp p z) y := by
  have e : total c (stamp p (Fin.append z y)) =
      total (c * stamp p z) (stamp p y) := by
    simp [total,stamp_append,mul_assoc]
  rw [weight,weight,e,add_assoc]

theorem wt_avg (he : (source μ).map (col p) = Law.pi μ)
    (h : ℕ) (c : Row → 𝓞 F) :
    ((source μ).iid n).avg (weight p h c) = count h n μ c := by
  rw [count,← law_stamp p he,Law.prob_map,Law.prob,← Law.avg_const_mul]
  rfl

def Samples (l : Labels F) (r : Request F) (R m n d : ℕ) (ε : ℝ)
    (U : Set (Position F × (Row → Arch F))) :=
  l.box.Covers R m n d ε {x | l.Meets r.c x U}

theorem criterion {ε R U}
    (hR : Small (snap r.s) R) (he : (source μ).map (col p) = Law.pi μ)
    (hc : ∀ x : Tuple μ m, Pinned r x →
      0 < count m (d+n) μ (D p r x) ∧
      (∀ y : Tuple μ (d+n), Tail y → readings p r (Fin.append x y) ∈ U) ∧
      ∀ x' : Tuple μ m, Pinned r x' → ∀ z : Tuple μ d, Tail z →
        |count (m+d) n μ (D p r x * stamp p z) -
          count (m+d) n μ (D p r x' * stamp p z)| ≤
            ε/2 * count m (d+n) μ (D p r x)) :
    Samples (labels p μ) r R m (d+n) d ε U := by
  refine (box μ).covers_of_tilt (source μ) _ hR
    (fun x => weight p m (D p r x)) ?_ (fun _ => sym _ _ _) ?_ ?_ ?_
  · intro x y
    rw [weight]
    exact mul_nonneg (pow_nonneg (scaleCount_pos _).le _) (by split <;> simp)
  · intro x hx
    rw [wt_avg p he]
    exact (hc _ hx).1
  · intro x hx x' hx' z hz
    simp only [wt_append,wt_avg p he]
    exact (hc _ hx).2.2 _ hx' _ hz
  · intro x hx y hy hw
    refine ⟨?_,(hc _ hx).2.1 _ hy⟩
    change ∑ i, D p r (Fin.append x y) i = 0
    rw [D_append]
    change total (D p r x) (stamp p y) = 0
    by_contra h
    exact hw (by rw [weight,ite_eq_right h,mul_zero])

end

/-! ## Estimates for pinning -/

variable {x : [Step] → Tuple μ m} {y : [Step] → Tuple μ n}

section
include hs

theorem tail_cost (hy : Ev (Tail y)) : ToLimit (cost y) 0 := by
  simpa only [sum_const_zero,cost] using tendsto_finsetSum univ
    (fun i _ => src_pos hs (a:=y i) (hy.mono fun _ hi => hi _))

theorem tail_near (hy : Ev (Tail y)) (i : Row) : Near (stamp p y i) (X^n) := by
  simpa [stamp] using Near.prod (t:=univ) (fun j _ =>
    src_near hs (a:=y j) (hy.mono fun _ hi => hi _) i)

theorem factors (x : [Step] → Tuple μ m) : ToLimit (∏ j, factor (x j)) 1 := by
  simpa using tendsto_finsetProd univ (fun j _ => factor_center hs (x j))

theorem stamp_close (hx : Ev (Pinned r x)) (i : Row) :
    Close base δ (scaled (stamp p x i) (X^m))
      (shape r.s i * ∏ j, factor (x j)) := by
  have h := Close.prod (t:=univ) (fun j _ => col_close hs (x j) i)
    (fun j _ => (col_close hs (x j) i).bound smallδ.price (ideal_bound hs _ _))
    (fun j _ => ideal_bound hs (x j) i) (always δ_pos.ne')
  simp only [← scaled_prod,prod_const,card_univ,Fintype.card_fin,ideal] at h
  simp only [stamp,prod_apply]
  refine (h.congr_right ?_).trans ((approx_shape (.const ‖r.s‖) i).mul_by
    (.norm_of_tendsto (factors hs x)))
  filter_upwards [hx] with _ hx
  rw [← pinned_cost hx,cost,shape_sum,prod_apply,prod_mul_distrib]

theorem D_close (hx : Ev (Pinned r x)) (i : Row) :
    Close base δ (scaled (D p r x i) (X^m)) (aim r.c r.s i * ∏ j, factor (x j)) := by
  simpa only [← scaled_mul,one_mul,aim,mul_assoc,← scaled_one,D,Pi.mul_apply] using
    (stamp_close hs hx i).by_mul (Price.const ‖scaled (r.c i) 1‖)

theorem target (hx : Ev (Pinned r x)) :
    Target p m r.c (D p r x) (aim r.c r.s) 0 := by
  have hc (i : Row) : ToLimit (scaled (D p r x i) (X^m)) (aim r.c r.s i) :=
    ((D_close hs hx i).relax smallδ.price).limit (by
      simpa using tendsto_const_nhds (x:=aim r.c r.s i) |>.mul (factors hs x))
  refine ⟨⟨r.admissible,fun i => ⟨_,always ⟨stamp_ok p x i,rfl⟩⟩,
    fun i => ⟨_,aim_ne r.admissible.ne _ i,hc i⟩⟩, hc, ?_⟩
  have h := (Close.sum (t:=univ) (fun i _ => D_close hs hx i) (always δ_pos.ne')).saving
  simp only [← sum_mul,r.balanced,zero_mul,sub_zero] at h
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (saving_one_iff.mp ?_)
  simp only [imbalance,norm_smul,norm_inv,Real.norm_eq_abs]
  price [h,δ_specs]

theorem read_limit (hx : Ev (Pinned r x)) (hy : Ev (Tail y)) :
    ToLimit (readings p r (Fin.append x y)) r.point := by
  simp only [readings,cost_append,D_append,Pi.mul_apply,pow_add,scaled_mul]
  have h := (approx_limit (tendsto_const_nhds (x:=r.s))).congr'
    (hx.mono fun _ hi => (pinned_cost hi).symm)
  refine Tendsto.prodMk_nhds ?_ (tendsto_pi_nhds.mpr (fun i => ?_))
  · simpa using h.add (tail_cost hs hy)
  · simpa using ((target hs hx).coeff i).mul (tail_near hs hy i).limit

end

omit [IsTotallyComplex F] in
theorem all_tuple {q : [Step] → Tuple μ m → Prop}
    (h : ∀ x : [Step] → Tuple μ m, Ev (q x)) : Ev (∀ x, q x) := by
  classical
  let x : [Step] → Tuple μ m :=
    if h : ∃ x, ¬q x then h.choose else fun _ => (box μ).p0
  filter_upwards [h x] with i hi
  by_contra! hh
  simp only [x,dite_eq_left hh,hh.choose_spec] at hi

theorem samples {ε : ℝ} {R : ℕ} {U}
    (h : Ready p μ m (d+n)) (h' : Ready p μ (m+d) n)
    (hε : 0 < ε) (hr : ‖r.s‖ < R) (hU : U ∈ 𝓝 r.point) :
    Ev (Samples (labels p μ) r R m (d+n) d ε U) := by
  have hs := h.toSampler
  refine ((approx_small tendsto_const_nhds hr).and (source_specs hs)).mp
    (Eventually.mono ?_ fun _ hc hh => criterion p hh.1 hh.2.1 hc)
  refine all_tuple fun x => ev_imp.mpr fun hx => ?_
  have ht := target hs hx
  obtain ⟨a,ha,hc⟩ := ht.positive h
  refine (hc.eventually (lt_mem_nhds ha)).and (ev_and.mpr ⟨?_,?_⟩)
  · exact all_tuple fun _ => ev_imp.mpr (fun hy => read_limit hs hx hy hU)
  · refine all_tuple fun x' => ev_imp.mpr fun hx' => all_tuple fun z => ev_imp.mpr fun hz => ?_
    exact ((ht.extra (target hs hx') h' (fun i => always (stamp_ok p z i))
      (tail_near hs hz)).abs.eventually_lt (hc.const_mul (ε/2))
        (by rw [abs_zero]; positivity)).mono fun _ hi => hi.le

end Labeling

open Labeling in
theorem Sampling.assemblyStep : Sampling := by
  intro F _ _ _ ι _ r
  obtain ⟨R,hR⟩ : ∃ R : ℕ, ∀ i, ‖(r i).s‖ < R :=
    Eventually.exists (eventually_all.mpr (fun _ =>
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)))
  refine ⟨R,fun d m => ?_⟩
  let n := max (tagExp F m * 2) (tagExp F (m+d) * 2) + 1
  obtain ⟨p,μ,hs⟩ := generate_ready (F:=F) {(m,d+n),(m+d,n)}
  have h := hs m (d+n) (by simp) (by unfold Long; omega)
  have h' := hs (m+d) n (by simp) (by unfold Long; omega)
  refine ⟨d+n,fun ε hε U hU => ?_⟩
  have he : Ev (∀ i, Samples (labels p μ) (r i) R m (d+n) d ε (U i)) :=
    ev_forall_static.mpr fun i => samples h h' hε (hR i) (hU i)
  obtain ⟨_,hh⟩ := he.exists
  exact ⟨_,hh⟩


end OAI.NumberTheory.Transcendence.MixedTate.Interpolation
