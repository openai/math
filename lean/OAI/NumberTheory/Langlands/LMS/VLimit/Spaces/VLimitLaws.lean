module

public import OAI.NumberTheory.Langlands.LMS.VLimit.Spaces.VLimitOps

/-!
# Constructing varying-row limits: verifying laws
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS.VLimit.Spaces
open Filter Topology

universe v
variable {ι : Type v} {u : Ultrafilter ι}
  {C : ι → Ac.{v}} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
  {D : Ac.{v}} [Tensor D] [Rows D]
  {t : Bool} {R : Row.Limit u C D} {S : ∀ i, LMS (C i) t}
  {a b c : ∀ i, Row (C i)} {A B G E : Row D}

variable (K : Spaces R S)

private theorem some_rep (x : K.space A) :
    ∃ a, ∃ ha : R.Rep a A, ∃ p, (K.row ha).Rep p x :=
  let ⟨a, ha⟩ := R.surj A
  ⟨a, ha, (K.row ha).surj x⟩

private theorem same_rep (ha : R.Rep a A) (h : A.Same B) (y : K.space B) :
    ∃ b, ∃ hb : R.Rep b B, (∀ i, (a i).Same (b i)) ∧ ∃ p, (K.row hb).Rep p y :=
  let ⟨b, hb, g⟩ := R.exists_same ha h
  ⟨b, hb, g, (K.row hb).surj y⟩

private theorem via {ha : R.Rep a A} {hb : R.Rep b B} {p q x y}
    (hx : (K.row ha).Rep p x) (hy : (K.row hb).Rep q y) (e : A.Iso B)
    (f : ∀ i, (a i).Iso (b i)) (he : ∀ᶠ i in u, R.Mark e i (f i))
    (h : ∀ i, (S i).act (f i) (p i) = q i) : K.act e x = y :=
  ((K.rep_act hb hx e f he).congr (.of_forall h)).unique hy

private theorem via_id {ha : R.Rep a A} {p q x y}
    (hx : (K.row ha).Rep p x) (hy : (K.row ha).Rep q y)
    (h : ∀ i, p i = q i) : x = y :=
  (hx.congr (.of_forall h)).unique hy

theorem act_refl (x : K.space A) : K.act (.refl A) x = x := by
  obtain ⟨a, ha, p, hx⟩ := K.some_rep x
  exact K.via hx hx _ (fun _ => .refl _) (R.mark_refl ha) (fun i => (S i).act_refl ..)

theorem act_trans (e : Row.Iso A B) (f : B.Iso G) (x : K.space A) :
    K.act (e.trans f) x = K.act f (K.act e x) := by
  obtain ⟨a, ha, p, hx⟩ := K.some_rep x
  obtain ⟨b, hb, e', he⟩ := R.exists_iso ha e
  obtain ⟨c, hc, f', hf⟩ := R.exists_iso hb f
  refine K.via hx (K.rep_act hc (K.rep_act hb hx e e' he) f f' hf) _
    (fun i => (e' i).trans (f' i)) ?_ (fun i => (S i).act_trans ..)
  filter_upwards [R.mark_trans ha hb hc e f, he, hf] with i h he hf using h _ he _ hf

theorem act_zero (e : Row.Iso A B) : K.act e 0 = 0 := by
  obtain ⟨a, ha⟩ := R.surj A
  obtain ⟨b, hb, f, hf⟩ := R.exists_iso ha e
  exact K.via (K.row ha).rep_zero (K.row hb).rep_zero e f hf (fun i => (S i).act_zero ..)

theorem act_sum (e : Row.Iso A G) (f : Row.Iso B E) (h : A.Same B)
    (x : K.space A) (y : K.space B) :
    K.act (e.sum f h) (K.sum h x y) = K.sum (h.via e f) (K.act e x) (K.act f y) := by
  obtain ⟨a, ha, p, hx⟩ := K.some_rep x
  obtain ⟨b, hb, g, q, hy⟩ := K.same_rep ha h y
  obtain ⟨c, hc, e', he⟩ := R.exists_iso ha e
  obtain ⟨d, hd, f', hf⟩ := R.exists_iso hb f
  refine K.via (K.rep_sum hx hy h g)
    (K.rep_sum (K.rep_act hc hx e e' he) (K.rep_act hd hy f f' hf)
      (h.via e f) fun i => (g i).via (e' i) (f' i))
    _ (fun i => (e' i).sum (f' i) (g i)) ?_ (fun i => (S i).act_sum ..)
  filter_upwards [R.mark_sum ha hb hc hd e f h g, he, hf] with i h he hf using h _ he _ hf

theorem act_mul (e : Row.Iso A G) (f : Row.Iso B E)
    (x : K.space A) (y : K.space B) :
    K.act (e.mul f) (K.mul x y) = K.mul (K.act e x) (K.act f y) := by
  obtain ⟨a, ha, p, hx⟩ := K.some_rep x
  obtain ⟨b, hb, q, hy⟩ := K.some_rep y
  obtain ⟨c, hc, e', he⟩ := R.exists_iso ha e
  obtain ⟨d, hd, f', hf⟩ := R.exists_iso hb f
  refine K.via (K.rep_mul hx hy)
    (K.rep_mul (K.rep_act hc hx e e' he) (K.rep_act hd hy f f' hf))
    _ (fun i => (e' i).mul (f' i)) ?_ (fun i => (S i).act_mul ..)
  filter_upwards [R.mark_mul ha hb hc hd e f, he, hf] with i h he hf using h _ he _ hf

theorem act_sumComm (h : Row.Same A B) (x : K.space A) (y : K.space B) :
    K.act (.sumComm h) (K.sum h x y) = K.sum h.symm y x := by
  obtain ⟨a, ha, p, hx⟩ := K.some_rep x
  obtain ⟨b, hb, g, q, hy⟩ := K.same_rep ha h y
  exact K.via (K.rep_sum hx hy h g) (K.rep_sum hy hx h.symm fun i => (g i).symm) _
    (fun i => .sumComm (g i)) (R.mark_sumComm ha hb h g) (fun i => (S i).act_sumComm ..)

theorem act_sumAssoc (h : Row.Same A B) (k : B.Same G)
    (x : K.space A) (y : K.space B) (z : K.space G) :
    K.act (.sumAssoc h k) (K.sum (h.sumLeft k) (K.sum h x y) z) =
      K.sum (h.sumRight k) x (K.sum k y z) := by
  obtain ⟨a, ha, p, hx⟩ := K.some_rep x
  obtain ⟨b, hb, g, q, hy⟩ := K.same_rep ha h y
  obtain ⟨c, hc, l, r, hz⟩ := K.same_rep hb k z
  exact K.via
    (K.rep_sum (K.rep_sum hx hy h g) hz (h.sumLeft k) fun i => (g i).sumLeft (l i))
    (K.rep_sum hx (K.rep_sum hy hz k l) (h.sumRight k) fun i => (g i).sumRight (l i))
    _ (fun i => .sumAssoc (g i) (l i)) (R.mark_sumAssoc ha hb hc h k g l)
    (fun i => (S i).act_sumAssoc ..)

theorem act_mulAssoc (x : K.space A) (y : K.space B) (z : K.space G) :
    K.act (.mulAssoc ..) (K.mul (K.mul x y) z) = K.mul x (K.mul y z) := by
  obtain ⟨a, ha, p, hx⟩ := K.some_rep x
  obtain ⟨b, hb, q, hy⟩ := K.some_rep y
  obtain ⟨c, hc, r, hz⟩ := K.some_rep z
  exact K.via (K.rep_mul (K.rep_mul hx hy) hz) (K.rep_mul hx (K.rep_mul hy hz)) _
    (fun _ => .mulAssoc ..) (R.mark_mulAssoc ha hb hc) (fun i => (S i).act_mulAssoc ..)

theorem act_mulComm (x : K.space A) (y : K.space B) :
    K.act (.mulComm ..) (K.mul x y) = K.mul y x := by
  obtain ⟨a, ha, p, hx⟩ := K.some_rep x
  obtain ⟨b, hb, q, hy⟩ := K.some_rep y
  exact K.via (K.rep_mul hx hy) (K.rep_mul hy hx) _
    (fun _ => .mulComm ..) (R.mark_mulComm ha hb) (fun i => (S i).act_mulComm ..)

theorem act_oneMul (x : K.space A) : K.act (.oneMul A) (K.mul 0 x) = x := by
  obtain ⟨a, ha, p, hx⟩ := K.some_rep x
  exact K.via (K.rep_mul (K.row R.rep_one).rep_zero hx) hx _
    (fun _ => .oneMul _) (R.mark_oneMul ha) (fun i => (S i).act_oneMul ..)

theorem act_mulOne (x : K.space A) : K.act (.mulOne A) (K.mul x 0) = x := by
  obtain ⟨a, ha, p, hx⟩ := K.some_rep x
  exact K.via (K.rep_mul hx (K.row R.rep_one).rep_zero) hx _
    (fun _ => .mulOne _) (R.mark_mulOne ha) (fun i => (S i).act_mulOne ..)

theorem act_sumMul (h : Row.Same A B) (x : K.space A) (y : K.space B) (z : K.space G) :
    K.act (.sumMul h G) (K.mul (K.sum h x y) z) = K.sum (h.mul .rfl) (K.mul x z) (K.mul y z) := by
  obtain ⟨a, ha, p, hx⟩ := K.some_rep x
  obtain ⟨b, hb, g, q, hy⟩ := K.same_rep ha h y
  obtain ⟨c, hc, r, hz⟩ := K.some_rep z
  exact K.via (K.rep_mul (K.rep_sum hx hy h g) hz)
    (K.rep_sum (K.rep_mul hx hz) (K.rep_mul hy hz) (h.mul .rfl) fun i => (g i).mul .rfl) _
    (fun i => .sumMul (g i) _) (R.mark_sumMul ha hb hc h g) (fun i => (S i).act_sumMul ..)

theorem act_mulSum (h : Row.Same B G) (x : K.space A) (y : K.space B) (z : K.space G) :
    K.act (.mulSum A h) (K.mul x (K.sum h y z)) =
      K.sum ((Row.Same.refl A).mul h) (K.mul x y) (K.mul x z) := by
  obtain ⟨a, ha, p, hx⟩ := K.some_rep x
  obtain ⟨b, hb, q, hy⟩ := K.some_rep y
  obtain ⟨c, hc, g, r, hz⟩ := K.same_rep hb h z
  exact K.via (K.rep_mul hx (K.rep_sum hy hz h g))
    (K.rep_sum (K.rep_mul hx hy) (K.rep_mul hx hz) ((Row.Same.refl A).mul h)
      fun i => (Row.Same.refl _).mul (g i)) _
    (fun i => .mulSum _ (g i)) (R.mark_mulSum ha hb hc h g) (fun i => (S i).act_mulSum ..)

theorem sum_zero_zero (h : Row.Same A B) : K.sum h 0 0 = 0 := by
  obtain ⟨a, ha⟩ := R.surj A
  obtain ⟨b, hb, g⟩ := R.exists_same ha h
  exact K.via_id (K.rep_sum (K.row ha).rep_zero (K.row hb).rep_zero h g) (K.row _).rep_zero
    (fun i => (S i).sum_zero_zero ..)

theorem mul_zero_zero (A B : Row D) : K.mul (0 : K.space A) (0 : K.space B) = 0 := by
  obtain ⟨a, ha⟩ := R.surj A
  obtain ⟨b, hb⟩ := R.surj B
  exact K.via_id (K.rep_mul (K.row ha).rep_zero (K.row hb).rep_zero) (K.row _).rep_zero
    (fun i => (S i).mul_zero_zero ..)

theorem rk_act (e : Row.Iso A B) (x : K.space A) : rk (K.act e x) = rk x := by
  obtain ⟨a, ha, p, hx⟩ := K.some_rep x
  obtain ⟨b, hb, f, hf⟩ := R.exists_iso ha e
  exact tendsto_nhds_unique ((K.row hb).tendsto_rk (K.rep_act hb hx e f hf))
    (by simpa using (K.row ha).tendsto_rk hx)

theorem act_shift (e : Row.Iso A B) (x : K.space A) (t : ℝ) :
    K.act e (shift x t) = shift (K.act e x) t := by
  obtain ⟨a, ha, p, hx⟩ := K.some_rep x
  obtain ⟨b, hb, f, hf⟩ := R.exists_iso ha e
  exact K.via ((K.row ha).rep_shift hx t)
    ((K.row hb).rep_shift (K.rep_act hb hx e f hf) t) e f hf (fun i => (S i).act_shift ..)

theorem act_mono (e : Row.Iso A B) : Monotone (K.act e) := by
  intro x y hxy
  obtain ⟨a, ha, p, hx⟩ := K.some_rep x
  obtain ⟨b, hb, f, hf⟩ := R.exists_iso ha e
  obtain ⟨q, hy⟩ := (K.row ha).surj y
  have h := K.via ((K.row ha).rep_sup hx hy)
    ((K.row hb).rep_sup (K.rep_act hb hx e f hf) (K.rep_act hb hy e f hf)) e f hf
    (fun i => (S i).act_sup ..)
  rw [sup_eq_right.mpr hxy] at h
  exact sup_eq_right.mp h.symm

theorem sum_shift (h : Row.Same A B) (x : K.space A) (y : K.space B) (t : ℝ) :
    K.sum h (shift x t) (shift y t) = shift (K.sum h x y) t := by
  obtain ⟨a, ha, p, hx⟩ := K.some_rep x
  obtain ⟨b, hb, g, q, hy⟩ := K.same_rep ha h y
  exact K.via_id (K.rep_sum ((K.row ha).rep_shift hx t) ((K.row hb).rep_shift hy t) h g)
    ((K.row _).rep_shift (K.rep_sum hx hy h g) t) (fun i => (S i).sum_shift ..)

theorem sum_sup (h : Row.Same A B) (x x' : K.space A) (y y' : K.space B) :
    K.sum h (x ⊔ x') (y ⊔ y') = K.sum h x y ⊔ K.sum h x' y' := by
  obtain ⟨a, ha, p, hx⟩ := K.some_rep x
  obtain ⟨b, hb, g, q, hy⟩ := K.same_rep ha h y
  obtain ⟨p', hx'⟩ := (K.row ha).surj x'
  obtain ⟨q', hy'⟩ := (K.row hb).surj y'
  exact K.via_id (K.rep_sum ((K.row ha).rep_sup hx hx') ((K.row hb).rep_sup hy hy') h g)
    ((K.row _).rep_sup (K.rep_sum hx hy h g) (K.rep_sum hx' hy' h g))
    (fun i => (S i).sum_sup ..)

theorem rk_mul (x : K.space A) (y : K.space B) :
    rk (K.mul x y) = rk x + rk y := by
  obtain ⟨a, ha, p, hx⟩ := K.some_rep x
  obtain ⟨b, hb, q, hy⟩ := K.some_rep y
  exact tendsto_nhds_unique ((K.row _).tendsto_rk (K.rep_mul hx hy))
    (by simpa [LMS.rk_mul] using ((K.row ha).tendsto_rk hx).add ((K.row hb).tendsto_rk hy))

theorem shift_mul (x : K.space A) (y : K.space B) (t : ℝ) :
    K.mul (shift x t) y = shift (K.mul x y) t := by
  obtain ⟨a, ha, p, hx⟩ := K.some_rep x
  obtain ⟨b, hb, q, hy⟩ := K.some_rep y
  exact K.via_id (K.rep_mul ((K.row ha).rep_shift hx t) hy)
    ((K.row _).rep_shift (K.rep_mul hx hy) t) (fun i => (S i).shift_mul ..)

theorem mul_sup_left (x x' : K.space A) (y : K.space B) :
    K.mul (x ⊔ x') y = K.mul x y ⊔ K.mul x' y := by
  obtain ⟨a, ha, p, hx⟩ := K.some_rep x
  obtain ⟨b, hb, q, hy⟩ := K.some_rep y
  obtain ⟨p', hx'⟩ := (K.row ha).surj x'
  exact K.via_id (K.rep_mul ((K.row ha).rep_sup hx hx') hy)
    ((K.row _).rep_sup (K.rep_mul hx hy) (K.rep_mul hx' hy))
    (fun i => (S i).mul_sup_left ..)

theorem gap_shear (x y : K.space A) :
    2 * gap (K.act (.shear (.refl A) (aid _)) (K.sum .rfl x y)) (K.sum .rfl x y) = gap x y := by
  obtain ⟨a, ha, p, hx⟩ := K.some_rep x
  obtain ⟨q, hy⟩ := (K.row ha).surj y
  let hc := R.rep_sum ha ha .rfl (fun _ => .rfl)
  have hs := K.rep_sum hx hy .rfl (fun _ => .rfl)
  have ht := K.rep_act hc hs (.shear (.refl _) (aid _))
    (fun _ => .shear (.refl _) (aid _)) (R.mark_shear ha)
  apply tendsto_nhds_unique ((ht.tendsto_gap hs).const_mul 2)
  simpa [LMS.gap_shear] using hx.tendsto_gap hy

private theorem weighted {a b c p q r : ℝ} (hc : c ≠ 0) :
    c * r = a * p + b * q ↔ r = a / c * p + b / c * q := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hc, mul_comm c]

theorem rk_sum (h : Row.Same A B) (x : K.space A) (y : K.space B) :
    h.sum.dim * rk (K.sum h x y) = A.dim * rk x + B.dim * rk y := by
  obtain ⟨a, ha, p, hx⟩ := K.some_rep x
  obtain ⟨b, hb, g, q, hy⟩ := K.same_rep ha h y
  have hc := R.rep_sum ha hb h g
  apply (weighted h.sum.dim_ne_zero).mpr
  apply tendsto_nhds_unique ((K.row hc).tendsto_rk (K.rep_sum hx hy h g))
  refine (((R.tendsto_ratio ha hc h.left).mul ((K.row ha).tendsto_rk hx)).add
    ((R.tendsto_ratio hb hc h.right).mul ((K.row hb).tendsto_rk hy))).congr' (.of_forall ?_)
  intro i
  exact ((weighted (g i).sum.dim_ne_zero).mp ((S i).rk_sum ..)).symm

/-! Interval axiom: first clip a representative so it's genuinely between
split bounds; the resulting component is still bounded by the order interval. -/

private theorem clip (S : LMS D t) (h : A.Same B) (x x' : S A) (y : S B) (z : S h.sum) :
    ∃ p, (z ⊔ S.sum h x y) ⊓ S.sum h x' y = S.sum h p y ∧
      dist p 0 ≤ dist x 0 + dist x' 0 + dist x' 0 := by
  have hl : S.sum h (x ⊓ x') y ≤ (z ⊔ S.sum h x y) ⊓ S.sum h x' y :=
    le_inf ((S.sum_mono h inf_le_left le_rfl).trans le_sup_right) (S.sum_mono h inf_le_right le_rfl)
  obtain ⟨p, hp⟩ := S.sum_interval h hl inf_le_right
  refine ⟨p, hp, ?_⟩
  have h₁ := ((S.sum_le_sum h).mp (hl.trans hp.le)).1
  have h₂ := ((S.sum_le_sum h).mp (hp.ge.trans inf_le_right)).1
  have h₃ : dist p x' ≤ dist (x ⊓ x') x' :=
    BTMetric.dist_le_of_mem_Icc ⟨h₁, h₂⟩ ⟨inf_le_right, le_rfl⟩
  have h₄ : dist (x ⊓ x') x' ≤ dist x x' := by simpa using BTMetric.dist_inf_right_le x x' x'
  exact (dist_triangle p x' 0).trans (add_le_add_left
    (h₃.trans (h₄.trans (dist_triangle_right _ _ _))) _)

theorem sum_interval (h : Row.Same A B) {x x' : K.space A} {y : K.space B} {z} :
    K.sum h x y ≤ z → z ≤ K.sum h x' y → ∃ t, z = K.sum h t y := by
  intro hl hu
  obtain ⟨a, ha, p, hx⟩ := K.some_rep x
  obtain ⟨b, hb, g, q, hy⟩ := K.same_rep ha h y
  obtain ⟨p', hx'⟩ := (K.row ha).surj x'
  have hc := R.rep_sum ha hb h g
  obtain ⟨r, hz⟩ := (K.row hc).surj z
  choose s hs hd using fun i => clip (S i) (g i) (p i) (p' i) (q i) (r i)
  obtain ⟨m, hm⟩ := hx.bounded
  obtain ⟨n, hn⟩ := hx'.bounded
  have hbnd : BT.Bounded u s :=
    ⟨m + n + n, (hm.and hn).mono fun i hi =>
      (hd i).trans (add_le_add (add_le_add hi.1 hi.2) hi.2)⟩
  obtain ⟨t, ht⟩ := ((K.row ha).rep_iff s).mpr hbnd
  have eq := K.via_id
    ((K.row hc).rep_inf ((K.row hc).rep_sup hz (K.rep_sum hx hy h g)) (K.rep_sum hx' hy h g))
    (K.rep_sum ht hy h g) hs
  rw [sup_eq_left.mpr hl, inf_eq_left.mpr hu] at eq
  exact ⟨t, eq⟩

end OAI.NumberTheory.Langlands.LMS.VLimit.Spaces
