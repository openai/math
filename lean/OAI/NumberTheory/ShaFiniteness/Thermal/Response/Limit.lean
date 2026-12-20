module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Response.Raw

/-!
## Tangent responses

Normalized by probe scale c (actual fresh increment t*c). A response
is not assumed linear. Key properties are order in increments, scalar
translation, exact response on probe gates, and submodularity of mixed
charges.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal.Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ) (l : Option ι) {c : ℝ} {T T' : F L}

lemma lim_scale (c : ℝ) : Tendsto (fun b => b.t*c) r.u (𝓝 0) := by simpa using r.lim.mul_const c

/-- Before imposing finite charge. -/
def response (c : ℝ) (T : F L) (x : Bin D → L) :=
  limUnder r.u (fun b => b.reply n l (b.t*c) T (x b))

lemma lim_anchor (hc : 0 < c) (z) {x} (hx : ∀ b, x b ∈ b.I) :
    Tendsto (fun b => b.reply n l (b.t*c) (anchor z) (x b)) r.u (𝓝 (z * r.weight l x)) :=
  ((pulse_limit (α p l) (r.lim_scale c) tendsto_const_nhds).mul (r.lim_weight l hx)).congr
    fun b => (b.reply_anchor n l (mul_pos b.pos hc) ..).symm

lemma lim_response (hc : 0 < c) (ht : Capped T) {x} (hx : ∀ b, x b ∈ b.I) :
    Tendsto (fun b => b.reply n l (b.t*c) T (x b)) r.u (𝓝 (r.response n l c T x)) := by
  obtain ⟨a,d,ha,hd⟩ := (show Capped T from ht)
  exact tendsto_nhds_limUnder (converges_between
    (r.lim_anchor n l hc a hx) (r.lim_anchor n l hc d hx) fun b =>
      ⟨b.reply_mono n l (mul_pos b.pos hc) (capped_anchor _) ht ha (hx b),
       b.reply_mono n l (mul_pos b.pos hc) ht (capped_anchor _) hd (hx b)⟩)

lemma lim_shift (hc : 0 < c) (ht : Capped T) {z : Bin D → ℝ} {v}
    (hz : Tendsto z r.u (𝓝 v)) {x} (hx : ∀ b, x b ∈ b.I) :
    Tendsto (fun b => b.reply n l (b.t*c) (shift T (z b)) (x b)) r.u
      (𝓝 (r.response n l c T x + v * r.weight l x)) := by
  have h := (((r.lim_scale c).mul hz).const_mul (α p l)).rexp.mul
    (r.lim_response n l hc ht hx)
  rw [zero_mul, mul_zero, exp_zero, one_mul] at h
  exact (h.add ((pulse_limit (α p l) (r.lim_scale _) hz).mul (r.lim_weight l hx))).congr
    fun b => (b.reply_shift n l (mul_pos b.pos hc) ht _ _).symm

/-- Response on the tangent lattice. -/
def resp (c : ℝ) (T : F L) (x : r.Tan) := r.response n l c T x.val

lemma lim_resp (hc : 0 < c) (ht : Capped T) (x : r.Tan) :
    Tendsto (fun b => b.reply n l (b.t*c) T (x.val b)) r.u (𝓝 (r.resp n l c T x)) :=
  r.lim_response n l hc ht x.mem

@[simp] lemma resp_bot (c T) : r.resp n l c T ⊥ = 0 := by
  unfold resp response
  exact (tendsto_const_nhds.congr fun b => (b.reply_left n l _ _).symm).limUnder_eq

@[simp] lemma resp_zero (c x) : r.resp n l c 0 x = 0 := by
  unfold resp response
  exact (tendsto_const_nhds.congr fun b => (b.reply_zero n l _ _).symm).limUnder_eq

lemma resp_anchor (hc : 0 < c) (z x) : r.resp n l c (anchor z) x = z * r.ν l x :=
  (r.lim_anchor n l hc z x.mem).limUnder_eq

lemma resp_shift (hc : 0 < c) (ht : Capped T) (z x) :
    r.resp n l c (shift T z) x = r.resp n l c T x + z * r.ν l x :=
  (r.lim_shift n l hc ht tendsto_const_nhds x.mem).limUnder_eq

lemma resp_mono (hc : 0 < c) (ht : Capped T) (ht' : Capped T') (h : T ≤ T') (I : Seg r.Tan) :
    I.d (r.resp n l c T) ≤ I.d (r.resp n l c T') :=
  le_of_tendsto_of_tendsto'
    ((r.lim_resp n l hc ht _).sub (r.lim_resp n l hc ht _))
    ((r.lim_resp n l hc ht' _).sub (r.lim_resp n l hc ht' _))
    fun b => b.d_reply_mono n l (mul_pos b.pos hc) ht ht' h (r.raw I b)

lemma resp_dil (hc : 0 < c) {a : ℝ} (ha : 0 < a) (ht : Capped T) (x) :
    r.resp n l c (dil a T) x = a * r.resp n l (a*c) T x := by
  refine ultr_eq (r.lim_resp n l hc (ht.dil _) x)
    ((r.lim_resp n l (mul_pos ha hc) ht x).const_mul _) fun b => ?_
  rw [b.reply_dil n l (mul_pos b.pos hc) ha, mul_assoc, mul_comm c a]

lemma resp_gate (hc : 0 < c) (ht : Capped T) (s : Lives D.base T) {U} (hu : U ∈ D.base)
    {f g} (rf : D.Reads l T f) (rg : D.Reads l (indic U) g) :
    r.resp n l c T (r.gate n U) = r.ν l ⊤ * D.law l (fun x => g x * f x) := by
  refine ultr_eq (r.lim_resp n l hc ht _) ((r.lim_ν l ⊤).mul
    ((D.law l).limit (u := r.u) (a := fun x => g x * f x)
      (f := fun b x => g x * pulse (α p l) (b.t*c) (f x))
      (fun x => (pulse_limit (v := f x) (α p l) (r.lim_scale c)
        tendsto_const_nhds).const_mul (g x))))
    fun b => ?_
  rw [r.val_gate n hu]
  exact b.reply_gate n l (mul_pos b.pos hc) ht s hu rf rg

lemma shock_sub (hc : 0 < c) {R : F L} {X : ι → F L} (hr : Capped R)
    (hx : ∀ i, Capped (X i)) :
    Submod (fun x => r.h x / c - θ p * r.resp n none c R x -
      ρ p * (𝔼 i, r.resp n (some i) c (X i) x)) := by
  have h (x) : Tendsto (fun b => b.shock n c R X (x.val b)) r.u
      (𝓝 (r.h x / c - θ p * r.resp n none c R x -
        ρ p * (𝔼 i, r.resp n (some i) c (X i) x))) := by
    simp_rw [Bin.shock_eq _ n hc]
    exact (((r.lim_h x).div_const _).sub ((r.lim_resp n _ hc hr x).const_mul _)).sub
      ((tendsto_avg (fun i => r.lim_resp n _ hc (hx i) x)).const_mul _)
  intro x y
  exact le_of_tendsto_of_tendsto' ((h _).add (h _)) ((h _).add (h _))
    fun b => b.shock_sub n hc R X (x.val b) (y.val b)

/-- Reading the leg's own probe. -/
def P (c : ℝ) := r.resp n l c (D.probe l)

@[simp] lemma P_bot (c) : r.P n l c ⊥ = 0 := r.resp_bot ..

lemma P_gate (hc : 0 < c) {U} (hu : U ∈ D.base) {g} (rg : D.Reads l (indic U) g) :
    r.P n l c (r.gate n U) = r.ν l ⊤ * D.law l (fun x => g x * D.X x) :=
  r.resp_gate n l hc (D.probe_cap l) (D.probe_lives l) hu (D.reads_X l) rg

lemma P_top (hc : 0 < c) : r.P n l c ⊤ = 0 := by
  simpa [D.X_mean] using r.P_gate n l hc D.base.top_mem (D.reads_top l)

/-- One endpoint in isolation. -/
lemma one_sub [Nonempty ι] (i : ι) :
    Submod (fun x => (N ι / ρ p) * r.h x - r.P n (some i) 1 x) := by
  classical
  let X j := if j = i then D.probe (some i) else 0
  have hx (j) : Capped (X j) := by
    unfold X
    split
    · exact D.probe_cap _
    · exact capped_zero
  have e (x) : N ι * (𝔼 j, r.resp n (some j) 1 (X j) x) = r.P n (some i) 1 x := by
    rw [N_mul_avg, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [X, P]
    · intro j _ h
      simp [X, h]
  intro x y
  have h := r.shock_sub n one_pos capped_zero hx x y
  simp only [div_one, resp_zero, mul_zero, sub_zero] at h
  simp only [← e]
  have t := ρ_pos p
  have := N_pos ι
  field_simp
  linear_combination h

lemma P_inc (hc : 0 < c) (I : Seg r.Tan) :
    |I.d (r.P n l c)| ≤ M p * I.d (r.ν l) := by
  have e (z) : I.d (r.resp n l c (anchor z)) = z * I.d (r.ν l) := by
    simp [Seg.d, r.resp_anchor n l hc, mul_sub]
  rw [abs_le, ← neg_mul, ← e, ← e]
  have m := D.probe_bound l
  exact ⟨r.resp_mono n l hc (capped_anchor _) m.capped m.1 I,
    r.resp_mono n l hc m.capped (capped_anchor _) m.2 I⟩

lemma P_lip (hc : 0 < c) (x y) :
    |r.P n l c x - r.P n l c y| ≤ M p * (r.ν l).d1 x y := by
  rw [Val.d1_eq, Val.gap_eq, Val.gap_eq, inf_comm y, mul_add]
  refine (abs_sub_le _ (r.P n l c (x ⊓ y)) _).trans ?_
  rw [abs_sub_comm _ (r.P n l c y)]
  exact add_le_add (r.P_inc n l hc (Seg.mk inf_le_left)) (r.P_inc n l hc (Seg.mk inf_le_right))

lemma P_bound (hc : 0 < c) (x) : |r.P n l c x| ≤ M p * r.ν l x := by
  simpa [Seg.d] using r.P_inc n l hc (Seg.mk (show ⊥ ≤ x from bot_le))

end OAI.NumberTheory.ShaFiniteness.Thermal.Frame
