module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Glow
public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Template.Sector
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Gauges

/-!
# Sector propagation along a chain

A path may be exact, e.g. `Template.chain` over a finite ring,
or through guards. We track one scalar error from the start and
one from the drive.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open MT Chain Template Analysis.Langlands.Square Filter

variable {B : Bank} [Meter B] {M : Model B}

section interpolate
variable {s t r : Cut} {A D H : ℝ} {R S T : Type}

/-- A reading on a type may be adapted to any lower tap there. -/
lemma Warm.adapt {x : Ω → R} (hx : Warm M A x) (ht : M.TypeOn s x)
    (hs : MeasurableSet s) {p : Profile} (hp : IsTap p)
    (he : ∀ a ∈ s, p a ≤ A) : M.Tap p x := by
  obtain ⟨C,hC⟩ := hp.bound
  have hg := reg_patch hs.compl (max 0 C)
  apply (hx.sup (ht _ (le_max_left 0 C)) (reg_const _) hg).mono
    ((reg_const _).sup hg) hp.reg
  filter_upwards [ae_arc] with a ha
  by_cases has : a ∈ s
  · exact le_sup_of_le_left (he a has)
  · apply le_sup_of_le_right
    rw [patch,Set.indicator_of_mem (show a ∈ sᶜ from has)]
    exact le_max_of_le_right (le_trans (le_abs_self _) (hC _ ha))

private lemma extreme {i} (hs : Sector i s) (d : ℝ) :
    ∃ a ∈ s, ∀ x ∈ s, d * x.2 ≤ d * a.2 :=
  hs.isCompact.exists_isMaxOn hs.nonempty (continuous_const.mul continuous_snd).continuousOn

lemma Warm.interpolate [AddCommGroup T] {i} (hs : Sector i s) (ht : Sector i t)
    (hr : MeasurableSet r)
    (sep : ∀ a ∈ s, ∀ b ∈ t, b.2 < a.2)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (share : ∀ a ∈ s, ∀ b ∈ t, ∀ c ∈ r, ∀ u v : ℝ,
      u + v = 1 → u * a.2 + v * b.2 = c.2 → H ≤ u * A + v * D)
    {x : Ω → R} {y : Ω → S}
    (hx : Warm M A x) (hy : Warm M D y)
    (tx : M.TypeOn s x) (ty : M.TypeOn t y) (g : R → S → T) :
    Flame M r H (fun z => g (x z) (y z)) := by
  obtain ⟨a,ha,ha'⟩ := extreme hs (A-D)
  obtain ⟨b,hb,hb'⟩ := extreme ht (A-D)
  have hp := sub_pos.mpr (sep _ ha _ hb)
  let d := (A-D)/(a.2-b.2)
  let p : Profile := fun c => max 0 (d * c.2 + (D - d * b.2))
  have tap : IsTap p := (IsTap.const 0).sup (IsTap.aff (fun _ => d) (fun _ => _))
  have xs c (hc : c ∈ s) : p c ≤ A := by
    apply max_le hA
    dsimp only [d]
    field_simp
    linarith only [ha' c hc]
  have yt c (hc : c ∈ t) : p c ≤ D := by
    apply max_le hD
    dsimp only [d]
    field_simp
    linarith only [hb' c hc]
  have he := (hx.adapt tx hs.meas tap xs).pair (hy.adapt ty ht.meas tap yt) tap
  apply Flame.of_patch _ hr hH
  apply (he.map (Function.uncurry g)).mono tap.reg (reg_patch hr _)
  apply Eventually.of_forall; intro c
  rw [patch]; by_cases hc : c ∈ r
  · rw [Set.indicator_of_mem hc]
    apply le_max_of_le_right
    let u := (c.2-b.2)/(a.2-b.2)
    refine (share _ ha _ hb _ hc u (1-u) (by ring) ?_).trans_eq ?_
    · dsimp [u]; field_simp; ring
    · dsimp [d,u]; ring
  rw [Set.indicator_of_notMem hc]
  exact le_max_left ..

end interpolate

variable {X : ℝ} {t : Template X} {m j : ℕ}
variable {R S : Type} [CommRing R] [CommRing S]

/-- A chain through a fixed guard strength. -/
structure Path (M : Model B) (t : Template X) (m : ℕ) (G : ℝ)
    (b : Ω → R) (x : ℕ → Ω → R) : Prop where
  drive : M.TypeOn t.drive b
  strip {j : ℕ} (hj : j ≤ m) : M.TypeOn (t.strip m j) (x j)
  err {j : ℕ} (hj : j < m) :
    Flame M (t.strip m (j+1)) G (x j * b - x (j+1))

variable {G E : ℝ} {b : Ω → R} {x : ℕ → Ω → R}

lemma Path.weaken (h : Path M t m G b x) (he : E ≤ G) :
    Path M t m E b x :=
  ⟨h.drive, fun hj => h.strip hj, fun hj => (h.err hj).weaken (t.measurable_strip ..) he⟩

/-- Drifted strength at step `j`. -/
def trail (X E : ℝ) (j : ℕ) :=
  E / weight X j * Real.exp (-(j:ℝ)*drift X)

namespace trail

lemma zero (X E) : trail X E 0 = E / ratio X := by
  simp [trail,weight_zero]

variable (hX : Large X)
include hX

lemma nonneg (hE : 0 ≤ E) (j) : 0 ≤ trail X E j :=
  mul_nonneg (div_nonneg hE (hX.weight_pos _).le) (Real.exp_pos _).le

lemma le (hE : 0 ≤ E) (hj : 1 ≤ j) : trail X E j ≤ E := by
  unfold trail
  rw [div_mul_eq_mul_div]
  apply div_le_self (by positivity) (hX.weight_lower hj) |>.trans

  apply mul_le_of_le_one_right hE
  rw [Real.exp_le_one_iff,neg_mul,neg_nonpos]
  exact mul_nonneg (Nat.cast_nonneg _) hX.drift_pos.le

omit hX in
lemma step (ht : t.Good) (hm : (m : ℝ) ≤ X) (hE : 0 ≤ E) (hj : j < m)
    {a b c} (ha : a ∈ t.strip m j) (hb : b ∈ t.drive) (hc : c ∈ t.strip m (j+1))
    {u v : ℝ} (hs : u + v = 1) (he : u * a.2 + v * b.2 = c.2) :
    trail X E (j+1) ≤ u * trail X E j ∧ trail X E (j+1) ≤ v * E := by
  obtain ⟨e,f,he',hf',rfl,rfl⟩ := ht.shares hm hj ha hb hc hs (by rwa [one_mul])
  have hw := ht.big.weight_pos j
  have hw' := ht.big.weight_pos (j+1)
  have hd := ht.big.drift_pos
  unfold trail
  simp only [one_mul,Nat.cast_add,Nat.cast_one]
  constructor
  · field_simp
    have h : Real.exp ((-(j+1:ℝ))*drift X) ≤ Real.exp e * Real.exp (-(j:ℝ)*drift X) := by
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith only [(abs_le.mp he').1]
    rw [mul_assoc]; simpa only [neg_mul] using mul_le_mul_of_nonneg_left h hE
  · field_simp
    have h : Real.exp ((-(j+1:ℝ))*drift X) ≤ Real.exp f := by
      rw [Real.exp_le_exp]
      linarith only [(abs_le.mp hf').1,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hd.le]
    simpa only [neg_mul] using mul_le_mul_of_nonneg_left h hE

end trail

omit [Meter B] in
lemma typed_zero {s} {U : Type} {x : Ω → U} (hx : M.TypeOn s x) :
    Warm M 0 x := by
  have h := hx 0 le_rfl
  simpa [patch] using h

namespace Path

lemma compare [Reflect R] (ht : t.Good) (hm : (m : ℝ) ≤ X) (hE : 0 ≤ E)
    {c : Ω → R} {y : ℕ → Ω → R}
    (hx : Path M t m E b x) (hy : Path M t m E c y)
    (ha : Warm M (E / ratio X) (x 0 - y 0)) (hb : Warm M E (b-c))
    (hj : j ≤ m) :
    Warm M (trail X E j) (x j - y j) := by
  induction j with
  | zero => rw [trail.zero]; exact ha
  | succ j ih =>
    have hl : j < m := hj
    have hs := ht.sector_strip hm hl.le
    have hd := ht.sector_drive
    have hr := ht.sector_strip hm hj
    have sep a (ha : a ∈ t.strip m j) b (hb : b ∈ t.drive) :=
      ht.lt_drive hm hl.le hb ha
    have ts k (hk : k ≤ m) : M.TypeOn (t.strip m k) (x k - y k) :=
      ((hx.strip hk).pair (hy.strip hk) (ht.sector_strip hm hk).region).map (fun a => a.1 - a.2)
    have td : M.TypeOn t.drive (b-c) :=
      (hx.drive.pair hy.drive hd.region).map (fun a => a.1 - a.2)
    have hp := trail.nonneg ht.big hE (j+1)
    have hu := trail.le ht.big hE (Nat.succ_pos j)
    have g : Flame M _ _ ((x j - y j)*b) :=
      Warm.interpolate hs hd hr.meas sep (trail.nonneg ht.big hE _) le_rfl hp
        (fun _ h _ k _ l _ _ p q => by
          rw [mul_zero,add_zero]; exact (trail.step ht hm hE hl h k l p q).1)
        (ih hl.le) (typed_zero hx.drive) (ts _ hl.le) hx.drive (· * ·)
    have f : Flame M _ _ (y j*(b-c)) :=
      Warm.interpolate hs hd hr.meas sep le_rfl hE hp
        (fun _ h _ k _ l _ _ p q => by
          rw [mul_zero,zero_add]; exact (trail.step ht hm hE hl h k l p q).2)
        (typed_zero (hy.strip hl.le)) hb (hy.strip hl.le) td (· * ·)
    apply Flame.warm
    apply Flame.fill _ hr.meas hp (ts _ hj)
    convert (g.add f).sub (((hx.err hl).sub (hy.err hl)).weaken hr.meas hu) using 1
    ring

lemma rise [Reflect R] (ht : t.Good) (hm : (m : ℝ) ≤ X) (hE : 0 ≤ E)
    (hx : Path M t m E b x) (ha : Warm M (E / ratio X) (x 0)) (hj : j ≤ m) :
    Warm M (trail X E j) (x j) := by
  have hy : Path M t m E b (fun _ => 0) := by
    refine ⟨hx.drive,fun _ _ _ => M.tap_const _ _, ?_⟩
    intro j hj
    rw [zero_mul,sub_zero]
    exact Flame.zero
  have h := compare ht hm hE hx hy (by rwa [sub_zero]) (by rw [sub_self]; exact Warm.zero) hj
  rwa [sub_zero] at h

omit [Meter B] in
lemma map (hx : Path M t m E b x) (e : R →+* S) :
    Path M t m E (e ∘ b) (fun j => e ∘ x j) := by
  refine ⟨hx.drive.map e,fun hj => (hx.strip hj).map e, ?_⟩
  intro j hj
  convert (hx.err hj).map e.toAddMonoidHom using 1
  ext; simp

omit [Meter B] in
lemma scale (hx : Path M t m E b x) (u v : R) :
    Path M t m E (fun z => v * b z) (fun j z => u*v^j*x j z) := by
  refine ⟨hx.drive.map (v * ·), fun hj => (hx.strip hj).map (_ * ·), ?_⟩
  intro j hj
  convert (hx.err hj).map (AddMonoidHom.mulLeft (u * v^(j+1))) using 1
  ext; simp [pow_succ]; ring

end Path

lemma boost_nonneg (hX : Large X) {H : ℝ} (hH : 0 ≤ H) (m) :
    0 ≤ boost X m H :=
  mul_nonneg (mul_nonneg hH (hX.weight_pos _).le) (Real.exp_pos _).le

lemma trail_boost (hX : Large X) (m) (H) :
    trail X (boost X m H) m = H := by
  have h := hX.weight_pos m
  rw [trail,boost,neg_mul,Real.exp_neg]
  field_simp

/-- Exact sector path from fragments. -/
lemma chain_path [Finite R] (ht : t.Good) (hm : (m : ℝ) ≤ X) (hE : 0 ≤ E)
    {s : Set ℕ} {a : Ω → R} (ua : Uses s a) (ub : Uses s b)
    (ta : M.TypeOn (t.anchor m) a) (tb : M.TypeOn t.drive b) :
    Path M t m E b (t.chain m a b) := by
  have he j := M.clear_frag ((t.uses_chain m ua ub j).map₂ ub (· * ·)) (t.measurable_strip m (j+1))
  refine ⟨tb,?_,?_⟩
  · rintro (_|j) hj
    · rw [chain]; exact ta
    rw [chain]; exact (he j).1.typeOn (ht.sector_strip hm hj).region
  · intro j hj; rw [chain]
    exact Flame.of_clear (he j).2 (t.measurable_strip ..) hE

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
