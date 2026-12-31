module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Rendering

/-!
# Triangle for score measures
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type}
variable {L : Type} [Lattice L] [Ranked L] [Window L] {o : L}
  {A : Label D I → Clip L} {z : Vec I} {E : Edges D I}

section

variable {X : Type} [TopologicalSpace X] {m : Mean X} {C : Chart o m}
  {p q r : Label D I} {f g h : X → ℝ}

theorem Reads.pow {F : Clip L} (s : Reads C F f) (n : ℕ) :
    Reads C (F^n) (n • f) := by
  induction n with
  | zero => rw [pow_zero,zero_smul]; exact one
  | succ n ih => rw [pow_succ,add_smul,one_smul]; exact ih.mul s

theorem Valid.min_le (v : Valid o A)
    (P : Reads C (A p) f) (Q : Reads C (A q) g) (R : Reads C (A r) h)
    (i : p.i = r.i) (j : p.j = q.i) (k : q.j = r.j)
    (s : ∀ a ∈ tsupport p.f, ∀ b ∈ tsupport q.f,
      p.f a < r.f (a*b) ∧ q.f b < scale a * r.f (a*b))
    (x) :
    min (f x) (g x) ≤ h x := by
  by_contra! gt
  obtain ⟨n,hn⟩ := exists_nat_gt (h x / (min (f x) (g x) - h x))
  rw [div_lt_iff₀ (sub_pos.mpr gt)] at hn
  obtain ⟨y,hy⟩ : ∃ y, C.reads y ((n • f) ⊓ (n • g)) :=
    ⟨_, C.inf (P.pow n).plus (Q.pow n).plus⟩
  have e : y ≤ (A r ^ (n+1)).pre o y := by
    apply v.triangle _ _ _ i j k s
    intro l
    rw [C.le_iff hy (((P.pow _).mul (Q.pow _)).pre C.base hy),zero_add]
    refine le_inf (fun z => ?_) le_rfl
    simp only [Pi.inf_apply,Pi.add_apply,Pi.smul_apply,@nsmul_eq_mul ℝ,
      ← mul_min_of_nonneg _ _ (Nat.cast_nonneg n)]
    calc
      _ = l.val * min (f z) (g z) + (↑(n-l.val) : ℝ) * min (f z) (g z) := by
        rw [Nat.cast_sub (by omega : l.val ≤ n)]; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left ..) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (min_le_right ..) (Nat.cast_nonneg _))
  rw [C.le_iff hy ((R.pow _).pre C.base hy),zero_add] at e
  have d := (le_inf_iff.mp e).1 x
  simp only [Pi.inf_apply,Pi.smul_apply,@nsmul_eq_mul ℝ,Nat.cast_add,Nat.cast_one,
    ← mul_min_of_nonneg _ _ (Nat.cast_nonneg n)] at d
  linarith

end

open scoped Pointwise ENNReal

private theorem mass_triangle {U V W : Set D}
    (u : IsOpen U) (v : IsOpen V) (w : IsOpen W) {μ ν ρ : Measure D}
    (a : LocFin U μ) (b : LocFin V ν) (d : LocFin W ρ)
    (law : ∀ f g h, NTest U f → NTest V g → NTest W h →
      (∀ x ∈ tsupport f, ∀ y ∈ tsupport g,
        f x < h (x*y) ∧ g y < scale x * h (x*y)) →
      min (∫ x, f x ∂μ) (∫ x, g x ∂ν) ≤ ∫ x, h x ∂ρ) :
    MassTriangle U V W μ ν ρ := by
  intro K L k ku l lv s c r
  by_cases hc : c ≤ 0
  · simp [ENNReal.ofReal_of_nonpos hc]
  have cp : 0 < c := lt_of_not_ge hc
  by_contra! lt
  obtain ⟨O,onK,o,ow,le⟩ := d.open_approx w (k.mul l) s lt
  obtain ⟨h,H,hb,one⟩ := NTest.cutoff o (k.mul l) onK
  apply le.not_ge
  suffices min (μ K) (ENNReal.ofReal c * ν L) ≤ ENNReal.ofReal (∫ u, h u ∂ρ) from
    this.trans (H.integral_upper o.measurableSet hb _)
  have ten : Tendsto (fun t => ENNReal.ofReal (t * ∫ u, h u ∂ρ)) (𝓝[>] 1)
      (𝓝 (ENNReal.ofReal (∫ u, h u ∂ρ))) := by
    apply ENNReal.tendsto_ofReal
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id : Tendsto (fun t : ℝ => t)
      (𝓝[>] 1) (𝓝 1)).mul_const (∫ u, h u ∂ρ)
  apply ge_of_tendsto ten
  filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
  let h' := fun x => t * h x
  have H' : NTest W h' := (H.mono ow).mul_left continuous_const
    (fun _ => zero_le_one.trans ht.le)
  have ch := H'.continuous.comp (continuous_mul : Continuous (fun p : D × D => p.1*p.2))
  have op : IsOpen {p : D × D | 1 < h' (p.1*p.2) ∧ c < scale p.1 * h' (p.1*p.2)} :=
    (isOpen_lt continuous_const ch).inter
      (isOpen_lt continuous_const ((continuous_scale.comp continuous_fst).mul ch))
  obtain ⟨s₁,s₂,o₁,o₂,k₁,k₂,m⟩ := generalized_tube_lemma k l op (by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    simp only [mem_ofPred_eq,h',one _ (mul_mem_mul hx hy), mul_one]
    exact ⟨ht,(r x hx).trans_lt (lt_mul_of_one_lt_right (scale_pos _) ht)⟩)
  obtain ⟨f,F,fb,fo⟩ := NTest.cutoff (u.inter o₁) k (subset_inter ku k₁)
  obtain ⟨g,G,gb,go⟩ := NTest.cutoff (v.inter o₂) l (subset_inter lv k₂)
  have G' := G.mul_left continuous_const (fun _ => cp.le)
  have i := law _ _ _ (F.mono inter_subset_left) (G'.mono inter_subset_left) H' (by
    intro x hx y hy
    obtain ⟨f₁,f₂⟩ := @m (x,y) ⟨(F.support hx).2,(G'.support hy).2⟩
    exact ⟨(fb _).trans_lt f₁,(mul_le_of_le_one_right cp.le (gb _)).trans_lt f₂⟩)
  dsimp only [h'] at i
  rw [integral_const_mul,integral_const_mul] at i
  apply le_trans _ (ENNReal.ofReal_le_ofReal i)
  rw [ENNReal.ofReal_min,ENNReal.ofReal_mul cp.le]
  exact min_le_min
    (a.integral_lower (F.mono inter_subset_left) k.measurableSet (fun x hx => (fo x hx).ge))
    (mul_le_mul_right (b.integral_lower (G.mono inter_subset_left) l.measurableSet
      (fun x hx => (go x hx).ge)) _)

/-- Label of an address-test. -/
def rawLabel {i j : I} {f : D → ℝ} (h : NTest (addresses z i j) f) : Label D I :=
  ⟨i,j,f,h.mono inter_subset_right⟩

/-- The label at a probe. -/
def tag (p : Probe D z) : Label D I := (onEdge p.distinct p.test).val

theorem fit_tag (p : Probe D z) : Fits z (tag p) :=
  (onEdge p.distinct p.test).property

theorem read_tag (p : Probe D z) : value z E (tag p) = E.read p :=
  value_edge z E p.distinct

theorem Displays.good (t : Displays o A z E) (v : Valid o A) (g : Credible z E) :
    E.Good z where
  localOn := g.localOn
  self := g.self
  continuous p := by rw [← read_tag]; exact t.continuous _ (fit_tag p)
  check p x := by
    obtain ⟨C,r⟩ := t
    have j := r _ (fit_tag p)
    have k := r _ (fit_tag ⟨p.j,p.i,_,p.distinct.symm,p.test.checkTest⟩)
    rw [read_tag] at j k
    exact congrFun (k.eq j (v.rev (tag p))) _
  triangle i j k x := by
    obtain ⟨C,r⟩ := t
    have a {i j : I} {f : D → ℝ} (h : NTest (addresses z i j) f) :
        Reads C (A (rawLabel h)) (E.score i j f) := by
      rw [← show _ = E.score i j f from g.value_eq (p := rawLabel h) h.support]
      apply r
      refine h.support.trans ?_
      change addresses z i j ⊆ zone z i j
      unfold zone
      split
      · exact fun _ hx => hx.2 ‹_›
      exact inter_subset_left
    exact mass_triangle (isOpen_addresses ..) (isOpen_addresses ..) (isOpen_addresses ..)
      (g.localOn ..).loc (g.localOn ..).loc (g.localOn ..).loc
      (fun _ _ _ f g h e => v.min_le (a f) (a g) (a h) rfl rfl rfl e x)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
