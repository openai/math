module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Ideal
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Family.Tile

/-!
# The cost simplex; ordinary limits on it
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]

structure Simplex (F : Family D) (I : Type) where
  z : Vec I
  T : ℝ
  pos : 0 < T

namespace Simplex

variable {F : Family D} (S : Simplex F I)

/-- Ambient box widths. -/
def w : Vec I :=
  ⟨fun i => 2*S.T / S.z i, fun i => div_pos (by linarith [S.pos]) (S.z.pos i)⟩

omit [Fintype I] in
@[simp] theorem cap (i : I) : S.z i * S.w i = 2*S.T :=
  mul_div_cancel₀ _ (S.z.pos i).ne'

abbrev box := F.box S.w

def total (t : ℝ) : S.box.L := (F.cost S.w S.z).cut t

abbrev space := S.total S.T

theorem mono : Monotone S.total := (F.cost S.w S.z).mono

variable (I) in
def margin : ℝ := 1/(2*Fintype.card I+1)

variable (I) in
theorem margin_pos : 0 < margin I := by unfold margin; positivity

theorem reserve : margin I ^ Fintype.card I ≤ F.share S.w S.space := by
  let u (i : I) := margin I * S.w i
  have p (i) : 0 ≤ u i := (mul_pos (margin_pos I) (S.w.pos i)).le
  have e : S.z.linear u ≤ S.T := by
    unfold Vec.linear
    simp only [u, mul_left_comm (S.z.val _) (margin I), S.cap,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
    unfold margin
    field_simp
    linarith [S.pos]
  let C := Icc (-u) 0
  have lo : C ⊆ Icc (-S.w.val) 0 := Icc_subset_Icc_left
    (neg_le_neg (show u ≤ S.w.val from fun i =>
      mul_le_of_le_one_left (S.w.pos i).le
        (by unfold margin; rw [div_le_one (by positivity)]; linarith)))
  have h : C ⊆ S.z.sub S.T := fun x hx =>
    ((neg_le_neg e).trans_eq (by simp [Vec.linear] :
      -S.z.linear u = S.z.linear (-u))).trans (S.z.mono hx.1)
  apply (le_div_iff₀ (F.field S.w).pos).mpr
  rw [F.vol_eq,space,total,F.cut,S.box.cube.rk_cut (S.z.upper _)]
  refine (le_of_eq ?_).trans (measureReal_mono h)
  rw [S.box.cube_law,measureReal_restrict_apply measurableSet_Icc,
    inter_eq_left.mpr lo, Measure.real, Real.volume_Icc_pi, ENNReal.toReal_prod]
  simp only [Pi.zero_apply,Pi.neg_apply,sub_neg_eq_add,zero_add,ENNReal.toReal_ofReal (p _)]
  simp [u, Finset.prod_mul_distrib]

theorem space_pos : 0 < rk S.space := by
  have h := (pow_pos (margin_pos I) _).trans_le S.reserve
  simpa using (lt_div_iff₀ (F.field S.w).pos).mp h

abbrev G : Ground where
  L := Ideal S.space
  positive := by rw [rk_ideal]; exact S.space_pos

theorem vol_eq : S.G.vol = rk S.space := rk_ideal ⊤

def cube : Grid (I → ℝ) S.G.L :=
  Ideal.grid S.box.cube (S.z.upper S.T)

theorem ae_mem : ∀ᵐ x ∂S.cube.law, x ∈ Icc (-S.w.val) 0 :=
  ae_restrict_of_ae S.box.ae_mem

def cost (r : Vec I) : Flag S.G where
  score := S.cube.score r.linear r.meas r.mono
  bounded := by
    refine ⟨-r.linear S.w.val, 0, ?_⟩
    apply ((S.cube.realizes_score _ _ _).inRange_iff _ _).mpr
    exact S.ae_mem.mono fun _ hx => r.range hx

theorem cut (r : Vec I) (t) :
    (S.cost r).cut t = chop _ ((F.cost S.w r).cut t) := rfl

theorem realizes (r : Vec I) : S.cube.Realizes (S.cost r).score r.linear :=
  S.cube.realizes_score r.linear r.meas r.mono

def test (p : Label D I) : RMap S.G.L := Ideal.cut _ (S.box.test p)

theorem commute (p q) : Commute (S.test p) (S.test q) :=
  (S.box.commute p q).map _

abbrev act (p : Label D I) := S.G.clip (S.test p)

theorem legal (r t) : Legal ((S.cost r).cut t) S.test :=
  (F.legal S.w _).ideal _

variable (r : Vec I) (l : List (Label D I)) (c : ℝ)

def pay := (l.map S.act).prod.pay (S.cost r) c

theorem charge :
    F.charge S.w r l c S.space ⊥ =
      S.pay r l c * F.share S.w S.space := by
  have e : (l.map S.act).prod =
      S.G.clip (Ideal.cut _ (S.box.tests l)) := by
    induction l with
    | nil => simp
    | cons p l ih => rw [List.map_cons,List.prod_cons,ih,Box.tests_cons,map_mul,
        Ground.clip_mul]; rfl
  rw [Family.share,← mul_div_assoc,← S.vol_eq,pay,e,Ground.pay_mul,Family.charge]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  simp only [Family.rate,sup_bot_eq,gap_ideal,Ideal.img_val]
  exact (gap_inf_right ((RMap.img_le ..).trans inf_le_right) _).symm

variable (F) in
def grow (z : Vec I) (n : ℕ) : Simplex F I := ⟨z,n+1,by positivity⟩

theorem tendsto (z : Vec I) :
    Tendsto (fun n => (grow F z n).pay r l c) atTop (𝓝 (F.quote r l c)) := by
  have wide : Tendsto (fun n => (grow F z n).w) atTop atTop := by
    apply Vec.wide
    intro i
    exact ((tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num : (0:ℝ) < 2)).atTop_div_const (z.pos i)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have m := pow_pos (margin_pos I) (Fintype.card I)
  filter_upwards [wide.eventually (F.deficit_uniform r l c z _ (half_pos (mul_pos hε m)))]
    with n hn
  let S := grow F z n
  have p := m.trans_le S.reserve
  have h := ((F.deficit_abs r l c S.w S.space).trans (hn S.T)).trans_lt
    ((half_lt_self (mul_pos hε m)).trans_le (mul_le_mul_of_nonneg_left S.reserve hε.le))
  rw [S.charge,← sub_mul,abs_mul,abs_of_pos p] at h
  rw [dist_comm,Real.dist_eq]
  exact (mul_lt_mul_iff_left₀ p).mp h

end Simplex
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
