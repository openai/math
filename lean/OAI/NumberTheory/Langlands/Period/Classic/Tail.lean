module
public import OAI.NumberTheory.Langlands.Period.Classic.Completion
public import OAI.ArithmeticGeometry.Langlands.FF.B.Galois
public import OAI.ArithmeticGeometry.Langlands.FF.B.Topology
public import OAI.ArithmeticGeometry.Langlands.FF.Scalar

/-!
# Frobenius on the tail lands in the classical plus ring
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Period.Classic

open _root_.OAI.NumberTheory.Langlands.Witt ArithmeticGeometry.Langlands.FF Filter Topology

variable {p : ℕ} [Fact p.Prime]
variable [Theory] [WittData]

omit [Theory] [WittData] in
lemma tailFits (p : ℕ) [Fact p.Prime] :
    Region.Fits ((p:ℝ)^(1:ℤ)) tail tail := by
  rw [zpow_one]
  exact ⟨fun _ h => one_le_mul_of_one_le_of_one_le h (gtOne p).le,id⟩

def phi (p : ℕ) [Fact p.Prime] : W p →ₐ[ℚ_[p]] W p :=
  B.phi p _ 1 (tailFits p)

lemma phi_incl (x : Q p) : phi p (incl p x) = incl p (Laurent.frob x) := by
  rw [phi,incl,B.phi_ofLaurent,zpow_one]

lemma frob_small {x : Q p} (h : ‖incl p x‖ ≤ 1) :
    Bound (Laurent.frob x) := by
  intro i
  rcases le_total 0 i with hi|hi
  · exact Good.one.mono hi ((Laurent.frob x).digit i).property
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, i = -m := ⟨(-i).toNat, by omega⟩
  rw [Laurent.digit_frob,norm_pow]
  apply (Good.negNat m).mono le_rfl
  rw [pow_right_comm]
  apply pow_le_pow_left₀ (norm_nonneg _) _ _
  have r := (norm_incl_le ..).mp h (-m)
  rw [neg_neg,zpow_natCast] at r
  rw [inv_pow]
  exact (le_inv_mul_iff₀ (pow_pos (pos p) m)).mpr r |>.trans (by simp)

lemma shift (x y : Q p) (c : ℚ_[p]) :
    c • (Laurent.frob x - Laurent.frob y) = Laurent.frob (c • (x-y)) := by
  apply incl_injective
  simp only [map_smul,map_sub,← phi_incl]

lemma phi_small {x : W p} (h : ‖x‖ ≤ 1) :
    phi p x ∈ Acris p := by
  have d : DenseRange (incl p) := B.denseRange_ofLaurent trivial
  have q := inv_pos.mpr (pos p)
  have r := (inv_lt_one_of_one_lt₀ (gtOne p)).le
  choose y close using fun n : ℕ => d.exists_dist_lt x (pow_pos q n)
  refine ⟨fun n => Laurent.frob (y n),⟨fun n => frob_small ?_, fun n m le => ?_⟩,?_⟩
  · rw [← sub_add_cancel (incl p (y n)) x]
    apply (IsUltrametricDist.norm_add_le_max ..).trans
    rw [← dist_eq_norm,dist_comm]
    exact max_le ((close n).le.trans (pow_le_one₀ q.le r)) h
  · rw [shift]
    apply frob_small
    rw [map_smul,norm_smul,scale,norm_inv,norm_pow,Padic.norm_p,map_sub,
      inv_mul_le_one₀ (pow_pos q n), ← dist_eq_norm]
    apply (IsUltrametricDist.dist_triangle_max _ x _).trans
    rw [dist_comm _ x]
    exact max_le ((close m).le.trans (pow_le_pow_of_le_one q.le r le)) (close n).le
  · have t : Tendsto (fun n => incl p (y n)) atTop (𝓝 x) :=
      tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ => dist_nonneg)
          (fun n => by rw [dist_comm]; exact (close n).le) (decay p))
    simp only [← phi_incl]
    exact (B.continuous_phi.tendsto x).comp t

theorem phi_mem (x : W p) : phi p x ∈ plus p := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖x‖ (gtOne p)
  have h : ‖(p:ℚ_[p])^n • x‖ ≤ 1 := by
    rw [norm_smul,norm_pow,Padic.norm_p,inv_pow]
    exact (inv_mul_le_one₀ (pow_pos (pos p) n)).mpr hn.le
  have r := plus_of_mem (phi_small h)
  rw [map_smul] at r
  rw [← inv_smul_smul₀ (pow_ne_zero n (ne p)) (phi p x)]
  exact (plus p).smul_mem r _

def broad (p : ℕ) [Fact p.Prime] : Bt p (Cp p) .allPlus →ₐ[ℚ_[p]] W p :=
  B.res p _ (Region.le_allPlus tail)

omit [WittData] in
theorem phi_broad (x) : phi p (broad p x) = broad p (B.frob p _ x) := by
  rw [broad,phi,B.frob_apply,B.res_phi,B.phi_res]

theorem broad_mem (x) : broad p x ∈ plus p := by
  obtain ⟨y,rfl⟩ := (B.frob p _).surjective x
  rw [← phi_broad]
  exact phi_mem _

lemma Acris_map_ring (f : Q p →+* Q p) (hf : ∀ x, Bound x → Bound (f x))
    (g : W p →ₐ[ℚ_[p]] W p) (hg : Continuous g)
    (e : ∀ x, g (incl p x) = incl p (f x))
    {z : W p} (hz : z ∈ Acris p) :
    g z ∈ Acris p := by
  let f' : Q p →ₐ[ℚ_[p]] Q p :=
    { f with
      commutes' := fun c => incl_injective p
        (show incl p (f _) = _ by rw [← e,AlgHom.commutes, AlgHom.commutes]) }
  exact Acris_map f' hf g hg (fun x => (e x).symm) hz

lemma acris_galois (g : Gp p) {z : W p} (hz : z ∈ Acris p) :
    g • z ∈ Acris p := by
  let f := unitBall.map (Tilt.galois g) (fun x => (Tilt.norm_smul_galois g x).le)
  apply Acris_map_ring (Laurent.map f) ?_ (B.galois tail g) (continuous_const_smul g)
    (fun x => B.map_ofLaurent x) hz
  intro x hx i
  rw [Laurent.digit_map]
  exact (hx i).mono le_rfl (Tilt.norm_smul_galois g _).le

lemma plus_galois (g : Gp p) {z : W p} (hz : z ∈ plus p) :
    g • z ∈ plus p :=
  plus_map (B.galois tail g) (fun _ => acris_galois g) hz

/-! ## Gluing backward orbits -/

abbrev OpenPlus (p : ℕ) [Fact p.Prime] := Bt p (Cp p) .allPlus

def inset (p : ℕ) [Fact p.Prime] (n : ℕ) : OpenPlus p →ₐ[ℚ_[p]] W p :=
  (broad p).comp ((B.frob p _ ^ (-(n : ℤ))).toAlgHom)

omit [WittData]

lemma inset_zero (x : OpenPlus p) : inset p 0 x = broad p x := by
  simp [inset]

lemma inset_next (x : OpenPlus p) (n : ℕ) :
    phi p (inset p (n+1) x) = inset p n x := by
  let f : OpenPlus p ≃ₐ[ℚ_[p]] OpenPlus p := B.frob p _
  rw [inset,AlgHom.comp_apply,phi_broad]
  change broad p ((f * f ^ (-((n+1:ℕ):ℤ))) x) = _
  have : f * f ^ (-((n+1:ℕ):ℤ)) = f ^ (-(n:ℤ)) := by
    nth_rw 1 [← zpow_one f]; rw [← zpow_add,show (1:ℤ) + _ = -(n:ℤ) by omega]
  rw [this]
  rfl

lemma inset_dense (p : ℕ) [Fact p.Prime] (n : ℕ) : DenseRange (inset p n) := by
  have b : DenseRange (broad p) := B.denseRange_res _ (fun _ => trivial)
  exact b.comp (B.frob p _ ^ (-(n:ℤ))).surjective.denseRange B.continuous_res

lemma inset_norm (x : OpenPlus p) (n : ℕ) :
    ‖inset p n x‖ = B.gauss ((p : ℝ)⁻¹^n) x := by
  rw [inset,AlgHom.comp_apply,broad,B.norm_plusTail,
    B.gauss_res (show (1:ℝ) ∈ tail from le_refl (1:ℝ))]
  change B.gauss 1 ((B.frob p _ ^ (-(n:ℤ))) x) = _
  rw [B.gauss_frob_zpow one_pos, one_mul,zpow_neg,zpow_natCast,inv_pow]

lemma inset_gauss {s : ℝ} (hs : s ∈ Region.allPlus) :
    ∃ n : ℕ, ∀ x : OpenPlus p, B.gauss s x ≤ ‖inset p n x‖ := by
  obtain ⟨n,hn⟩ := ((decay p).eventually (gt_mem_nhds (show 0 < s from hs))).exists
  exact ⟨n,fun x => by
    rw [inset_norm]
    exact B.gauss_antitone x trivial (pow_pos (inv_pos.mpr (pos p)) n) hs hn.le⟩

lemma inset_complete (x : ℕ → OpenPlus p)
    (conv : ∀ n, ∃ y, Tendsto (fun k => inset p n (x k)) atTop (𝓝 y)) :
    ∃ z, Tendsto x atTop (𝓝 z) := by
  let f k := x (k+1) - x k
  have h : Summable f := by
    apply B.summable_iff.mpr
    intro s hs
    rw [Nat.cofinite_eq_atTop]
    obtain ⟨n,l⟩ := inset_gauss (p:=p) hs
    apply squeeze_zero (fun _ => B.gauss_nonneg ..) (fun _ => l _)
    obtain ⟨z,h⟩ := conv n
    simpa only [f,map_sub,Function.comp_def,sub_self,norm_zero] using
      ((h.comp (tendsto_add_atTop_nat 1)).sub h).norm
  refine ⟨(∑' k, f k) + x 0, ?_⟩
  simpa only [f,Finset.sum_range_sub,sub_add_cancel] using
    (h.hasSum.tendsto_sum_nat.add_const (x 0))

/-- Extendability up the Frobenius tower implies actual extension. -/
theorem extend (y : ℕ → W p) (back : ∀ n, phi p (y (n+1)) = y n) :
    ∃ x, broad p x = y 0 := by
  choose x h using fun k => (inset_dense p k).exists_dist_lt (y k)
    (pow_pos (inv_pos.mpr (pos p)) k)
  have t n : Tendsto (fun k => inset p n (x k)) atTop (𝓝 (y n)) := by
    have cmp k j : dist (y j) (inset p j (x k)) ≤
        dist (y (j+1)) (inset p (j+1) (x k)) := by
      rw [← back j,← inset_next,dist_eq_norm,← map_sub]
      rw [dist_eq_norm]
      exact B.norm_phi_le ..
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ (decay p)
    filter_upwards [eventually_ge_atTop n] with k hk
    rw [dist_comm]
    exact (monotone_nat_of_le_succ (cmp k) hk).trans (h k).le
  obtain ⟨z,hz⟩ := inset_complete x (fun n => ⟨_,t n⟩)
  have w := t 0
  simp only [inset_zero] at w
  have b : Continuous (broad p) := B.continuous_res
  exact ⟨z,tendsto_nhds_unique ((b.tendsto _).comp hz) w⟩
