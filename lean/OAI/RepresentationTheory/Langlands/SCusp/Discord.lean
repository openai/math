module

public import OAI.RepresentationTheory.Langlands.SCusp.Depth
public import OAI.RepresentationTheory.Langlands.SCusp.ResidueMatrix.Adapt

/-!
# Nilpotent songs can't occur at minimum level
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open IsLocalRing

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n : Type} [Fintype n] [DecidableEq n]

open Filter Topology ResidueMatrix

def Occurs (π : SmRep (GP n K)) (p : Pulse (resField K)) (w : n → ℝ)
    (t : ℝ) (Y : M n (resField K)) : Prop :=
  Ready w (-t) Y ∧ ∃ v : π, v ≠ 0 ∧ Ringing p w t Y v

variable {π : SmRep (GP n K)} {p : Pulse (resField K)}
  {w z : n → ℝ} {t : ℝ} {Y : M n (resField K)} {v : π}

lemma Lands.occurs (p : Pulse (resField K)) (ht : 0 < t) (h : Lands π w t) :
    ∃ Y, Occurs π p w t Y := by
  obtain ⟨v,hn,hv⟩ := h
  obtain ⟨Y,hY⟩ := Dapple.extracted ht p hv LinearMap.id hn
  exact ⟨Y.val,Y.property,_,hY,Dapple.beam_eigen ht p hv Y⟩

lemma Ringing.strict (h : Ringing p w t Y v) : StrictFixed w t v :=
  fun _ hg => by rw [h hg,flick_zero,one_smul]

lemma Occurs.lands (h : Occurs π p w t Y) : Lands π w t :=
  let ⟨_,_,hn,hv⟩ := h
  ⟨_,hn,hv.strict⟩

lemma Ringing.frame (h : Ringing p w t Y v) {g : GP n K} {u : GP n (resField K)}
    {s} (hg : Film w z s g.val u.val) : Ringing p z t (inFrame u Y) (π.ρ g⁻¹ v) := by
  intro k a hk
  rw [← π.ρ_mul,show k*g⁻¹ = g⁻¹*(g*k*g⁻¹) by rw [mul_assoc, inv_mul_cancel_left],
    π.ρ_mul, h (hk.conj hg), map_smul, flick, flick]
  rw [← mul_assoc, Matrix.trace_mul_comm, inFrame]
  simp only [mul_assoc]

lemma Occurs.frame (h : Occurs π p w t Y) {u : GP n (resField K)}
    (hu : Graded (slot w) 0 u.val) : Occurs π p w t (inFrame u Y) := by
  have he : Ready w 0 u.val := by rwa [Ready,AddCircle.coe_zero]
  obtain ⟨g,hg⟩ := lift_ready_unit he u.isUnit
  obtain ⟨hy,v,hn,hv⟩ := h
  exact ⟨hy.frame hu,_, carries_ne _ hn,hv.frame hg⟩

/-- If Y strict triangular moving to cheaper d-indices, raising their weights
shrinks available tests on reverse entries and lets us decrease depth a little. -/
lemma Occurs.discord (h : Occurs π p w t Y) (ht : 0 < t)
    (hn : ∃ m : ℕ, Y ^ m = 0) :
    ∃ z r, 0 < r ∧ r < t ∧ Lands π z r := by
  obtain ⟨u,d,hu,hd⟩ := triangular_nil h.1 hn
  obtain ⟨-,v,hv,ring⟩ := h.frame hu
  let z (x : ℝ) := fun i => w i - d i * x
  let f (x : ℝ) := (z x,t - x)
  have hc : Tendsto f (𝓝[>] 0) (𝓝 (w,t)) := by
    have e : f 0 = (w,t) := by simp [f,z]
    rw [← e]
    exact (show Continuous f by unfold f z; fun_prop).continuousAt.continuousWithinAt
  have sm : ∀ᶠ x in 𝓝[>] 0, 0 < x ∧ x < t := Ioo_mem_nhdsGT ht
  obtain ⟨x,hx,x0,xs⟩ := ((hc.eventually (near_eventually K w t)).and sm).exists
  refine ⟨z x,t-x,by linarith,by linarith,v,hv,fun g hg => ?_⟩
  obtain ⟨a,ha⟩ := hx.back hg.film
  have hz (i j) (hij : inFrame u Y i j ≠ 0) : a j i = 0 := by
    apply (ha j i).zero_iff.mpr
    refine (stricter_iff.mp hg j i).trans_le ((radius_anti K).antitone ?_)
    unfold cost z
    have de : (d i : ℝ) + 1 ≤ d j := by exact_mod_cast hd i j hij
    linarith [mul_le_mul_of_nonneg_right de x0.le]
  have th : (inFrame u Y * a).trace = 0 := by
    suffices ∀ i, (inFrame u Y * a) i i = 0 from Finset.sum_eq_zero fun i _ => this i
    intro i
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun j _ => mul_eq_zero.mpr (or_iff_not_imp_left.mpr (hz i j))
  rw [ring ha,flick,th,p.zero,one_smul]

lemma Occurs.not_nil (h : Occurs π p w t Y)
    (ht : 0 < t) (hb : Bottom π t) : ¬ ∃ m : ℕ, Y ^ m = 0 := by
  intro hn
  obtain ⟨z,r,hr,hr',k⟩ := h.discord ht hn
  exact hr'.not_ge (hb.minimal z r hr.le k)

end OAI.RepresentationTheory.Langlands.SCusp
