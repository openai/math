module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.AVType
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.TriSystem
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Polar
import OAI.NumberTheory.Transcendence.Groups.VecDescent
import OAI.NumberTheory.Transcendence.Groups.Hodge.BoundsProj
import OAI.NumberTheory.Transcendence.MixedTate.AV.Standard

/-!
# Semi-abelian tests for a quotient of the negative part

Suppose L has an abelian quotient A with Tate-spanned kernel (all as Hodge systems).
Then any quotient Y of L has the same structure. We find enough maps

  Y → Lie G

for semi-abelian G (toric rank one), respecting the weight and Hodge
conditions of the Jacobian argument and taking rational points into
the rational lattice, to detect any nonzero rational point of Y.
-/

public section
noncomputable section

open Function Matrix AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups ThreeStep

variable {m k l : Type} [DecidableEq m] [Fintype m] [DecidableEq k] [Fintype k]
    [DecidableEq l] [Fintype l]
  {L : HSys m} {A : HSys k} {Y : HSys l}
  {c : Matrix k m ℂ} {q : Matrix l m ℂ}


private lemma hull_hodge :
    lineHull L hTate ≤ L.hodgePiece id (-1,-1) := by
  intro v hv
  refine RSys.mem_hodgePiece.mpr fun t => ?_
  have := joint_on_lineHull (hTate.T_mem_joint L t) hv
  simpa [hodgeChar_apply, mul_comm] using this

private lemma quotient_neg
    (hc : L.IsHom A c) (cs : Surjective c.mulVec) (ab : AVType A)
    (ht : c.mulVecLin.ker ≤ lineHull L hTate)
    (hq : L.IsHom Y q) (qs : Surjective q.mulVec) :
    ∃ (d : FI) (B : HSys d), AVType B ∧ ∃ p, Y.IsHom B p ∧
      c.mulVecLin.ker ≤ (p*q).mulVecLin.ker ∧
      p.mulVecLin.ker ≤ Y.hodgePiece id (-1,-1) := by
  obtain ⟨d,B,p,hp,ps,kp⟩ := (hc.ker.map hq).exists_epi
  have hw : c.mulVecLin.ker ≤ (p*q).mulVecLin.ker := by
    intro v hv
    rw [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec]
    exact kp.ge ⟨v,hv,rfl⟩
  obtain ⟨f,hf,e⟩ := hc.desc cs (hp.comp hq) hw
  have fs := msurj_of_mul (A := f) (B := c) (e.symm ▸ msurj_mul ps qs)
  exact ⟨d,B,ab.subquotient (.of_epi hf fs),p,hp,hw,
    kp.le.trans ((Submodule.map_mono (ht.trans hull_hodge)).trans (hq.map_hodgePiece_le ..))⟩

omit [DecidableEq k] [Fintype k] in
/-- A functional on Y can be corrected by one on the quotient so as to vanish on F⁰. -/
private lemma correct {p : Matrix k l ℂ}
    (kp : p.mulVecLin.ker ≤ Y.hodgePiece id (-1,-1))
    (a : Module.Dual ℂ (l → ℂ)) :
    ∃ b : Module.Dual ℂ (k → ℂ), ∀ v ∈ Y.F id 0, b (p *ᵥ v) + a v = 0 := by
  let s : Set (ℤ × ℤ) := {i | 0 ≤ i.1}
  let P := hodgeProjector Y.T s
  have mem : -(a.comp P.mulVecLin) ∈ p.mulVecLin.dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro v hv
    have e := hodgeProjector_piece (T := Y.T) s (kp hv)
    rw [Set.indicator_of_notMem (by simp [s]), zero_smul] at e
    rw [LinearMap.neg_apply, LinearMap.comp_apply, mulVecLin_apply, e, map_zero, neg_zero]
  obtain ⟨b,hb⟩ := mem
  refine ⟨b, fun v hv => ?_⟩
  change (p.mulVecLin.dualMap b) v + a v = 0
  rw [hb, LinearMap.neg_apply, LinearMap.comp_apply, mulVecLin_apply,
    hodgeProjector_of_mem (T := Y.T) (s := s) hv, neg_add_cancel]


local notation "s" => Sp.pt (RingHom.id ℂ)

omit [DecidableEq k] in
private lemma transport_functional {A : AGp (Sp ℂ)} (μ : A.Mark s k) (b : Module.Dual ℂ (k → ℂ)) :
    ∃ θ : A.Lie s →ₗ[ℝ] ℂ, ∀ v : k → ℂ, IsRationalPoint ℚ v →
      μ.period v ∈ A.latticeQ s ∧ θ (μ.period v) = b v := by
  let inc : (k → ℝ) →ₗ[ℝ] (k → ℂ) :=
    LinearMap.pi fun i => Complex.ofRealCLM.toLinearMap.comp (LinearMap.proj i)
  refine ⟨(b.restrictScalars ℝ).comp (inc.comp μ.real.symm.toLinearMap), fun v hv => ?_⟩
  obtain ⟨w,rfl⟩ := isRationalPoint_vec_iff.mp hv
  change μ.period (fun i => (w i : ℂ)) ∈ _ ∧
    b (inc (μ.real.symm (μ.period fun i => (w i : ℂ)))) = _
  rw [μ.period_rat]
  refine ⟨(μ.rat w).prop, congrArg _ ?_⟩
  rw [μ.rat_apply, LinearEquiv.symm_apply_apply]
  exact funext fun i => Complex.ofReal_ratCast _


theorem semi_detector [Theta.Polarized] [AGp.SemiLiftTheory] [AGp.ExpTheory]
    (hc : L.IsHom A c) (cs : Surjective c.mulVec) (ab : AVType A)
    (ht : c.mulVecLin.ker ≤ lineHull L hTate)
    (hq : L.IsHom Y q) (qs : Surjective q.mulVec)
    (y : l → ℂ) (ry : IsRationalPoint ℚ y) (ne : y ≠ 0) :
    ∃ (G : AGp (Sp ℂ)) (S : G.SemiData) (D : (l → ℂ) →ₗ[ℂ] G.Lie s),
      Y.F id 0 ≤ D.ker ∧ (∀ v, c *ᵥ v = 0 → S.p.d s (D (q *ᵥ v)) = 0) ∧
      (∀ v : l → ℂ, IsRationalPoint ℚ v → D v ∈ G.latticeQ s) ∧ D y ≠ 0 := by
  obtain ⟨d,B,ab,p,hp,hw,kp⟩ := quotient_neg hc cs ab ht hq qs
  obtain ⟨A,μ,av,hμ⟩ := ab.uniformize
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := not_forall.mp (fun hh => ne (funext hh))
  let a : Module.Dual ℂ (l → ℂ) := tatePeriod • LinearMap.proj i
  obtain ⟨b,hb⟩ := correct kp a
  obtain ⟨θ,hθ⟩ := transport_functional μ b
  obtain ⟨P⟩ := AGp.exists_semiLift av (AGp.gmCoords ℂ) θ
  let D := P.e.symm.toLinearMap.comp
      ((μ.period.comp p.mulVecLin).prod (b.comp p.mulVecLin + a))
  have eq (v) : D v = P.e.symm (μ.period (p *ᵥ v), b (p *ᵥ v) + a v) := rfl
  refine ⟨_, P.semiData av, D, fun v hv => ?_, fun v hv => ?_, fun v rv => ?_, ?_⟩
  · have h : μ.period (p *ᵥ v) = 0 := hμ (hp.map_F_le id 0 ⟨v,hv,rfl⟩)
    rw [LinearMap.mem_ker, eq, h, hb v hv, Prod.mk_zero_zero, map_zero]
  · change P.p.d s (D _) = 0
    have h : (p*q) *ᵥ v = 0 := hw hv
    rw [eq, P.p_symm, mulVec_mulVec, h, map_zero]
  · obtain ⟨lat,e⟩ := hθ _ (hp.rat.mulVec rv)
    obtain ⟨z,hz⟩ := isRationalPoint_iff.mp ((isRationalPoint_pi_iff.mp rv) i)
    have : a v = (z : ℂ) * tatePeriod := by
      change tatePeriod * v i = _
      rw [← hz, mul_comm]
      rfl
    rw [eq, ← e, this]
    exact P.periodQ_add_rat _ lat z
  · rw [eq, Ne, LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero]
    rintro ⟨u,v⟩
    rw [← (hθ _ (hp.rat.mulVec ry)).2, u, map_zero, zero_add] at v
    exact mul_ne_zero tatePeriod_ne_zero hi v

end OAI.NumberTheory.Transcendence.MixedTate
