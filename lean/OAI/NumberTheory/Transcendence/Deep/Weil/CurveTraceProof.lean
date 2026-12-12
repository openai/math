module

public import OAI.NumberTheory.Transcendence.Deep.Weil.CurveTrace
public import OAI.NumberTheory.Transcendence.Deep.Weil.BettiTheory
public import OAI.NumberTheory.Transcendence.Deep.Weil.DeRham
import all OAI.NumberTheory.Transcendence.Deep.Weil.BettiTheory
import all OAI.NumberTheory.Transcendence.Deep.Weil.DeRham
import OAI.NumberTheory.Transcendence.Deep.Weil.PencilProfile
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import OAI.NumberTheory.Transcendence.Geo.Betti.Point
import OAI.NumberTheory.Transcendence.Geo.An.Smooth

/-!
# Curve trace node proof

Uses the Betti instance construction privately. In particular, rank one
in top degree and the Lefschetz class transformation give the expected
trace in degree two; the trace formula supplies the trace in degree one.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Deep.Weil

namespace Coh

lemma curve_trace {A : Coh} {f : A ⟶ A} (pd : A.PD 2)
    (r : Module.finrank ℂ (A.M 0) = 1)
    {h : A.M 2} (L : A.LClass 1 h)
    {q : ℕ} (hq : 0 < q) (fix : (nf q f).app 2 h = h) :
    LinearMap.trace ℂ _ (f.app 1) = q + 1 - eTrace f := by
  have inj := L.inj (add_zero 2) (by decide)
  have surj := L.surj (add_zero 2) (by decide)
  have hn : h ≠ 0 := by
    intro e
    subst h
    have := Module.nontrivial_of_finrank_eq_succ r
    obtain ⟨x,hx⟩ := exists_ne (0 : A.M 0)
    exact hx (inj (by simp))
  have r2 : Module.finrank ℂ (A.M 2) = 1 := by
    rw [← (LinearEquiv.ofBijective _ ⟨inj,surj⟩).finrank_eq, r]
  have u : (nf q f).app 2 = LinearMap.id := by
    obtain ⟨c,hc,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one r2 ((nf q f).app 2)
    rw [hc, LinearMap.smul_apply, LinearMap.id_apply] at fix
    rw [hc, show c = 1 from smul_left_injective ℂ hn (fix.trans (one_smul ℂ _).symm), one_smul]
  have v : (nf q f).app 0 = LinearMap.id := by
    ext x
    apply inj
    rw [← fix, ← Hom.map_cup, fix, u]
    rfl
  have v0 : f.app 0 = LinearMap.id := by simpa [nf] using v
  have u2 : f.app 2 = (q : ℂ) • LinearMap.id := by
    rw [← u, nf]
    dsimp only
    rw [smul_smul, amp_two hq, mul_inv_cancel₀ (show (q : ℂ) ≠ 0 by exact_mod_cast hq.ne'), one_smul]
  unfold eTrace
  rw [finsum_eq_sum_of_support_subset _ (s := {0,1,2})]
  · simp [u2, v0, LinearMap.trace_id, r, r2]
    ring
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    by_contra! nt
    have : Subsingleton (A.M i) := by
      rcases show i < 0 ∨ 2 < i by omega with h | h
      · exact A.low h
      · exact pd.high h
    apply hi
    dsimp only
    rw [Subsingleton.elim (f.app i) 0, map_zero, smul_zero]

end Coh

lemma Theory.curve_trace [TraceFormula] {S : Setting} (T : Theory S)
    {X : SchFT S.O} [Smooth X.π] [IsProjective X.π] (hd : Dim X 1)
    (r : Module.finrank ℂ ((T.H X).M 0) = 1)
    {n : ℕ} (hn : 0 < n)
    {f : SpecEnd X} (hf : Framed n f) :
    LinearMap.trace ℂ _ ((T.sp f).app 1) = S.p ^ n + 1 - count f := by
  rw [← TraceFormula.trace T hd (hf.coordinate.traceable hn), ← Nat.cast_pow]
  obtain ⟨ι,_,j,_,hj⟩ := hf.comm
  obtain ⟨z,L⟩ := T.hl hd j
  apply Coh.curve_trace (T.pd hd) r L (zero_lt_one.trans (S.one_lt hn))
  rw [← ((T.compatible hj).norm _).comm, T.fixesP ι hn]


open Cell Betti ComplexBetti

public theorem CTraceCurve.assemblyStep [TraceFormula]
    [Geo.Comparison] [Bounded] [BettiExcision] [Cell.KunB]
    (hp : CupPD) (hr : ProjectiveRanks)
    (hw : WeakLefschetz.Compact) (hh : ProjectiveLefschetz)
    (weights : Weights) : CTraceCurve where
  trace_one {S τ} E {X} _ _ _ hd {n} hn {f} hf := by
    obtain ⟨w⟩ := weights
    have : Smooth (fiber τ X).π := MorphismProperty.of_isPullback (X.cart _).pb inferInstance
    have : GeometricallyConnected (fiber τ X).π :=
      MorphismProperty.of_isPullback (X.cart _).pb inferInstance
    have : PathConnectedSpace ((fiber τ X).pt stdC) := by
      have := Analytic.CManifold.lpc ((fiber τ X).pt stdC)
      rw [pathConnectedSpace_iff_connectedSpace]
      exact (fiber τ X).π.connected_an stdC
    rw [← LinearMap.trace_conj' (E.sp f 1) (toBet (fiber τ X) 1)]
    change LinearMap.trace ℂ _ (E.bet.sp f 1) = _
    rw [← LinearMap.trace_conj' (E.bet.sp f 1) (cmp w τ X 1)]
    apply Theory.curve_trace (theory w E.bet hp hr hw hh) hd _ hn hf
    exact (constEquiv ((fiber τ X).pt stdC) ℂ ℂ).finrank_eq.symm.trans
      (Module.finrank_self _)

end OAI.NumberTheory.Transcendence.Deep.Weil
