module

public import OAI.RepresentationTheory.Langlands.Mirabolic.Formula.Density
import OAI.RepresentationTheory.Langlands.Mirabolic.Pieces
import OAI.NumberTheory.Langlands.MGL.BinaryLemmas

/-!
# Mirabolic pairing formula
-/

@[expose] public section
noncomputable section

namespace OAI.RepresentationTheory.Langlands.Mirabolic

open NumberTheory.Langlands
open MGL BZ

variable {K : Type} [NontriviallyNormedField K] {n m a b c : ℕ} {ψ : AddCharacter K}

open _root_.MeasureTheory Filter
open scoped ComplexConjugate ENNReal ComplexOrder

variable [LocalFld K] [IsUltrametricDist K]

namespace Formula

private abbrev up : MGL n K →* MGL (n+1) K := embedUL (Nat.le_succ n)

private abbrev lower (τ : SmRep (MGL (n+1) K)) :=
  τ.pull (⟨up,continuous_embedUL _⟩ : MGL n K →ₜ* MGL (n+1) K)

omit [LocalFld K] [IsUltrametricDist K] in
private lemma lc_coeff {W : SmRep (MGL n K)} (M : wh ψ W) (w : W) :
    IsLocallyConstant (whFn M w) := by
  intro s
  refine isOpen_iff_mem_nhds.mpr fun g hg => ?_
  have he := (continuous_const.mul continuous_id).tendsto g
    (f := fun x => g⁻¹*x)
  rw [inv_mul_cancel] at he
  filter_upwards [he.eventually (W.smooth w)] with x hx
  change M.val (W.ρ x w) ∈ s
  rwa [← mul_inv_cancel_left g x,W.ρ_mul,hx]

omit [LocalFld K] [IsUltrametricDist K] in
private lemma wh_coeff {W : SmRep (MGL n K)} (M : wh ψ W) (w : W) :
    ψ.IsWhittaker (whFn M w) := by
  intro u g
  rw [whFn_apply,W.ρ_mul,M.property _ u.property]
  rfl

variable [MeasurableSpace K] [BorelSpace K]
variable {dn : Measure (unip n K)} {dg ν : Measure (MGL n K)} [dg.IsHaarMeasure]
variable (hq : IsQHaar (unip n K).subtype dn dg ν) (rich : Rich ν)
variable {π τ : SmRep (MGL (n+1) K)}
variable (B : π →ₗ[ℂ] τ →ₗ[ℂ] ℂ)
variable (hb : ∀ p ∈ mirab (n+1) K, ∀ v w, B (π.ρ p v) (τ.ρ p w) = B v w)

include hq rich hb

private lemma density_wh {L : wh ψ π} {j} (hj : Lifts L j) :
    ∃ M : wh ψ⁻¹ τ, ∀ f w, Pairs ν
      (fun g => eval g f * whFn M w (up g)) (B (j f) w) := by
  obtain ⟨M,hM⟩ := rich.density ψ (lower τ) (B.comp j) (by
    intro g f w
    change B (j _) _ = _
    rw [hj.equiv]
    exact hb _ (mirabLift g).property _ _)
  have col (x : Fin n → K) (w : τ) :
      M.val (τ.ρ (column x) w) = ψ⁻¹ (eLast n K ⬝ᵥ x) * M.val w := by
    let w' := τ.ρ (column x) w
    let F (g) := ψ (lastRow g ⬝ᵥ x) * whFn M w' g
    have hc : IsLocallyConstant F :=
      ((wave_lc ψ (Multiplicative.ofAdd x)).comp_continuous continuous_lastRow).mul (lc_coeff M w')
    have hf : ψ⁻¹.IsWhittaker F := by
      intro u g
      unfold F
      rw [lastRow_mul_of_mem_unip u.property,wh_coeff,mul_left_comm]
    have he : F 1 = whFn M w 1 := by
      refine rich.at_one hq hc (lc_coeff M w) hf (wh_coeff M w) ?_
      intro f
      refine ⟨B (j f) w,?_,hM f w⟩
      obtain ⟨f',ej,ee⟩ := hj.column x f
      have hp : Pairs ν _ (B (j f') (τ.ρ (column x) w)) := hM f' w'
      rw [ej,hb _ (unip_le_mirab (column_mem_unip x))] at hp
      have eqn : (fun g => eval g f * F g) =
          fun g => eval g f' * whFn M w' g := by
        funext g
        rw [ee,mul_comm _ (eval _ f),mul_assoc]
      rwa [eqn]
    simp only [F,lastRow_one,whFn_apply,SmRep.ρ_one] at he
    rw [← he]
    simp [w']
  refine ⟨⟨M.val,?_⟩,hM⟩
  intro u hu w
  let p : mirab (n+1) K := ⟨u,unip_le_mirab hu⟩
  have hm := (mirab_mem_unip_iff p).mp hu
  change M.val (τ.ρ p.val w) = ψ⁻¹ (simpleSum p.val) * M.val w
  rw [← mirab_decomp p,τ.ρ_mul,col,
    simpleSum_mul (column_mem_unip _) ((embedUL_mem_unip ..).mpr hm),
    simpleSum_column,simpleSum_embedUL]
  change _ * M.val ((lower τ).ρ _ _) = _
  rw [M.property _ hm]
  simp [mul_assoc]

private def LeftPays {θ : AddCharacter K} (B : π →ₗ[ℂ] τ →ₗ[ℂ] ℂ)
    (ν : Measure (MGL n K)) (j : Test ψ n →ₗ[ℂ] π) (M : wh θ τ) (c : ℂ) :=
  ∀ f w, Pairs ν (fun g => c * (eval g f * whFn M w (up g))) (B (j f) w)

private lemma left_pays {L : wh ψ π} {j} (hj : Lifts L j)
    {θ : AddCharacter K} (e : θ = ψ⁻¹) (hτ : WhSmall θ τ) {M : wh θ τ} (hM : M ≠ 0) :
    ∃ c, LeftPays B ν j M c := by
  subst θ
  obtain ⟨M',hM'⟩ := density_wh hq rich B hb hj
  obtain ⟨c,rfl⟩ := hτ M M' hM
  refine ⟨c, fun f w => ?_⟩
  have eqn : (fun g => c * (eval g f * whFn M w (up g))) =
      fun g => eval g f * whFn (c • M) w (up g) := by
    funext g
    rw [mul_left_comm]
    rfl
  rw [eqn]
  exact hM' f w

variable {B} {L : wh ψ π} {M : wh ψ⁻¹ τ}

omit hb in
private lemma compare {j k} (hj : Lifts L j) (hk : Lifts M k)
    {c d} (h : LeftPays B ν j M c) (h' : LeftPays B.flip ν k L d) :
    c = d := by
  obtain ⟨f',e⟩ := rich.test ψ⁻¹
  have hc (c : ℂ) : IsLocallyConstant (c • fun g => eval g f') :=
    (eval_lc f').comp (c*·)
  have : (c • fun g => eval g f') 1 = (d • fun g => eval g f') 1 := by
    refine rich.at_one hq (hc c) (hc d) ((eval_isWhittaker f').smul c)
      ((eval_isWhittaker f').smul d) ?_
    intro f
    refine ⟨B (j f) (k f'),?_,?_⟩
    · convert h f (k f') using 1
      funext g
      rw [hk.eval_wh]
      exact mul_left_comm ..
    · rw [← LinearMap.flip_apply]
      convert h' f' (j f) using 1
      funext g
      rw [hj.eval_wh,mul_comm (eval g f')]
      exact mul_left_comm ..
  simpa [e] using this

lemma pairing_formula
    (hπ : WhSmall ψ π) (hτ : WhSmall ψ⁻¹ τ)
    (hL : L ≠ 0) (hM : M ≠ 0)
    (liftL : ∃ j, Lifts L j) (liftM : ∃ k, Lifts M k)
    (hsep : ∀ v, (∀ w, B v w = 0) → v = 0) :
    ∃ c ≠ 0, PairFormula L M B ν c := by
  have le := fun {j} (hj : Lifts L j) => left_pays hq rich B hb hj rfl hτ hM
  have ri := fun {k} (hk : Lifts M k) =>
    left_pays hq rich B.flip (fun p hp w v => hb p hp v w) hk (inv_inv ψ).symm hπ hL
  obtain ⟨j,hj⟩ := liftL
  obtain ⟨k,hk⟩ := liftM
  obtain ⟨c,h⟩ := le hj
  obtain ⟨d,h'⟩ := ri hk
  obtain rfl := compare hq rich hj hk h h'
  have hc : c ≠ 0 := by
    rintro rfl
    obtain ⟨f,hf⟩ := rich.test ψ
    have he : j f = j 0 := by
      rw [map_zero]
      exact hsep _ (fun w => by simpa using (h f w).2)
    simp [hj.injective he] at hf
  refine ⟨c,hc,fun v w hw => ?_⟩
  dsimp only
  apply Pairs.unscale hc
  rcases hw with ⟨j',hj',f,rfl⟩ | ⟨k',hk',f,rfl⟩
  · obtain ⟨d,hd⟩ := le hj'
    have := compare hq rich hj' hk hd h'
    subst d
    simp_rw [hj'.eval_wh]
    exact hd f w
  · obtain ⟨d,hd⟩ := ri hk'
    have := compare hq rich hj hk' h hd
    subst d
    simp_rw [hk'.eval_wh, mul_comm (whFn L v _)]
    exact hd f v

end Formula
end OAI.RepresentationTheory.Langlands.Mirabolic
