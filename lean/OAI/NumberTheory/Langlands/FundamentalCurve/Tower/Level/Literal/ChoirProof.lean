module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.LiteralChoir
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalFixedAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.WideRow
public import OAI.NumberTheory.Langlands.TowerSpectrum
import OAI.NumberTheory.Langlands.PostIso
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Widen

/-!
# Choir via fixed renewal
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal

open ED ArithmeticIntersections Arith Filter _root_.Topology
open scoped InnerProductSpace

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [Division]
variable {d : Type} [Fintype d] {δ : ℝ}

lemma common_lie (hs : T.CoherentHeight) (L : T.Level) (v : d → L.height) (hd : 0 < δ) :
    ∃ (q : LieQuotient T.K), lie q ≤ L ∧ ∀ i,
      ∃ w : (lie q).height, dist (v i).val w.val < δ := by
  cases L with
  | lie q => exact ⟨q,le_rfl,fun i => ⟨v i, by simpa⟩⟩
  | full =>
    have h (i) : ∀ᶠ q : LieQuotient T.K in atTop,
        ∃ w : (lie q).height, dist (v i).val w.val < δ := by
      obtain ⟨w,⟨p,hp⟩,e⟩ := Metric.mem_closure_iff.mp (hs.dense (v i)) δ hd
      filter_upwards [eventually_ge_atTop p] with q pq
      exact ⟨⟨_,hs.mono (show lie p ≤ lie q from pq) hp⟩,e⟩
    obtain ⟨q,hq⟩ := (eventually_all.mpr h).exists
    exact ⟨q,le_full _,hq⟩

local notation "S" => B.heightScalar

lemma coordinate (L : T.Level) (w : d → L.height) :
    ∃ (r : d → d → ℚ) (u : (d → ℂ) →ₗ[ℂ] (S).H),
      (∀ x, u x ∈ L.height) ∧ (∀ i, u (GaussRat.toComplex ∘ rationalRow (r i)) = (w i).val) := by
  classical
  let b := Pi.basisFun ℂ d
  let r (i : d) : d → ℚ := Pi.single i 1
  refine ⟨r,L.height.subtype.comp (b.constr ℂ w),fun _ => Subtype.prop _,fun i => ?_⟩
  have e : GaussRat.toComplex ∘ rationalRow (r i) = b i := by
    funext j
    simp [r,b,rationalRow,Pi.single_apply,apply_ite]
  rw [e, LinearMap.comp_apply, Module.Basis.constr_basis]; rfl

variable [Division.Laws] [PencilExtension.{0}] [ResolutionAPI false]
variable [B.R.Coherent] [BasedUniqueAPI]
variable {L M : T.Level}
variable {m : BasedMap (M.horiz false).F (L.horiz false).F}

public lemma cost_eq (hs : (S).Valid) (hm : M.D.sub.IsInclusion L.D.sub m)
    {A : Diagram d M.H.B} (ha : M.hScalar.Horizontal A) (x : d → GaussRat) (v : L.height) :
    L.rowDefect (A.post m.bundleAF) x v =
      let y := GaussRat.toComplex ∘ x
      (gram A y y).re + ‖v.val‖ ^ 2 - 2 * (⟪v.val,(S).vec (M.realDiagram A) y⟫_ℂ).re := by
  have k := hm.hvec hs (M.D.sub.horiz_valid false (by simp))
    (L.D.sub.horiz_valid false (by simp)) ha (GaussRat.toComplex ∘ x)
  rw [M.D.sub.coe_hvec _ false ha, L.D.sub.coe_hvec _ false (wide_horizontal hs ha)] at k
  dsimp only [rowDefect,realDiagram]
  erw [(WireSys.Sub.based_similarity hs m).gram_post ha,k]
  simp

omit [Division] [Division.Laws] [PencilExtension.{0}] [ResolutionAPI false] [BasedUniqueAPI] in
lemma cost_lim {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {w : E} {g : ℕ → ℂ} {u : ℕ → E}
    (hg : Tendsto g atTop (𝓝 ⟪w,w⟫_ℂ))
    (hu : Tendsto u atTop (𝓝 w)) (v : E) :
    Tendsto (fun n => (g n).re + ‖v‖ ^ 2 - 2 * (⟪v,u n⟫_ℂ).re) atTop
      (𝓝 (dist v w ^ 2)) := by
  have e : dist v w ^ 2 = (⟪w,w⟫_ℂ).re + ‖v‖ ^ 2 - 2 * (⟪v,w⟫_ℂ).re := by
    rw [dist_eq_norm,norm_sub_sq (𝕜 := ℂ)]
    simp [inner_self_eq_norm_sq_to_K,pow_two]
    ring
  rw [e]
  refine (((Complex.continuous_re.tendsto _).comp hg).add tendsto_const_nhds).sub
    (tendsto_const_nhds.mul ((Complex.continuous_re.tendsto _).comp
      (tendsto_const_nhds.inner hu)))


public theorem choir [B.Valid] [T.Valid] [HaveSpectrum]
    (hs : (S).Valid) (hc : T.CoherentHeight)
    (fixed : ∀ q : LieQuotient T.K, ∃ (r : ℝ) (t : Tape B.P r) (l : t.Label q.G),
      FixedClaims l (T.motion q) S)
    (L : T.Level) : Choir L := by
  intro d _ v δ hd
  obtain ⟨q,hq,h⟩ := common_lie hc L v hd
  choose w hw using h
  obtain ⟨r,u,hu,he⟩ := coordinate (lie q) w
  obtain ⟨m,hm⟩ := exists_wider hq
  obtain ⟨_,_,_,f⟩ := fixed q
  obtain ⟨A,h⟩ := f.approximates false 0 u (fun x => f.height.symm ▸ hu x)
  have bound (i) : ∀ᶠ n in atTop,
      L.rowDefect ((A n).post m.bundleAF) (rationalRow (r i)) (v i) ≤ δ ^ 2 := by
    let x := GaussRat.toComplex ∘ rationalRow (r i)
    have less : dist (v i).val (u x) ^ 2 < δ ^ 2 := by
      rw [he]
      exact pow_lt_pow_left₀ (hw i) dist_nonneg (by decide)
    filter_upwards [(cost_lim (h.gram x x) (h.vec x) (v i).val).eventually
      (gt_mem_nhds less)] with n hn
    exact (cost_eq hs hm (h.horizontal n) ..).trans_le hn.le
  obtain ⟨n,hn⟩ := (eventually_all.mpr bound).exists
  exact ⟨q,m,A n,r,hq,hm,h.horizontal n,wide_horizontal hs (h.horizontal n),hn⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
