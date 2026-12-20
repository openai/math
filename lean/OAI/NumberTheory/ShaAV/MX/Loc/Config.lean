module
import OAI.NumberTheory.ShaAV.MX.Loc.Cutoff
public import OAI.NumberTheory.ShaAV.MX.Arena
public import OAI.NumberTheory.ShaAV.MX.Loc.Criteria
public import OAI.NumberTheory.ShaAV.SF.Jets.FiniteAPI

/-!
## The full grid as site configuration

At each complex place in an arena, use as cutoff sites all grid points;
their addresses are the images under `lens`. Both coarse and formal tests
read a pair of samples at sites in this common configuration.
-/

@[expose] public section
noncomputable section

namespace SAV.MX.Loc

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness.Jets Real Classical Filter

private lemma separated {n d : ℕ} [NeZero d] {x y : GridV n d} (h : x ≠ y) :
    1 / (d:ℝ) ≤ dist x.val y.val := by
  rw [dist_eq_norm, div_le_iff₀' (Nat.cast_pos.mpr (NeZero.pos d) : 0 < (d:ℝ))]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp
    (sub_ne_zero.mpr (show x.val ≠ y.val from fun he => h (Subtype.ext he)))
  have hk : d • (x.val - y.val) i = 0 := congrFun (GridV.val_killed (x-y)) _
  have hord := Nat.le_of_dvd (NeZero.pos d) (addOrderOf_dvd_of_nsmul_eq_zero hk)
  apply (AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_,NeZero.pos d,hk⟩) hi).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul (Nat.cast_le.mpr hord) (norm_le_pi_norm _ _) (norm_nonneg _) (by positivity)

private lemma many (u : ParamV) :
    (Fintype.card (u.Grid u.D) : ℝ) ≤ exp (u.L ^ 3) := by
  rw [GridV.card, Nat.cast_pow, ← exp_log (pow_pos (by money : 0 < (u.D:ℝ)) _), log_pow]
  money

private lemma sep (u : ParamV) {x y : u.Grid u.D} (h : x ≠ y) :
    exp (-u.L ^ 2) ≤ dist x.val y.val := by
  apply le_trans _ (separated h)
  money

private def address {n d : ℕ} (r : Xtor n ≃+ Xtor n) : GridV n d ↪ GridV n d where
  toFun x := ⟨r x, mem_gridV.mpr (by rw [← map_nsmul, GridV.val_killed, map_zero])⟩
  inj' _ _ h := Subtype.ext (r.injective (congrArg Subtype.val h))

/-- Small enough for arc bounds with per-level geometric shrinkage. -/
lemma tiny_le {u : ParamV} {l : ℕ} (hl : 2 ^ l ∣ u.D)
    {s : ℝ} (hs : 1 ≤ s) (hs' : s ≤ u.L) :
    exp (-u.L ^ 4) ≤ (s ^ (l+1))⁻¹ := by
  have hl' : (2:ℝ) ^ l ≤ u.D := by exact_mod_cast Nat.le_of_dvd u.D_pos hl
  rw [← exp_log (pow_pos (by money : 0 < s) _), log_pow]
  have h := Real.log_le_log (by positivity) hl'
  rw [log_pow] at h
  money

variable [ArchTorusKit] {X : AV} [X.Algebraic]

/-- Setup scale sufficiently large in terms of fixed geometry. -/
structure Room (A : DynData X) : Prop where
  ambient : (Fintype.card X.ι : ℝ) ≤ A.u.L
  metric : 4 * X.torConst ^ 2 * (8 * (Fintype.card X.ι + 1 : ℝ)) ≤ A.u.L

lemma room (X : AV) [X.Algebraic] : ∀ᶠ A in large X, Room A := by
  exact ((eventually_ge_L X _).and (eventually_ge_L X _)).mono fun _ h => ⟨h.1,h.2⟩

variable {A : DynData X} (hrm : Room A)

/-- Site array of the full grid at an embedding. -/
def config (hrm : Room A) (v : Arch A.K) :
    ArrayData X (A.u.Grid A.u.D) (2*A.u.dim) where
  e := A.arch v
  L := A.u.L
  pt x := (A.torus 1).symm x
  pos x := A.lens v x
  large := by money
  ambient := hrm.ambient
  many := by exact many A.u
  sep x y h := by
    let f := address (d := A.u.D) (A.lens v)
    have bound := sep A.u (f.injective.ne h)
    exact bound
  metric x y := by
    let p (g : A.u.Grid A.u.D) := (A.torus 1).symm g
    let c := X.chord (.inf (A.arch v)) (p x) (p y)
    have h : dist (A.lens v x) (A.lens v y) ≤ X.torConst * c :=
      A.torus_dist_le (A.arch v) (p x) (p y)
    rw [div_le_div_iff₀ A.u.L_pos (by positivity)]
    calc
      _ ≤ 4 * (X.torConst * c)^2 * (8 * (Fintype.card X.ι + 1 : ℝ)) := by gcongr
      _ = c^2 * (4 * X.torConst^2 * (8 * (Fintype.card X.ι + 1 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrm.metric (sq_nonneg _)

variable {d j D N k : ℕ} {ε τ R : ℝ} {ι σ : Type} [Fintype ι] [DecidableEq ι] [Finite σ]

/-- Pairing samples in this configuration gives localization in the sense of `Raw`. -/
lemma localized
    {q : Rows ι (A.u.Grid d) σ}
    (sc : Scale X (2*A.u.dim) q A.u.L D N k ε τ R)
    (rev : ι → ℕ) (hr : ∀ i j, q.idx i ≤ q.idx j → rev j ≤ rev i)
    (V : Matrix ι ι ℂ) (t : Xtor A.u.dim)
    (f : ι → X → ℂ) (hf : ∀ j, f j ∈ X.forms D)
    (p : Fin k → MvPowerSeries σ ℂ) (ix : ι → Fin k)
    (B T : ∀ v, (config hrm v).Sample (A.u.Grid d) σ)
    (hs : ∀ v i j, (B v).read q D (p (ix j)) (f j) i = if i = j then 1 else 0)
    (ht : ∀ v i j, (T v).read q D (p (ix j)) (f j) i = V i j)
    (hB : ∀ v g, ((B v).point g).val = g.val)
    (hT : ∀ v g, ((T v).point g).val = g.val + t) :
    Raw.Localized A.arena j rev q.site t ε τ R V := by
  intro v
  refine ⟨(config hrm v).e, A.arch_apply v, ?_⟩
  intro a ha hV
  let W (x y : ι) := exp (((j : ℝ) + rev y - rev x) * a)
  have hw : q.Weights W := by
    intro x y h z
    have : (rev x : ℝ) ≤ rev y := Nat.cast_le.mpr (hr _ _ h)
    unfold W
    constructor <;> gcongr
  obtain ⟨l,F,near,rank,bound⟩ := ArrayData.localize (config hrm v).cutoff sc V W hw hV
    (B v) (T v) f hf p ix (hs v) (ht v)
  let addr := address (d := A.u.D) (A.lens v)
  refine ⟨fun g => addr (l ((B v).point g)), fun g => addr (l ((T v).point g)),
    ?_,?_,?_,F,rank,?_⟩
  · intro ht0
    funext g
    rw [show (B v).point g = (T v).point g from Subtype.ext (by rw [hB, hT, ht0, add_zero])]
  · intro g
    rw [← hB v g]
    exact near _
  · intro g
    rw [← hT v g]
    exact near _
  · intro x y
    simp only [EmbeddingLike.apply_eq_iff_eq]
    rw [exp_sub, div_eq_mul_inv, ← exp_neg]
    exact bound x y

end SAV.MX.Loc
