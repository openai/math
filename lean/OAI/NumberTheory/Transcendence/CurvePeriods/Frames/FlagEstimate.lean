module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Results
import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Cost
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# Determinant cost by a triangular flag (paper 6 frames)

Our variant of the frames argument exploits an extra feature available in
the failure set-up: positive average cost gap not just for the full space
but for all subspaces. So it suffices to fill the relevant projection
of the short hull *partially*. One can then use a triangular argument
on the projected space, estimating piece by piece.

Suppose the moments of vectors in the short hull are indexed (linearly)
by a finite-dimensional space V. Intersect the hull with the successive
kernels, from deep to shallow with respect to a filtration of V. A "good"
moment is a filtered morphism into the original system, provided deeper
ones are already killed. Thus for each dimension drop, one extracts
a proportional amount of determinant cost. There's a loss only on the
"boundary", measured by the codimension of the good moments.

We also need enough dimensions to drop: by rank-nullity this follows from
injectivity of V → moment maps from the hull into the target system (or
large rank of this marking).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Frames

open Module Submodule

variable {K P : Type} [Field K] [AddCommGroup P] [Module K P]

section Flag

/-- Compare a statistic on subspaces before and after filling a layer:
good generators cost nothing, arbitrary generators cost ≤ C. This estimate
charges only the growth modulo the good subspace W. -/
private lemma layer_bound
    {L H W : Submodule K P} [FiniteDimensional K H] [FiniteDimensional K W]
    (hLH : L ≤ H) (f : Submodule K P → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (all : ∀ T p, f T ≤ f (T ⊔ K ∙ p) + C)
    (good : ∀ T, L ≤ T → ∀ p ∈ H, p ∈ W → f T ≤ f (T ⊔ K ∙ p)) :
    f L + C * finrank K ↥(L ⊔ W) ≤ f H + C * finrank K ↥(H ⊔ W) := by
  suffices ∀ T : Submodule K P, L ≤ T → T ≤ H →
      f T + C * finrank K ↥(T ⊔ W) ≤ f H + C * finrank K ↥(H ⊔ W) from
    this _ le_rfl hLH
  intro T
  induction T using
      (measure fun T : Submodule K P => finrank K H - finrank K T).wf.induction with
  | h T ih =>
    intro hLT hTH
    rcases hTH.eq_or_lt with rfl | lt
    · exact le_rfl
    obtain ⟨p,hp,hpt,hgood⟩ : ∃ p ∈ H, p ∉ T ∧ (p ∈ W ∨ p ∉ T ⊔ W) := by
      obtain ⟨x,hx,hxt⟩ := SetLike.not_le_iff_exists.mp lt.not_ge
      by_cases h : x ∈ T ⊔ W
      · obtain ⟨y,hy,p,hp,rfl⟩ := mem_sup.mp h
        exact ⟨p, (H.add_mem_iff_right (hTH hy)).mp hx, fun e => hxt (T.add_mem hy e), .inl hp⟩
      · exact ⟨_,hx,hxt,.inr h⟩
    let U := T ⊔ K ∙ p
    have hpU : p ∈ U := mem_sup_right (mem_span_singleton_self p)
    have hTU : T < U := lt_of_le_not_ge le_sup_left (fun e => hpt (e hpU))
    have hUH : U ≤ H := sup_le hTH ((span_singleton_le_iff_mem _ _).mpr hp)
    have := finiteDimensional_of_le hUH
    have hdec : finrank K H - finrank K U < finrank K H - finrank K T := by
      have := finrank_lt_finrank_of_lt hTU
      have := finrank_mono hUH
      omega
    apply le_trans _ (ih U hdec (hLT.trans hTU.le) hUH)
    have mono : T ⊔ W ≤ U ⊔ W := sup_le_sup_right hTU.le _
    rcases hgood with good' | bad
    · exact add_le_add (good T hLT p hp good')
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (finrank_mono mono)) hC)
    · have strict : T ⊔ W < U ⊔ W :=
        lt_of_le_not_ge mono (fun e => bad (e (mem_sup_left hpU)))
      have hr : (finrank K ↥(T ⊔ W) : ℝ) + 1 ≤ finrank K ↥(U ⊔ W) := by
        exact_mod_cast finrank_lt_finrank_of_lt strict
      linarith only [show f T ≤ f U + C from all T p, mul_le_mul_of_nonneg_left hr hC]

end Flag

section Moments

variable {X Y : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  (E : P →ₗ[K] X →ₗ[K] Y)

/-- Kernel of the marking of U by moments. -/
def blind (U : Submodule K X) : Submodule K P :=
  LinearMap.ker (LinearMap.lcomp K Y U.subtype ∘ₗ E)

lemma mem_blind {U : Submodule K X} {p : P} :
    p ∈ blind E U ↔ ∀ x ∈ U, E p x = 0 := by
  refine LinearMap.mem_ker.trans ⟨?_, ?_⟩
  · exact fun h x hx => DFunLike.congr_fun h ⟨x,hx⟩
  · exact fun h => LinearMap.ext fun x => h x.val x.property

/-- Kill a space of moments. -/
def shut (U : Submodule K X) (V : Submodule K P) : Submodule K X :=
  U ⊓ blind E.flip V

lemma mem_shut {U : Submodule K X} {V : Submodule K P} {x : X} :
    x ∈ shut E U V ↔ x ∈ U ∧ ∀ p ∈ V, E p x = 0 :=
  mem_inf.trans (and_congr_right fun _ => mem_blind _)

lemma shut_eq_self {U : Submodule K X} {V : Submodule K P}
    (h : V ≤ blind E U) : shut E U V = U :=
  le_antisymm inf_le_left fun _ hx =>
    (mem_shut _).mpr ⟨hx, fun _ hp => (mem_blind _).mp (h hp) _ hx⟩

lemma shut_sup_span (U : Submodule K X) (V : Submodule K P) (p : P) :
    shut E U (V ⊔ K ∙ p) = shut E U V ⊓ (E p).ker := by
  ext x
  rw [mem_shut, mem_inf, mem_shut, and_assoc]
  change _ ∧ V ⊔ K ∙ p ≤ (E.flip x).ker ↔ _
  rw [sup_le_iff, span_singleton_le_iff_mem]
  rfl

lemma finrank_shut [FiniteDimensional K X] [FiniteDimensional K Y]
    (U : Submodule K X) (V : Submodule K P) [FiniteDimensional K V] :
    (finrank K V : ℝ) - finrank K ↥(V ⊓ blind E U) ≤
      (finrank K U - (finrank K (shut E U V) : ℝ)) * finrank K Y := by
  -- Each moment is determined as a map on U/shut(V).
  let M := shut E U V
  have sub : M ≤ U := inf_le_left
  let res : (U →ₗ[K] Y) →ₗ[K] M →ₗ[K] Y :=
    LinearMap.lcomp K Y (inclusion sub)
  have onto : res.range = ⊤ := by
    obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective (inclusion sub)
      (LinearMap.ker_eq_bot.mpr (inclusion_injective sub))
    refine LinearMap.range_eq_top.mpr fun f => ⟨f ∘ₗ g, ?_⟩
    change (_ ∘ₗ _) ∘ₗ _ = _
    rw [LinearMap.comp_assoc, hg, LinearMap.comp_id]
  let R := LinearMap.lcomp K Y U.subtype ∘ₗ E
  have h : V.map R ≤ res.ker := by
    rintro _ ⟨p,hp,rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.ext fun x =>
      ((mem_shut E).mp x.property).2 p hp)
  have hr := res.finrank_range_add_finrank_ker
  rw [onto, finrank_top, finrank_linearMap, finrank_linearMap] at hr
  rw [← R.finrank_map_add_finrank_inf_ker V, show R.ker = blind E U from rfl,
      Nat.cast_add, add_sub_cancel_right, sub_mul, le_sub_iff_add_le', ← Nat.cast_mul,
      ← Nat.cast_mul, ← hr, Nat.cast_add]
  exact (add_le_add le_rfl (Nat.cast_le.mpr (finrank_mono h)))

end Moments

section Cost

variable [NumberField K] {S : Marks K}
  {n d : Type} [Fintype n] [Fintype d]
  (A : TestSystem S n) (B : TestSystem S d)
  (H : Submodule K (n → K))
  (e : (n → K) →ₗ[K] (d → K))

omit [Fintype d] in
private lemma good_step {a : ℝ}
    (semi : ∀ T : Submodule K (d → K), a * finrank K T ≤ B.cost T)
    (good : ∀ v, ((A.test v).restrict H).Pulls (B.test v) (e ∘ₗ H.subtype)) :
    score A.cost a H ≤ score A.cost a (H ⊓ e.ker) := by
  have hc := TestSystem.cost_flag (A := A) (B := B) good
  rw [LinearMap.ker_comp, map_comap_eq, LinearMap.range_comp, range_subtype] at hc
  unfold score
  rw [← e.finrank_map_add_finrank_inf_ker H, Nat.cast_add, mul_add]
  linarith only [hc, semi (H.map e)]

/-- Loss per boundary moment. -/
def loss (d : Type) [Fintype d] (a : ℝ) (m : S → ℝ) : ℝ :=
  |a - ∑ v : S, v.val.weight * m v| * Fintype.card d

lemma loss_nonneg (d : Type) [Fintype d] (a : ℝ) (m : S → ℝ) :
    0 ≤ loss d a m := by
  unfold loss; positivity

private lemma any_step (a : ℝ) {m : S → ℝ} (low : ∀ v j, m v ≤ (A.test v).wt j) :
    score A.cost a H ≤ score A.cost a (H ⊓ e.ker) + loss d a m := by
  let z := ∑ v : S, v.val.weight * m v
  have hc := TestSystem.cost_le_diff low (inf_le_left (a := H) (b := e.ker))
  have hd : (a - z) * finrank K (H.map e) ≤ loss d a m := by
    refine mul_le_mul (le_abs_self _) ?_ (Nat.cast_nonneg _) (abs_nonneg _)
    exact Nat.cast_le.mpr ((H.map e).finrank_le.trans
      (finrank_fintype_fun_eq_card K).le)
  have hr : ((finrank K (H.map e)) : ℝ) = finrank K H - (finrank K ↥(H ⊓ e.ker) : ℝ) := by
    rw [eq_sub_iff_add_eq, ← Nat.cast_add, e.finrank_map_add_finrank_inf_ker]
  unfold score
  rw [hr, sub_mul] at hd
  linarith only [hc,hd]

/-- The triangular argument. `F` is a descending filtration of the
moment indexing space; `W` is the good range. Bound the rank of the
marking of the short hull by the size of the boundary. -/
lemma flag_estimate
    {U : Submodule K (n → K)} {a s : ℝ} (hsa : s ≤ a)
    (hull : IsLargest A.cost s U)
    (semi : ∀ T : Submodule K (d → K), a * finrank K T ≤ B.cost T)
    {m : S → ℝ} (low : ∀ v j, m v ≤ (A.test v).wt j)
    (E : P →ₗ[K] (n → K) →ₗ[K] d → K)
    (V W : Submodule K P) [FiniteDimensional K V] (sub : W ≤ V)
    (F : ℕ → Submodule K P) (anti : Antitone F)
    {N : ℕ} (start : F 0 = V) (last : F N = V ⊓ blind E U)
    (good : ∀ i, ∀ p ∈ F i, p ∈ W →
      ∀ H : Submodule K (n → K), F (i+1) ≤ blind E H →
      ∀ v, ((A.test v).restrict H).Pulls (B.test v) (E p ∘ₗ H.subtype)) :
    (a - s) * (finrank K V - (finrank K ↥(V ⊓ blind E U) : ℝ)) ≤
      (loss d a m * Fintype.card d) *
      (finrank K V - (finrank K ↥((V ⊓ blind E U) ⊔ W) : ℝ)) := by
  let f T := score A.cost a (shut E U T)
  let C := loss d a m
  have C0 : 0 ≤ C := loss_nonneg ..
  have := finiteDimensional_of_le sub
  have ff : Antitone (fun i => f (F i) + C * finrank K ↥(F i ⊔ W)) := by
    apply antitone_nat_of_succ_le
    intro i
    have := finiteDimensional_of_le ((anti (Nat.zero_le i)).trans start.le)
    apply layer_bound (anti i.le_succ) f C0
    · intro T p
      dsimp only [f]
      rw [shut_sup_span]
      exact any_step A _ _ a low
    · intro T sub' p hp hpw
      dsimp only [f]
      rw [shut_sup_span]
      apply good_step A B _ _ semi
      exact good i p hp hpw _ (fun q hq => (mem_blind _).mpr
        (fun x hx => ((mem_shut _).mp hx).2 q (sub' hq)))
  have est := ff (Nat.zero_le N)
  dsimp only [f] at est
  rw [start, sup_eq_left.mpr sub, last, shut_eq_self _ inf_le_right] at est
  have max := hull.le (shut E U V)
  have core :
      (a - s) * (finrank K U - (finrank K (shut E U V) : ℝ)) ≤
      C * (finrank K V - (finrank K ↥((V ⊓ blind E U) ⊔ W) : ℝ)) := by
    unfold score at est max
    linarith only [est,max]
  refine (mul_le_mul_of_nonneg_left (finrank_shut E U V)
    (sub_nonneg.mpr hsa)).trans ?_
  rw [finrank_fintype_fun_eq_card, ← mul_assoc, mul_right_comm (loss d a m)]
  exact mul_le_mul_of_nonneg_right core (Nat.cast_nonneg _)

end Cost
end OAI.NumberTheory.Transcendence.CurvePeriods.Frames
