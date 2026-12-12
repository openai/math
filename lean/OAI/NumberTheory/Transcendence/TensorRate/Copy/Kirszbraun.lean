module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.Barycenter

/-!
# A Kirszbraun extension

Hilbert source, complete CAT(0) target. (Metric Kirszbraun;
cf. work of Lang–Schroeder, Alexander–Kapovitch–Petrunin.
See also the different extension in Tensor.WireGeometry.)

We use a short potential argument that builds the entire
extension at once, reminiscent of monotone-operator techniques
in Hilbert space.

Given contraction data assigning outputs yᵢ to points tᵢ, for each new x
minimize over (a,z) in Hilbert × target:
```
    supᵢ [ ‖a+tᵢ−2x‖² + d(z,yᵢ)² − 2 ‖tᵢ−x‖² ].
```
A strong convex objective, finite on the graph data (to see this
for input (tⱼ,yⱼ), expand the squares). At x=tᵢ, (a,z)=(tᵢ,yᵢ)
minimizes, as seen termwise for i and using contraction for the rest.

Now compare two such problems at x and x'. Apply variance in each,
testing the other minimizer. The two objectives differ by an affine
function (linear part ⟨4(x'−x),a⟩), so adding yields
‖a−a'‖²+d(z,z')² ≤ 2 ⟨x−x',a−a'⟩. Hence x↦z works.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.TensorRate.Copy.Kirszbraun

open OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped RealInnerProductSpace NNReal unitInterval

/-! ## Minimum of a supremum of shifted squared distances -/

variable {Y J : Type*} [MetricSpace Y] [CompleteSpace Y] [Space Y]

private lemma minimum [Nonempty J] (c : J → Y) (w : J → ℝ)
    (f : Y → J → ℝ) (hf : ∀ p j, f p j = dist (c j) p ^ 2 - w j)
    (h : ∃ p r, ∀ j, f p j ≤ r) :
    ∃ p r, (∀ j, f p j ≤ r) ∧
      ∀ q s, (∀ j, f q j ≤ s) → r + dist p q ^ 2 ≤ s := by
  obtain ⟨p₀,r₀,h₀⟩ := h
  let F p := ⨆ j, f p j
  let D := {p | BddAbove (Set.range (f p))}
  have leF {p} (hp : p ∈ D) (j) : f p j ≤ F p := le_ciSup hp _
  have bound {p r} (g : ∀ j, f p j ≤ r) : p ∈ D ∧ F p ≤ r :=
    ⟨⟨r, by rintro _ ⟨j,rfl⟩; exact g j⟩, ciSup_le g⟩
  have cnF {a b} (ha : a ∈ D) (hb : b ∈ D) (t : I) :
      chord a b t ∈ D ∧ F (chord a b t) ≤ (1 - (t : ℝ)) * F a + t * F b -
        (1 - (t : ℝ)) * t * dist a b ^ 2 := by
    apply bound
    intro j
    have h₁ := leF ha j
    have h₂ := leF hb j
    rw [hf] at h₁ h₂ ⊢
    have ht := unitInterval.nonneg t
    have ht' := unitInterval.one_minus_nonneg t
    linear_combination cn a b t (c j) + (1-(t:ℝ)) * h₁ + (t:ℝ) * h₂
  have quad : Quad D F := fun _ ha _ hb t => (cnF ha hb t).2
  have convex : Geoconvex D := fun _ ha _ hb t => (cnF ha hb t).1
  let sub (r : ℝ) := {p ∈ D | F p ≤ r}
  have closed (r) : IsClosed (sub r) := by
    have e : sub r = ⋂ j, {p | f p j ≤ r} := by
      ext p
      rw [Set.mem_iInter]
      exact ⟨fun hp j => (leF hp.1 j).trans hp.2,bound⟩
    rw [e]
    apply isClosed_iInter
    intro j
    simp_rw [hf]
    exact isClosed_le (by fun_prop) continuous_const
  have hmin : ∃ p ∈ sub r₀, IsMinOn F (sub r₀) p := by
    apply Quad.exists_min (fun _ ha _ hb => quad ha.1 hb.1) _ (closed r₀).isComplete
      ⟨p₀, bound h₀⟩
    · obtain ⟨j⟩ := ‹Nonempty J›
      use -w j
      rintro _ ⟨p,hp,rfl⟩
      apply le_trans _ (leF hp.1 j)
      rw [hf]
      exact neg_le_sub_iff_le_add.mpr (by nlinarith)
    · intro r
      have : {p ∈ sub r₀ | F p ≤ r} = sub (min r₀ r) := by
        ext p
        simp [sub,and_assoc]
      rw [this]
      exact closed _
    · intro a ha b hb t
      have ht := unitInterval.nonneg t
      have ht' := unitInterval.one_minus_nonneg t
      refine ⟨convex ha.1 hb.1 t, (quad ha.1 hb.1 t).trans ?_⟩
      refine (sub_le_self _ (by positivity)).trans ?_
      linear_combination (1 - (t:ℝ)) * ha.2 + (t:ℝ) * hb.2
  obtain ⟨p,hp,min⟩ := hmin
  have hm : IsMinOn F D p := by
    rw [isMinOn_iff]
    intro q hq
    exact (le_total (F q) r₀).elim (fun h => min ⟨hq,h⟩) hp.2.trans
  exact ⟨p,F p,leF hp.1, fun q s g =>
    (quad.variance convex hp.1 hm (bound g).1).trans (bound g).2⟩

/-! ## The comparison -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem hilbert : Space E where
  segment a b t := by
    use (1-(t:ℝ)) • a + (t:ℝ) • b
    intro z
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    apply le_of_eq
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left,inner_sub_right,inner_add_right,
      inner_add_left,real_inner_smul_left,real_inner_smul_right]
    ring

variable [CompleteSpace E]

local notation "Z" => WithLp 2 (E × Y)

open PeriodBounds.SurfaceEnergy (prod_dist_sq)

private lemma contraction [Nonempty J] (t : J → E) (y : J → Y)
    (hy : ∀ i j, dist (y i) (y j) ≤ dist (t i) (t j)) :
    ∃ g : E → Y, (∀ x x', dist (g x) (g x') ≤ dist x x') ∧ ∀ i, g (t i) = y i := by
  let : Space E := hilbert
  let c (x : E) (i : J) : Z := WithLp.toLp _ (x+x-t i,y i)
  let f (x : E) (p : Z) (i : J) :=
    dist (c x i) p ^ 2 - 2 * dist (t i) x ^ 2
  let d (i : J) : Z := WithLp.toLp _ (t i,y i)
  let k (x : E) (p : Z) := 2 * ‖x‖^2 - 4 * ⟪x, p.fst⟫
  have eq (x : E) (p : Z) (i : J) :
      f x p i = f 0 p i + k x p := by
    simp [f,c,k,prod_dist_sq]
    simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left,
      inner_sub_right, inner_add_right, inner_add_left, real_inner_comm _ x]
    ring
  have shift {x p r} (h : ∀ i, f x p i ≤ r) (z : E) :
      ∀ i, f z p i ≤ r + k z p - k x p := by
    intro i
    linear_combination h i + eq z p i - eq x p i
  have at_data (j i : J) : f (t j) (d j) i ≤ 0 := by
    simp [f,d,c,prod_dist_sq]
    rw [dist_comm (t j)]
    linarith only [pow_le_pow_left₀ dist_nonneg (hy i j) 2]
  obtain ⟨j⟩ := ‹Nonempty J›
  choose p r le var using fun x => minimum (c x) _ (f x) (fun _ _ => rfl)
    ⟨d j, _, shift (at_data j) x⟩
  refine ⟨fun x => (p x).snd, fun x z => ?_, fun i => ?_⟩
  · have h := var x _ _ (shift (le z) x)
    have h' := var z _ _ (shift (le x) z)
    rw [dist_comm] at h'
    rw [prod_dist_sq] at h h'
    refine le_of_sq_le_sq ?_ dist_nonneg
    have sq := sq_nonneg ‖(x-z) - ((p x).fst - (p z).fst)‖
    rw [norm_sub_sq_real, inner_sub_left, inner_sub_right, inner_sub_right, ←dist_eq_norm,
      ←dist_eq_norm] at sq
    dsimp [k] at h h'
    linear_combination h/2 + h'/2 + sq
  · have h := le (t i) i
    simp [f] at h
    have e := var (t i) _ _ (at_data i)
    have hd : p (t i) = d i := dist_le_zero.mp (by nlinarith only [h,e])
    exact congrArg (fun a : Z => a.snd) hd

/-- Lipschitz extension from a subset of Hilbert space to the whole space. -/
public theorem extend {K : ℝ≥0} {s : Set E} {f : E → Y} (hf : LipschitzOnWith K f s) :
    ∃ g, LipschitzWith K g ∧ Set.EqOn g f s := by
  rcases s.eq_empty_or_nonempty with rfl|h
  · refine ⟨fun _ => f 0, LipschitzWith.of_dist_le_mul (fun _ _ => ?_), Set.eqOn_empty _ _⟩
    rw [dist_self]
    positivity
  have := h.to_subtype
  have eq (x y : E) : dist ((K:ℝ) • x) ((K:ℝ) • y) = (K:ℝ) * dist x y := by
    rw [dist_eq_norm, ←smul_sub, norm_smul, dist_eq_norm, Real.norm_of_nonneg K.coe_nonneg]
  have hf' (i j : s) : dist (f i) (f j) ≤ dist ((K:ℝ) • (i:E)) ((K:ℝ) • (j:E)) :=
    (hf.dist_le_mul i i.2 j j.2).trans_eq (eq _ _).symm
  obtain ⟨g,hg,fg⟩ := contraction _ _ hf'
  exact ⟨fun x => g ((K:ℝ) • x),
    LipschitzWith.of_dist_le_mul (fun x y => (hg _ _).trans_eq (eq x y)),
    fun x hx => fg ⟨x,hx⟩⟩

end OAI.NumberTheory.Transcendence.TensorRate.Copy.Kirszbraun
