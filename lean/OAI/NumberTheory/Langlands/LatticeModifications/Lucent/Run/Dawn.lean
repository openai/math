module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Run.Trail

/-!
In a centered cofinal Trail, the harvested year is homogeneous and controls all earlier soft caps.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology

open Crystal
namespace Run

variable {J : Type}

structure Dawn (R : Run J) : Prop extends R.Trail where
  aligned : R.width = R.depth
  choice : Tendsto R.choice R.year.f atTop

variable {R : Run J} (dawn : R.Dawn)
include dawn in
private lemma dawn_par (j d) : R.par d j = R.depth j := by
  rw [par, dawn.aligned, div_self (R.depth_pos _).ne', one_pow, mul_one]

section
variable {α β : Type*} [Lattice α] [Ranked α] [OrderBot α] [Lattice β] [Ranked β] [OrderBot β]
  {ι F : Type} {D : Chart ι F α} {E : Chart ι F β} {K : Set (ι → ℝ)} {z : ι → ℝ}

private lemma earlier_gap (p : LocalPay K D E 0) (hz : z ∈ K) (s : F) (b u : ℝ) :
    gap (D s z b) (D s z u) ≤ gap (E s z b) (E s z u) := by
  simpa using p (fun _ => s) (fun _ => z) (fun _ => hz) (fun a : Bool => if a then b else u)
    {true} {false}

private lemma later_gap (p : LocalPay K D E 0) (hz : z ∈ K) (s : F) (b : ℝ) :
    gap (D s z b) ⊥ ≤ gap (E s z b) ⊥ := by
  simpa using p (fun _ => s) (fun _ => z) (fun _ => hz) (fun _ => b) {true} ∅
end

universe u
variable
  {I : Type u} {U : UFrame I} {v : Viewport U}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [Serre.Available.{u}]
  {ι F : Type} [Fintype ι] [Zero F] [Preorder F]
  {K : Set (ι → ℝ)} {δ : F → ℝ} {X : ℕ → Aerial C}
  {D : ∀ n, Chart ι F ((X n).Pic v)} {c mag base : ℝ}
  (k : GoodCone K) (q : Rises v K δ X D c mag base)
  {G : Chart ι F (R.book v X (Fintype.card ι)).packed}
  (h : (R.book v X (Fintype.card ι)).Binds (wing K) (R.pages v X D) G)
  {z : ι → ℝ}

include k q
private lemma cone_outline (n) : Outline K (D n 0) :=
  ((q.tidy n).outline 0).restrict (fun _ h => k.toWing h)

include dawn h

private lemma floorD (hz : z ∈ K) (b : ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    gap (D n 0 (t • z) (t*b)) ⊥ / t ≤ gap (G 0 z b) ⊥ := by
  apply ge_of_tendsto (yield_limit h (k.toWing hz) b)
  filter_upwards [dawn.depth.eventually (eventually_ge_atTop t),
    dawn.choice.eventually (eventually_ge_atTop n)] with j hr hn
  rw [yieldCost, dawn_par dawn, dawn.aligned]
  exact le_trans (div_le_div_of_nonneg_right
    (later_gap (q.grows hn) (k.smul_mem ht hz) _ _) ht.le)
    (radial_cost_mono k (cone_outline k q _) (q.soft _) hz b ht (R.depth_pos _) hr)

private lemma ray_le (hz : z ∈ K) (b : ℝ) {t : ℝ} (ht : 0 < t) :
    gap (G 0 (t • z) (t*b)) ⊥ ≤ t * gap (G 0 z b) ⊥ := by
  apply le_of_tendsto (yield_limit h (k.toWing (k.smul_mem ht hz)) _)
  filter_upwards with j
  rw [yieldCost, dawn_par dawn, dawn.aligned, ← mul_assoc, ← mul_smul,
    mul_comm t (gap ..), ← div_le_iff₀ ht, div_div]
  exact floorD dawn k q h hz b (mul_pos (R.depth_pos _) ht) _

lemma ray (hz : z ∈ K) (b : ℝ) {t : ℝ} (ht : 0 < t) :
    gap (G 0 (t • z) (t*b)) ⊥ = t * gap (G 0 z b) ⊥ := by
  refine le_antisymm (ray_le dawn k q h hz b ht) ?_
  have e := ray_le dawn k q h (k.smul_mem ht hz) (t*b) (inv_pos.mpr ht)
  rwa [inv_smul_smul₀ ht.ne', inv_mul_cancel_left₀ ht.ne', le_inv_mul_iff₀ ht] at e

private lemma dawn_clip (hz : z ∈ K) {b u t : ℝ} (hu : b < u) (ht : 0 < t) (n : ℕ) :
    clip (D n 0 z b) ⊥ t / t ≤
      (gap (G 0 z u) ⊥ - gap (G 0 z b) ⊥) / (u-b) := by
  apply ge_of_tendsto (((yield_limit h (k.toWing hz) u).sub
    (yield_limit h (k.toWing hz) b)).div_const _)
  filter_upwards [dawn.depth.eventually (eventually_ge_atTop 1),
    dawn.choice.eventually (eventually_ge_atTop n)] with j hr hn
  have o := cone_outline k q (R.choice j)
  have pos := R.depth_pos j
  have hz' := k.smul_mem pos hz
  have nest := o.radial hz' (inv_pos.mpr pos) (inv_le_one_of_one_le₀ hr) (R.depth j * b)
  rw [inv_smul_smul₀ pos.ne', inv_mul_cancel_left₀ pos.ne'] at nest
  have le : clip (D n 0 z b) ⊥ t ≤ clip (D (R.choice j) 0 z b) ⊥ t := by
    rw [(cone_outline k q n).toDeclines.clip_eq hz _ ht.le, o.toDeclines.clip_eq hz _ ht.le]
    exact earlier_gap (q.grows hn) hz 0 _ _
  refine (div_le_div_of_nonneg_right (le.trans (clip_mono_left nest _ _)) ht.le).trans ?_
  rw [clip, o.lowerD hz' _ ht.le, yieldCost, yieldCost, dawn_par dawn, dawn.aligned,
    ← sub_div, div_div, mul_sub]
  have e := (cost_convex o.toDeclines hz' ⊥).slope_mono_adjacent trivial trivial
    (sub_lt_self (R.depth j * b) ht) (mul_lt_mul_of_pos_left hu pos)
  rwa [sub_sub_cancel] at e

lemma earlier_soft (tidy : Tidy (wing K) δ G) {r : ℝ}
    (p : SoftCap K (G 0) r) (n : ℕ) :
    SoftCap K (D n 0) r := by
  intro z hz b
  rcases le_or_gt b 0 with hb|hb
  · rw [simplexVol_of_nonpos _ hb, mul_zero]
    exact tail_free (cone_outline k q n).toDeclines hz hb
  intro t ht
  have idt : Tendsto (fun x => x) (𝓝[>] b) (𝓝 b) := nhdsWithin_le_nhds
  have tv : Tendsto (simplexVol z) (𝓝[>] b) (𝓝 (simplexVol z b)) :=
    (vol_tendsto ((region k).pos hz) hb).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds idt)
  rw [mul_comm t, ← div_le_iff₀ ht]
  apply ge_of_tendsto (tv.const_mul r)
  filter_upwards [self_mem_nhdsWithin] with u hu
  refine (dawn_clip dawn k q h hz (show b < u from hu) ht n).trans ?_
  rw [div_le_iff₀ (sub_pos.mpr hu), mul_comm _ (u-b)]
  exact (tail_cost (tidy.outline _).toDeclines (k.toWing hz)).mp (p z hz u) b hu

end Run

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
