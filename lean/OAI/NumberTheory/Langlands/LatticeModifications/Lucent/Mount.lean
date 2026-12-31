module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Annual.Files
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Costs

/-!
Mount a chart on an annual archive under monthly soft caps.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology

open Crystal
variable {ι F : Type} {K : Set (ι → ℝ)} {δ : F → ℝ}

section
variable [Fintype ι] {α : Type*} [Lattice α] [Ranked α] [OrderBot α] [Lowers α]
  {D : (ι → ℝ) → ℝ → α} {m p w : ℝ}
  (hp : 0 < p) (hw : 0 < w) (q : Declines K D)
  (t : SoftCap K D (m * p / w ^ (Fintype.card ι + 1))) {z : ι → ℝ}
include hp hw q t

lemma cap_annual (hz : z ∈ K) (h : ℝ) :
    gap (D z (w*h)) ⊥ / p ≤ m * simplexCall z h := by
  apply (div_le_iff₀ hp).mpr
  refine (cap_le t q hz (w*h)).trans_eq ?_
  rw [call_dilate z h hw]
  field_simp

lemma fee_annual (hz : z ∈ K) {u h : ℝ} (lt : u < h) :
    gap (D z (w*h)) ⊥ / p - gap (D z (w*u)) ⊥ / p ≤ (h-u) * (m * simplexVol z h) := by
  rw [← sub_div]
  apply (div_le_iff₀ hp).mpr
  have hv : simplexVol z (w*h) = w ^ Fintype.card ι * simplexVol z h := by
    simpa only [one_smul, div_one] using vol_scale z h one_pos hw
  refine ((tail_cost q hz).mp (t z hz _) _ (mul_lt_mul_of_pos_left lt hw)).trans_eq ?_
  rw [hv, ← mul_sub, pow_succ]
  field_simp
end

universe u
namespace Annual
variable {I : Type u} {J : Type} {U : UFrame I} {V : UFrame J}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)] [∀ i, Tau (C i)]
  [Serre.Available.{u}] {P : Depot J} {A : Annual U V P C}
  {D : A.Shelf ι F} {G : Chart ι F A.packed}

def stridePages (A : Annual U V P C) (D : A.Shelf ι F) : A.Shelf ι F :=
  fun j r s z h => D j r s z (A.mix.stride j * h)

variable [Preorder F] [Zero F]

lemma Binds.tidy (h : A.Binds K (A.stridePages D) G) (k : Region K)
    (q : ∀ᶠ j in V.f, ∀ r, Tidy K δ (D j r)) : Tidy K δ G where
  outline s := {
    zero := by
      intro z hz
      refine (h z hz s _).eq A.files_bot (q.mono fun j hj r => ?_)
      rw [stridePages, mul_zero, ((hj r).outline s).zero hz]
    lowerD := by
      intro z hz b t ht
      refine ((h z hz s b).lower t).eq (h z hz s _) (q.mono fun j hj r => ?_)
      dsimp only [stridePages]
      rw [mul_sub]
      exact ((hj r).outline s).lowerD hz _ (mul_nonneg (A.mix.stride_pos j).le ht)
    anti := fun hz hz' le b =>
      (h _ hz' s b).le (h _ hz s b) (q.mono fun _ hj r => ((hj r).outline s).anti hz hz' le _)
    gate _ := by
      constructor
      · intro z b t hz ht ht' hb
        refine le_trans ((h _ (k.radial ht hz) s _).le (h z hz s b)
          (q.mono fun j hj r => ?_)) hb
        dsimp only [stridePages]
        rw [mul_left_comm]
        exact ((hj r).outline s).radial hz ht ht' _
      · intro z z' u v a b hz hz' hu hv ha hb he
        refine le_trans ((h _ (k.convex hz hz' ha hb he) s _).le ((h z hz s u).sup (h z' hz' s v))
          (q.mono fun j hj r => ?_)) (sup_le hu hv)
        dsimp only [stridePages]
        rw [mul_add, mul_left_comm _ a, mul_left_comm _ b]
        exact ((hj r).outline s).chord hz hz' _ _ ha hb he
  }
  anti hz le b := (h _ hz _ b).le (h _ hz _ b) (q.mono fun _ hj r => (hj r).anti hz le _)
  scale := by
    intro z hz s b
    refine tendsto_nhds_unique ((h z hz s b).gap A.files_bot)
      ((((h z hz 0 b).gap A.files_bot).const_mul (δ s)).congr' (q.mono fun j hj => ?_))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    dsimp only [stridePages]
    rw [(hj r).scale hz s, mul_div_assoc]

variable [Fintype ι]

lemma season (k : Region K) (δp : ∀ s, 0 ≤ δ s) {m : ∀ j, P.racks j → ℝ} {c : ℝ}
    (total : Tendsto (fun j => ∑ r, m j r) V.f (𝓝 c))
    (h : ∀ᶠ j in V.f, ∀ r, Tidy K δ (D j r) ∧
      SoftCap K (D j r 0) (m j r * A.mix.par j / A.mix.stride j ^ (Fintype.card ι + 1))) :
    ∃ G, A.Binds K (A.stridePages D) G ∧ Tidy K δ G ∧ SoftCap K (G 0) c := by
  let G : Chart ι F A.packed := fun s z b => A.mount (fun j r => A.stridePages D j r s z b)
  have files : A.Binds K (A.stridePages D) G := by
    intro z hz s b
    have t := ((total.mul_const (simplexCall z b)).const_mul (δ s)).eventually
      (ge_mem_nhds (lt_add_one _))
    apply mounts (R := δ s * (c * simplexCall z b) + 1)
    filter_upwards [h, t] with j hj tj
    refine le_trans ?_ tj
    change _ ≤ δ s * ((∑ r, m j r) * simplexCall z b)
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum (fun r _ => ?_)
    rw [← Snapshot.gap_bot, stridePages, (hj r).1.scale hz s, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (cap_annual (A.mix.par_pos _) (A.mix.stride_pos _)
      ((hj r).1.outline _).toDeclines (hj r).2 hz b) (δp _)
  have q := files.tidy k (h.mono fun _ hj r => (hj r).1)
  refine ⟨G, files, q, fun z hz b => (tail_cost (q.outline _).toDeclines hz).mpr ?_⟩
  intro u lt
  refine le_of_tendsto_of_tendsto (((files z hz _ b).gap A.files_bot).sub
    ((files z hz _ u).gap A.files_bot)) ((total.mul_const _).const_mul _) ?_
  filter_upwards [h] with j hj
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum (fun r _ => fee_annual (A.mix.par_pos _) (A.mix.stride_pos _)
    ((hj r).1.outline _).toDeclines (hj r).2 hz lt)

end Annual

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
