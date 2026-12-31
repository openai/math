module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Port.Gantry
import OAI.NumberTheory.Langlands.LengthScale
import OAI.NumberTheory.Langlands.Layout.Stitch.StitchOps
import OAI.NumberTheory.Langlands.RelA.Rank
import OAI.NumberTheory.Langlands.Split.SplitLength

/-!
# Paying the toll: sparse Frobenius nets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

private lemma stitch_net {C : Ac} [Abel C] [Measured C] {x : C} {I K : Type}
    {L : Layout x I} {M : Layout x K} {R : I → K → Prop} {r ε : ℝ}
    (h : L.Stitch (len C) M R r) (hr : r < len C x) (he : r ≤ ε) :
    Nonempty (Net L M ε R) := by
  obtain ⟨E,_,a,b,N,p,d,u,v⟩ := h
  have : Nonempty E := by
    by_contra! hempty
    have hz : len C N.obj = 0 := by rw [N.split.len_eq]; simp
    have hd := (N.pack.tgt_le_defect (len C)).trans d
    linarith only [hd, hr, (N.pack.rank_le_src (len C)).trans_eq hz]
  exact ⟨⟨E,a,b,p,N,d.trans he,u.mono he,v.mono he⟩⟩

open Whirl Sight Sparse Restr Real Incidence

namespace Port

variable {p : ℕ} [Fact p.Prime] {K₀ K : GField} {ε δ L : ℝ} {m z : ℕ}
variable (P : Port p K₀ K ε δ L m)

lemma fee_bound {ban : Finset Nat.Primes} (h : (∑ q ∈ ban, logPrime q / q.val) ≤ δ) :
    fee (T m) P.site.H K₀ ban ≤ H m * min ε (1/2) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left P.norm P.permit_m.H_pos.le)
  rw [mul_add, ← mul_assoc (H m) (10000 * _), mul_one_div]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left h ?_)
  exact mul_nonneg P.permit_m.H_pos.le (mul_nonneg (by norm_num)
    (zero_le_one.trans (one_le_lowOrder _)))

namespace Fleet

variable {P} {a : K₀.G} (F : P.Fleet z a (width P.site.x))

def label (j : F.batch) : AbsGal ℚ := lift (F.line.mark j).label

lemma label_coarse (j) : K₀.proj (F.label j) = a :=
  (P.res_lift _).trans (F.coarse j)

variable {Q : Nat.Primes → Prop} {ban : Finset Nat.Primes}

lemma edge (allow : ∀ q ∉ ban, y p z ≤ logPrime q → logPrime q ≤ y p z + L + 1/16 → Q q)
    (g : Gp p) (i : K.G) (j : F.batch)
    (h : ∃ k, (F.e g).symm k = j ∧ Link P.bad ban le_rfl (P.arm z (F.S g)) i k) :
    ∃ q, Q q ∧ Match K ((localPlace p).galMap g * F.label j * (lift i)⁻¹) q := by
  obtain ⟨k,hk,h⟩ := h
  have e := (F.e g).symm_apply_eq.mp hk
  subst k
  obtain ⟨w,bgood,outside,lo,hi,he⟩ := h
  refine ⟨w.p, allow _ outside ?_ ?_, P.setup.unram _ bgood, w, rfl, ?_⟩
  · rw [← neg_neg (y p z)]
    exact lo
  · rw [show y p z + L = -(-y p z - L) by ring]
    exact hi
  · rw [GField.res_refl, ← (F.tracks g).label] at he
    rw [map_mul, map_mul, map_inv, label, proj_lift, proj_lift]
    exact (mul_inv_eq_iff_eq_mul.mpr he)

end Fleet

variable [EN.Env]

namespace Counter

variable {P} {Ω : Type} [Finite Ω] [Nonempty Ω] {rate : ℝ} (C : P.Counter Ω rate)

variable [LocalContactSum]

theorem net (hz : Permit p L m z) {a : K₀.G} (F : P.Fleet z a (width P.site.x))
    {Q} (trim : Trim (start p z) (ratio L) δ Q) (x : K₀.G) (g : Gp p) :
    Nonempty (Net (C.pier.low x) (C.high F g P.W) ε fun i j =>
      ∃ q, Q q ∧ Match K ((localPlace p).galMap g * F.label j * (C.pier.label x i)⁻¹) q) := by
  obtain ⟨ban, cost, allow⟩ := hz.ban trim
  have hg : Groups le_rfl (P.arm z (F.S g)) (F.e g).symm := by
    intro i j h h'
    exact congrArg _ (groups_refl _ i j h h')
  have hs := (C.works hz (F.buoy g)).stitch (C.basin x) hg ban
  have scaled := hs.rescale _ (inv_pos.mpr (C.len_pos P.W))
  have hle :
      (len C.D.C (C.slab P.W))⁻¹ * fee (T m) P.site.H K₀ ban ≤ min ε (1/2) :=
    (inv_mul_le_iff₀ (C.len_pos _)).mpr (by rw [C.len_broad]; exact P.fee_bound cost)
  refine stitch_net ?_ ?_ (min_le_left ε (1/2))
  · refine (scaled.mono hle).imp ?_
    intro i j
    exact F.edge allow g _ j
  · rw [Panel.Normal.len_X]
    exact lt_of_le_of_lt (min_le_right ..) (by norm_num)

theorem open_pier [Sparse.PackingAPI] : C.pier.Open L (ratio L) δ m := by
  refine ⟨K.card_G.trans_le P.degree, P.permit_m, ?_⟩
  intro z zm mz a Q trim
  have hz := P.permit zm mz
  obtain ⟨F⟩ := P.fleet zm a P.width_eq
  exact ⟨{
    batch := F.batch
    total := F.total
    label := F.label
    coarse := F.label_coarse
    line := F.line
    ordered := F.ordered
    left := F.left
    high := C.high F
    lane := fun g w => C.high_lane F g w
    defect := fun g _ => C.high_defect F g hz
    net := fun x g => (C.net hz F trim x g).some
  }⟩

end Counter
end Port

open _root_.Filter

theorem channel [EN.Env] [Sparse.PackingAPI] [PNT.DiscBound] [LocalContactSum]
    (ht : Sight.Target) (hs : Sparse.Theorem) : Channel := by
  intro p _ K₀ bad
  have hL := stretch_pos p K₀
  refine ⟨stretch p K₀, ratio (stretch p K₀), one_le_exp (by positivity), ?_⟩
  obtain ⟨c,counters⟩ := Port.counters ht hs
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := ports p K₀ bad hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h, T_top.eventually (eventually_ge_atTop c)]
    with m hm hc K D Ω _ _ rate hr
  obtain ⟨P⟩ := hm K D
  obtain ⟨C⟩ := counters P hc Ω rate hr
  exact ⟨C.pier, C.open_pier⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
