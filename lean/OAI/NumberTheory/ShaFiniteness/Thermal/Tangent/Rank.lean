module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Tangent.Basic

/-!
## The tangent ranks and guessing budget

On finite-charge cuts the root mass agrees in the limit with the
mixture of endpoint masses. By sub/supermodularity this forces all
limiting masses to be valuations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}

lemma Bin.m_bound (b : Bin D) (l : Option ι) {x} (hx : x ∈ b.I) :
    b.m l x ≤ 1 + N ι := by
  refine (b.m_mono l hx.2).trans ?_
  cases l with
  | none => rw [b.m_root]; simp [N]
  | some i =>
    refine (b.X.d_le_b i b.I).trans ?_
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) b.btotal_le).trans
      (le_add_of_nonneg_left zero_le_one)

namespace Frame
variable (r : Frame D)

/-- Raw limit for any bin family (without the finite charge requirement). -/
def weight (l : Option ι) (x : Bin D → L) :=
  limUnder r.u (fun b => b.m l (x b))

lemma lim_weight (l) {x} (hx : ∀ b, x b ∈ b.I) :
    Tendsto (fun b => b.m l (x b)) r.u (𝓝 (r.weight l x)) :=
  tendsto_nhds_limUnder (converges_bounded
    (.of_forall fun b => ⟨b.m_nn l (hx b), b.m_bound l (hx b)⟩))

def w (l : Option ι) (x : r.Tan) := r.weight l x.val

lemma lw (l) (x) :
    Tendsto (fun b => b.m l (x.val b)) r.u (𝓝 (r.w l x)) :=
  r.lim_weight l x.mem

lemma balance (x) : (𝔼 i, r.w (some i) x) = r.w none x :=
  (sub_eq_zero.mp (ultr_eq ((r.lw none x).sub (tendsto_avg fun i => r.lw (some i) x))
    (r.lim_g x) (fun b => (b.g_eq _).symm))).symm

lemma mod_w (x y) (l) :
    r.w l (x ⊓ y) + r.w l (x ⊔ y) = r.w l x + r.w l y := by
  have hr : r.w none (x ⊓ y) + r.w none (x ⊔ y) ≤ r.w none x + r.w none y := by
    refine le_of_tendsto_of_tendsto' ((r.lw _ _).add (r.lw _ _)) ((r.lw _ _).add (r.lw _ _))
      fun b => ?_
    unfold Bin.m
    rw [sub_add_sub_comm, sub_add_sub_comm _ _ _ (b.X.μ _ b.I.fst)]
    exact sub_le_sub_right (b.X.sub ..) _
  have he i : r.w (some i) x + r.w (some i) y ≤
      r.w (some i) (x ⊓ y) + r.w (some i) (x ⊔ y) := by
    refine le_of_tendsto_of_tendsto' ((r.lw _ _).add (r.lw _ _)) ((r.lw _ _).add (r.lw _ _))
      fun b => ?_
    unfold Bin.m
    rw [sub_add_sub_comm, sub_add_sub_comm _ _ _ (b.X.μ _ b.I.fst)]
    exact sub_le_sub_right (b.X.supermod ..) _
  cases l with
  | none =>
    apply le_antisymm hr
    simp only [← balance, ← Finset.expect_add_distrib]
    exact avg_le he
  | some i =>
    refine le_antisymm ?_ (he i)
    by_contra! h
    apply hr.not_gt
    simp only [← balance, ← Finset.expect_add_distrib]
    exact Finset.expect_lt_expect (fun j _ => he j) ⟨i, Finset.mem_univ _, h⟩

/-- The rank contributed by each leg on the tangent lattice. -/
def ν (l : Option ι) : Val r.Tan where
  eval x := r.weight l x.val
  mono := fun {x y} h => le_of_tendsto_of_tendsto' (r.lw l x) (r.lw l y)
    fun b => b.m_mono l (h b)
  add x y := r.mod_w x y l

lemma lim_ν (l) (x) :
    Tendsto (fun b => b.m l (x.val b)) r.u (𝓝 (r.ν l x)) :=
  r.lw l x

@[simp] lemma ν_bot (l) : r.ν l ⊥ = 0 :=
  ultr_eq (r.lim_ν l _) tendsto_const_nhds (fun b => b.m_fst l)

@[simp] lemma ν_total : r.ν none ⊤ = 1 :=
  ultr_eq (r.lim_ν none _) tendsto_const_nhds (fun b => b.m_root)

lemma ν_nn (l) (x) : 0 ≤ r.ν l x := (r.ν_bot l).symm.trans_le ((r.ν l).mono bot_le)

lemma ν_avg (x) : (𝔼 i, r.ν (some i) x) = r.ν none x := r.balance x

lemma d1_avg (x y) : (𝔼 i, (r.ν (some i)).d1 x y) = (r.ν none).d1 x y := by
  simp only [Val.d1_eq_sub, Finset.expect_sub_distrib, ν_avg]

lemma d_avg (I : Seg r.Tan) : (𝔼 i, I.d (r.ν (some i))) = I.d (r.ν none) := by
  simp [Seg.d, Finset.expect_sub_distrib, ν_avg]

/-- A segment at component b. -/
def raw (I : Seg r.Tan) (b : Bin D) : Seg L :=
  Seg.mk (Tan.le_iff.mp I.fst_le_snd b)

lemma raw_le (I) (b) : r.raw I b ≤ b.I := ⟨(I.fst.mem b).1, (I.snd.mem b).2⟩

lemma raw_mem {I : Seg r.Tan} {x : r.Tan} (hx : x ∈ I) (b) : x.val b ∈ r.raw I b :=
  ⟨Tan.le_iff.mp hx.1 b, Tan.le_iff.mp hx.2 b⟩

lemma lim_inc (I) (l) :
    Tendsto (fun b => (r.raw I b).d (b.X.μ l)) r.u (𝓝 (I.d (r.ν l))) :=
  ((r.lim_ν l I.snd).sub (r.lim_ν l I.fst)).congr fun _ => sub_sub_sub_cancel_right ..

end Frame

/-- Raw guessing resource on segments. -/
def Bin.aux (b : Bin D) (I : Seg L) := b.Y.game.value I / N ι ^ θ p

lemma Bin.budget (b : Bin D) : Budget b.aux where
  nn I := div_nonneg (b.Y.game.budget.nn I) (rpow_nonneg (Nat.cast_nonneg _) _)
  split I _ h := by
    unfold Bin.aux
    rw [← add_div]
    exact div_le_div_of_nonneg_right (b.Y.game.budget.split I h)
      (rpow_nonneg (Nat.cast_nonneg _) _)

namespace Frame
variable (r : Frame D)

theorem guess [Nonempty ι] {c : ℝ} (h : ∀ᶠ b in r.u, b.aux b.I ≤ c) :
    ∃ G, Budget G ∧ G ⊤ ≤ c ∧ ∀ (I : Seg r.Tan) (i : ι), I.d (r.ν (some i)) / N ι ≤ G I := by
  have lim (I : Seg r.Tan) : ∃ v, Tendsto (fun b => b.aux (r.raw I b)) r.u (𝓝 v) :=
    converges_bounded (h.mono fun b hb => ⟨b.budget.nn _, (b.budget.mono (r.raw_le I b)).trans hb⟩)
  choose G hg using lim
  refine ⟨G, ⟨fun I => ge_of_tendsto' (hg I) (fun b => b.budget.nn _), ?_⟩,
    le_of_tendsto (hg ⊤) h, ?_⟩
  · intro I x hx
    exact le_of_tendsto_of_tendsto' ((hg _).add (hg _)) (hg I) fun b =>
      b.budget.split _ (r.raw_mem hx b)
  · intro I i
    rw [← add_zero (G I)]
    exact le_of_tendsto_of_tendsto' ((r.lim_inc I _).div_const _) ((hg I).add (r.lim_g I.fst))
      fun b => b.covers.guess b.band (r.raw_le I b) i

end Frame
end OAI.NumberTheory.ShaFiniteness.Thermal
