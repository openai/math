module

public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.PositivePrimitive

/-!
# Sandwich score cuts between finite PP expressions

For a fixed depth bound, bounded leaves, and positive threshold tolerance,
we only need PP expressions of bounded complexity to approximate cuts.
The cost need not be uniform as any of the three parameters vary.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion

section

variable {Λ : Type} [CompleteLattice Λ] {f g : Score Λ} {R : ℝ}

private lemma bounds : f.InRange (-R) R ↔
    f.ge (-R) = ⊤ ∧ ∀ t, R < t → f.ge t = ⊥ := by
  constructor
  · rintro ⟨l,u⟩
    exact ⟨top_unique (by simpa using l (-R)),
      fun t ht => bot_unique (by simpa [ht.not_ge] using u t)⟩
  · rintro ⟨l,u⟩
    constructor
    · intro t; rw [Score.ge_constant]; split
      · rw [← l]; exact f.ge_antitone ‹_›
      · exact bot_le
    · intro t; rw [Score.ge_constant]; split
      · exact le_top
      · exact (u t (lt_of_not_ge ‹_›)).le

private lemma bounds_mono {S} (hf : f.InRange (-R) R) (h : R ≤ S) : f.InRange (-S) S := by
  obtain ⟨l,u⟩ := bounds.mp hf
  exact bounds.mpr ⟨top_unique (l.ge.trans (f.ge_antitone (neg_le_neg h))),
    fun t ht => u t (h.trans_lt ht)⟩

variable [Ranked Λ] [CutOK Λ]

private lemma wedge (f g : Score Λ) {s t r} (h : r ≤ s+t) :
    f.ge s ⊓ g.ge t ≤ (f+g).ge r := by
  rw [Score.ge_eq_iInf_gt (f+g)]
  refine le_iInf₂ fun u hu => ?_
  rw [Score.gt_add]
  exact le_iSup₂_of_le (s,t) (hu.trans_le h) le_rfl

private lemma bounds_add (hf : f.InRange (-R) R) (hg : g.InRange (-R) R) :
    (f+g).InRange (-(2*R)) (2*R) := by
  obtain ⟨l,u⟩ := bounds.mp hf
  obtain ⟨m,v⟩ := bounds.mp hg
  apply bounds.mpr
  constructor
  · apply top_unique
    simpa only [l,m,inf_idem] using wedge f g (show -(2*R) ≤ -R + -R by linarith)
  · intro t ht
    apply bot_unique
    apply ((f+g).ge_le_gt ht).trans
    rw [Score.gt_add]
    refine iSup₂_le fun p hp => ?_
    rcases lt_or_ge R p.1 with h|h
    · exact inf_le_left.trans (u _ h).le
    exact inf_le_right.trans (v _ (by linarith)).le

/-- One-dimensional grid covering the possible first summand scores. -/
private def Net (R d : ℝ) (S : Finset ℝ) : Prop :=
  ∀ x ∈ Set.Icc (-R) R, ∃ i ∈ S, i+d < x ∧ x < i+2*d

private lemma net_exists (R d : ℝ) (hR : 0 ≤ R) (hd : 0 < d) :
    ∃ S, Net R d S ∧ (S.card : ℝ) ≤ 1 + 4*R/d := by
  let spot (i : ℕ) := -R + i*(d/2) - 3*d/2
  refine ⟨(Finset.range (⌊4*R/d⌋₊ + 1)).image spot, ?_, ?_⟩
  · rintro x ⟨l, u⟩
    let n := ⌊(x+R)/(d/2)⌋₊
    have small : n ≤ ⌊4*R/d⌋₊ := Nat.floor_mono (by
      apply (div_le_div_iff₀ (by positivity) hd).mpr
      nlinarith)
    refine ⟨_, Finset.mem_image_of_mem spot (Finset.mem_range.mpr (Nat.lt_succ_of_le small)),
      ?_, ?_⟩
    · have le : (n : ℝ)*(d/2) ≤ x+R :=
        (le_div_iff₀ (by positivity)).mp (Nat.floor_le
          (div_nonneg (by linarith) (by positivity)))
      unfold spot; linarith
    · have lt : x+R < ((n:ℝ)+1)*(d/2) :=
        (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
      unfold spot; linarith
  · apply (Nat.cast_le (α := ℝ)).mpr Finset.card_image_le |>.trans
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one, add_comm]
    exact add_le_add le_rfl (Nat.floor_le (by positivity))

private lemma wedge_sup (hf : f.InRange (-R) R) (hR : 0 ≤ R)
    {d t} (hd : 0 < d) {S} (hS : Net R d S) :
    (f+g).ge (t + 4*d) ≤ S.sup (fun i => f.ge (i+d) ⊓ g.ge (t-i+d)) := by
  apply ((f+g).ge_le_gt (s := t+3*d) (by linarith)).trans
  rw [Score.gt_add]
  refine iSup₂_le fun p hp => ?_
  obtain ⟨l,u⟩ := bounds.mp hf
  rcases lt_or_ge R p.1 with h|h
  · rw [u _ h]; exact inf_le_left.trans bot_le
  obtain ⟨i,hi,lo,high⟩ := hS (max (-R) p.1) ⟨le_max_left .., max_le (by linarith) h⟩
  apply le_trans _ (Finset.le_sup (b := i) hi)
  have := (le_max_right _ _).trans_lt high
  refine inf_le_inf ?_ (g.ge_antitone (by linarith))
  rcases lt_max_iff.mp lo with k|k
  · exact le_top.trans (l.ge.trans (f.ge_antitone k.le))
  · exact f.ge_antitone k.le

end

variable {L I G : Type} [Lattice L] [BoundedOrder L] [Ranked L] [Fintype I] [Add G]
variable {D : Ac.{0}} [Abel D] [Measured D] [LengthComplete D] {X : D}
variable {A : Action L G X} {v : I → L} {η : ℝ}
variable {B : ℝ} {n : ℕ} {f : (I → G) → Score (Sb X)}

lemma Mobile.range (hB : 0 ≤ B) (hf : Mobile A v η B n f) (s : I → G) :
    (f s).InRange (-(2^n*B)) (2^n*B) := by
  induction hf with
  | leaf r _ => simpa using r s
  | @succ n _ _ ih =>
    exact bounds_mono ih (by rw [pow_succ', mul_assoc]; linarith [show 0 ≤ 2^n*B by positivity])
  | add _ _ ih jh =>
    rw [pow_succ', mul_assoc]
    exact bounds_add ih jh
  | @move n _ _ _ e _ ge ih =>
    rw [pow_succ', mul_assoc]
    apply bounds_mono (R := 2^n*B) _ (by linarith [show 0 ≤ 2^n*B by positivity])
    obtain ⟨l,u⟩ := bounds.mp ih
    apply bounds.mpr
    exact ⟨by rw [ge,l,Mor.push_top,(e s).hom_epic.range],
      fun t ht => by rw [ge,u _ ht,Mor.push_bot]⟩

def Sandwich (B : ℝ) (n : ℕ) (d c : ℝ) : Prop :=
  ∀ {L I G : Type} [Lattice L] [BoundedOrder L] [Ranked L] [Fintype I] [Add G]
    {D : Ac.{0}} [Abel D] [Measured D] [LengthComplete D] {X : D}
    {A : Action L G X} {v : I → L} {η : ℝ} {f}, A.amp.scale = 1 → Mobile A v η B n f → ∀ t,
    ∃ u, Expr A v η c u ∧ ∀ s, (f s).ge (t+d) ≤ u s ∧ u s ≤ (f s).ge t

private lemma step_cost {a c x s : ℝ} (ha : 1 ≤ a) (hc : c ≤ x) (hx : 1 ≤ x)
    (hs : s ≤ a) (ps : 0 ≤ s) :
    max (c+3) (s*((c+c+1)+1)+1) ≤ (5*a)*x := by
  have pa := zero_le_one.trans ha
  apply max_le
  · nlinarith
  · calc
      _ ≤ s * (4*x)+1 := by gcongr; linarith
      _ ≤ a * (4*x)+1 := by have px := zero_le_one.trans hx; gcongr
      _ ≤ _ := by nlinarith

lemma sandwich_quant (hB : 0 ≤ B) (n : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ c ≥ 0, c ≤ (5 * (1 + 4 * 4^n * B/d))^n ∧ Sandwich B n d c := by
  induction n generalizing d with
  | zero =>
    refine ⟨1, zero_le_one, by simp, ?_⟩
    intro L I G _ _ _ _ _ D _ _ _ X A v η f sc hf t
    cases hf with
    | leaf _ ge =>
      exact ⟨_, (ge t).expr sc, fun s => ⟨Score.ge_antitone _ (by linarith),le_rfl⟩⟩
  | succ n ih =>
    have he : 0 < d/4 := by positivity
    obtain ⟨c,hc,cost,step⟩ := ih he
    obtain ⟨S,hS,card⟩ := net_exists (2^n*B) (d/4) (by positivity) he
    refine ⟨max (c+3) (S.card*((c+c+1)+1)+1), by positivity, ?_, ?_⟩
    · rw [pow_succ', show 4 * 4^(n+1) * B/d = 4 * 4^n * B/(d/4) by ring]
      have ha : 1 ≤ 1 + 4 * 4^n * B/(d/4) := le_add_of_nonneg_right (by positivity)
      apply step_cost ha cost (one_le_pow₀ (by linarith)) (card.trans _) (by positivity)
      rw [← mul_assoc]
      gcongr; norm_num
    intro L I G _ _ _ _ _ D _ _ _ X A v η f sc hf t
    have dt : t + d/4 ≤ t + d := by linarith
    cases hf with
    | succ hf =>
      obtain ⟨u,p,h⟩ := step sc hf t
      exact ⟨u,p.mono (le_max_of_le_left (by linarith)),
        fun s => ⟨(Score.ge_antitone _ dt).trans (h s).1,(h s).2⟩⟩
    | @move _ g _ hg e he' ge =>
      obtain ⟨u,p,h⟩ := step sc hg t
      refine ⟨_, (p.move sc he').mono (le_max_left ..), fun s => ?_⟩
      rw [ge,ge]
      exact ⟨Mor.push_mono _ ((Score.ge_antitone _ dt).trans (h s).1),Mor.push_mono _ (h s).2⟩
    | @add _ f g hf hg =>
      choose u pu hu using step sc hf
      choose w pw hw using step sc hg
      refine ⟨_, (Expr.finite_sup sc S (fun i =>
        (pu i).inf sc (pw (t-i)))).mono (le_max_right ..), fun s => ⟨?_,?_⟩⟩
      · conv => lhs; arg 2; rw [show d = 4*(d/4) by ring]
        apply (wedge_sup (hf.range hB s) (by positivity) he hS).trans
        exact Finset.sup_mono_fun fun i _ => inf_le_inf (hu i s).1 (hw (t-i) s).1
      · exact Finset.sup_le fun i _ =>
          (inf_le_inf (hu i s).2 (hw (t-i) s).2).trans (wedge _ _ (by linarith))

end OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion
