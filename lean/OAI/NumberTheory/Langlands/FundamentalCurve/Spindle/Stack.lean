module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.CellRoom
import OAI.NumberTheory.Langlands.Split.SplitLength

/-!
# Stacking profiles and their call functions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac

namespace Office
variable {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L] (p : Office L)

def obj (J : CutTilt L) (t : ℝ) (x : L) := p.d x + J.bonus x - t * rk x

structure Live : Prop where
  bot : p.reg ⊥
  bound : ∃ b, ∀ x, p.reg x → p.d x ≤ b

variable {p}

lemma Live.call_le (h : p.Live) {J t b} (h' : ∀ x, p.reg x → p.obj J t x ≤ b) :
    p.call J t ≤ b := by
  have : Nonempty (Subtype p.reg) := ⟨⊥,h.bot⟩
  exact ciSup_le (f := fun x : Subtype p.reg => p.obj J t x) fun x => h' _ x.property



lemma Live.shift (h : p.Live) (a) : (p.shift a).Live where
  bot := h.bot
  bound := by
    obtain ⟨b,hb⟩ := h.bound
    rcases le_total 0 a with k | k
    · exact ⟨_, fun x hx => sub_le_sub (hb x hx)
        (mul_le_mul_of_nonneg_left (rk_mono bot_le) k)⟩
    · exact ⟨_, fun x hx => sub_le_sub (hb x hx)
        (mul_le_mul_of_nonpos_left (rk_mono le_top) k)⟩

lemma Live.le_call (h : p.Live) (J t) {x} (hx : p.reg x) :
    p.obj J t x ≤ p.call J t := by
  refine le_ciSup (f := fun x : Subtype p.reg => p.obj J t x) ?_ ⟨x,hx⟩
  obtain ⟨b,hb⟩ := (h.shift t).bound
  refine ⟨b + J.bonus ⊤, ?_⟩
  rintro _ ⟨z,rfl⟩
  change p.obj J t z ≤ _
  rw [obj,add_sub_right_comm]
  exact add_le_add (hb _ z.property) (J.bonus_mono le_top)

lemma Live.near (h : p.Live) (J t) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, p.reg x ∧ p.call J t ≤ p.obj J t x + ε := by
  by_contra! hn
  exact (sub_lt_self (p.call J t) hε).not_ge (h.call_le fun x hx =>
    le_sub_iff_add_le.mpr (hn x hx).le)

end Office

variable {C : Ac.{0}} [Abel C] {Y : C} {ι : Type} (d : Split Y ι)

/-- Component in a split. -/
def beltAt (i) (K : Sb Y) : Belt (d.block i) :=
  ⟨K ⊓ d.block i, bot_le, inf_le_right⟩

lemma beltAt_inf (i) (K H : Sb Y) : beltAt d i (K ⊓ H) = beltAt d i K ⊓ beltAt d i H :=
  RankIcc.ext (by simp only [beltAt,RankIcc.val_inf]; rw [inf_inf_inf_comm _ (d.block _), inf_idem])

@[simp] lemma beltAt_bot (i) : beltAt d i ⊥ = ⊥ := RankIcc.ext (bot_inf_eq _)
@[simp] lemma beltAt_top (i) : beltAt d i ⊤ = ⊤ := RankIcc.ext (top_inf_eq _)

variable [Fintype ι]

lemma beltAt_onto (k : ∀ i, Belt (d.block i)) :
    ∃ K, d.Stable K ∧ ∀ i, beltAt d i K = k i :=
  ⟨d.mix (fun i => (k i).val), d.stable_mix _, fun i =>
    RankIcc.ext ((d.mix_inf_block _ i).trans (inf_eq_left.mpr (k i).upper))⟩

def Office.stack (p : ∀ i, Office (Belt (d.block i))) : Office (Sb Y) :=
  ⟨fun K => d.Stable K ∧ ∀ i, (p i).reg (beltAt d i K),
   fun K => ∑ i, (p i).d (beltAt d i K)⟩

variable [Measured C] {d}

lemma rk_beltAt {K} (h : d.Stable K) : rk K = ∑ i, rk (beltAt d i K) := by
  simp only [Belt.ranks]
  exact h.len_eq _

lemma bonus_beltAt {K} (h : d.Stable K) (J : CutTilt (Sb Y)) (hJ : J.Uses d.Stable) :
    J.bonus K = ∑ i, (J.refMap (beltAt d i)).bonus (beltAt d i K) := by
  induction J with
  | nil => simp
  | cons p J ih =>
    rw [CutTilt.uses_cons] at hJ
    rw [CutTilt.bonus_cons, rk_beltAt (h.inf hJ.1), ih hJ.2, Finset.mul_sum]
    simp only [beltAt_inf,CutTilt.refMap_cons,CutTilt.bonus_cons, Finset.sum_add_distrib]

namespace Office

variable {p : ∀ i, Office (Belt (d.block i))}

omit [Measured C] in
lemma live_stack (h : ∀ i, (p i).Live) : (stack d p).Live where
  bot := ⟨d.stable_bot, fun i => by rw [beltAt_bot]; exact (h i).bot⟩
  bound := by
    choose b hb using fun i => (h i).bound
    exact ⟨∑ i, b i, fun K hk => Finset.sum_le_sum fun i _ => hb i _ (hk.2 i)⟩

lemma stack_call (h : ∀ i, (p i).Live) (J : CutTilt (Sb Y)) (hJ : J.Uses d.Stable) (t) :
    (stack d p).call J t = ∑ i, (p i).call (J.refMap (beltAt d i)) t := by
  have eq K (hk : d.Stable K) :
      (stack d p).obj J t K =
        ∑ i, (p i).obj (J.refMap (beltAt d i)) t (beltAt d i K) := by
    simp only [obj, stack, bonus_beltAt hk J hJ, rk_beltAt hk, Finset.mul_sum,
      Finset.sum_sub_distrib,Finset.sum_add_distrib]
  apply le_antisymm
  · apply (live_stack h).call_le
    intro K hk
    rw [eq K hk.1]
    exact Finset.sum_le_sum fun i _ => (h i).le_call _ _ (hk.2 i)
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (Fintype.card ι + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  choose k hk hobj using fun i => (h i).near (J.refMap (beltAt d i)) t hδ
  obtain ⟨K,hK,beltAtK⟩ := beltAt_onto d k
  refine (Finset.sum_le_sum fun i _ => hobj i).trans ?_
  rw [Finset.sum_add_distrib]
  apply add_le_add
  · simp_rw [← beltAtK]
    rw [← eq K hK]
    exact (live_stack h).le_call _ _ ⟨hK, fun i => by rw [beltAtK]; exact hk _⟩
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have : ((Fintype.card ι:ℝ) + 1) * δ = ε := mul_div_cancel₀ ε (by positivity)
    linarith

end Office
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
