module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Desc
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Accord
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Cash is itself an assembly on the pulled back kernels

Uses joint generation and mask cost by refinements
(applied on the original assembly).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac

namespace Mask
open Filter Topology

section
variable {M : Type*} [GeneralizedBooleanAlgebra M] {f g : M → ℝ}

/-- Limits of partition sums define a finitely additive mass. -/
lemma add_of_finpartition_limits
    (t : ∀ x, Tendsto (fun p : Finpartition x => ∑ i ∈ p.parts, f i) atBot (𝓝 (g x))) :
    Add g := by
  classical
  constructor
  · have := t ⊥
    have h (p : Finpartition (⊥ : M)) : p.parts = ∅ := p.parts_eq_empty_iff.mpr rfl
    simp only [h, Finset.sum_empty] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  intro a b d
  let both := Finpartition a × Finpartition b
  let combine (p : both) : Finpartition (a ⊔ b) := {
    parts := p.1.parts ∪ p.2.parts
    supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr (by
      intro i hi j hj hij
      rcases Finset.mem_union.mp hi with hi | hi <;>
        rcases Finset.mem_union.mp hj with hj | hj
      · exact p.1.disjoint hi hj hij
      · exact d.mono (p.1.le hi) (p.2.le hj)
      · exact d.symm.mono (p.2.le hi) (p.1.le hj)
      · exact p.2.disjoint hi hj hij)
    sup_parts := by rw [Finset.sup_union, p.1.sup_parts, p.2.sup_parts]
    bot_notMem := by simp [p.1.bot_notMem, p.2.bot_notMem] }
  let L : Filter both := atBot ×ˢ atBot
  have tc : Tendsto combine L atBot := by
    refine tendsto_atBot.2 fun p => ?_
    have refine_side {s : M} (hs : s ≤ a ⊔ b) :
        ∀ᶠ q : Finpartition s in atBot, ∀ i ∈ q.parts, ∃ j ∈ p.parts, i ≤ j := by
      filter_upwards [eventually_le_atBot (p.restrict hs)] with q h i hi
      obtain ⟨k, hk, ik⟩ := h hi
      simp only [Finpartition.restrict, Finset.mem_erase, Finset.mem_image] at hk
      obtain ⟨_, j, hj, rfl⟩ := hk
      exact ⟨j,hj,ik.trans inf_le_left⟩
    filter_upwards [tendsto_fst.eventually (refine_side le_sup_left),
      tendsto_snd.eventually (refine_side le_sup_right)] with q hx hy
    intro i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · exact hx i hi
    · exact hy i hi
  apply tendsto_nhds_unique ((t _).comp tc)
  refine (((t a).comp tendsto_fst).add ((t b).comp tendsto_snd)).congr (fun p => ?_)
  symm
  refine Finset.sum_union (Finset.disjoint_left.mpr fun i hi hi' => ?_)
  exact p.1.ne_bot hi (le_bot_iff.mp (d (p.1.le hi) (p.2.le hi')))

end
end Mask

namespace LatticeModifications.Cuisine

open PIT Supply

variable {I : Type} {M : Machine I} [Serre.Available.{0}]
  {p : Lamps M} {Z : Type} {U : UFrame I}

abbrev Availability (U : UFrame I) (p : Lamps M) :=
  Climb (len (bowl U p).C) (fun _ => True)

lemma Recipe.total_assembly [GeneralizedBooleanAlgebra Z] [LengthComplete (bowl U p).C]
    {r : Recipe U p Z} {x a} {μ : Z → ℝ}
    (av : Availability U p) (rev : Revenue (r.k x a) μ) (Ω : Z) :
    Assembly Ω (r.k x a) μ (r.total Ω x a).β := by
  -- as collect_spec in LatticeModifications.AssemblyTower (avoid larger dependency)
  obtain ⟨X, β, H⟩ := (rev.captures Ω).exists_assembly av (fun _ => True.intro)
  obtain ⟨ν, h⟩ : ∃ ν, Assembly Ω (r.k x a) ν (r.total Ω x a).β :=
    Classical.epsilon_spec (p := fun d => ∃ ν, Assembly Ω (r.k x a) ν (DeltaData.β d))
      ⟨⟨X,β⟩, μ, H⟩
  have eq := tendsto_nhds_unique h.tendsto_stage_len H.tendsto_stage_len
  exact ⟨h.toContrib, H.toMaskBound, h.attains.trans eq, h.generates⟩

namespace Wage

variable (w : Wage U p Z) (Ω : Z) (x : Qty) (b : ℚ) (a : Batch M.N)

lemma free_cut (h : w.credit.isSome = false) : w.cut x b a = ⊤ := by
  unfold cut
  cases e : w.credit
  · rfl
  · simp [e] at h

lemma cropped_mono : (w.cropped x b a).insert.Monic := Pocket.take_monic ..

lemma cropped_range : (w.cropped x b a).insert.range = w.cut x b a :=
  Pocket.take_range _ _ (w.free_cut _ _ _)

lemma cropped_length : len _ (w.cropped x b a).obj = (len _).sb (w.cut x b a) := by
  rw [← (len _).rk_monic (w.cropped_mono x b a)]
  exact congrArg (len _).sb (w.cropped_range x b a)

lemma push_kernel (z : Z) :
    (w.cropped x b a).insert.push (w.kernel x b a z) = w.slit x b a z := by
  rw [kernel, Mor.push_pull, w.cropped_range, inf_comm]
  rfl

lemma Paid.forward_seq {w : Wage U p Z} {x x' : Qty} {b b' : ℚ} {a a'}
    {f : Tape M a a'} (hf : w.Paid x b x' b' f) :
    w.forward x b x' b' f ≫ₐ (w.cropped x' b' a').insert =
      (w.cropped x b a).insert ≫ₐ mealMap U p f :=
  Pocket.takeMap_insert _ hf.carries

variable [GeneralizedBooleanAlgebra Z]

variable [LengthComplete (bowl U p).C]

lemma share_spread :
    w.share Ω x b a = spread (w.recipe.total Ω x a).β (w.cut x b a) := by
  unfold spread
  refine IsLUB.unique ?_ isLUB_iSup
  unfold share
  apply Classical.epsilon_spec (p := IsLUB _)
  exact ⟨_,isLUB_iSup⟩

lemma cash_seq (z : Z) :
    w.cash Ω x b a z ≫ₐ (w.insert Ω x b a) =
      (w.cropped x b a).insert ≫ₐ (w.recipe.total Ω x a).β z := by
  apply Pocket.takeMap_insert
  rw [w.share_spread]
  exact le_iSup (fun i => ((w.recipe.total Ω x a).β i).push _) z

namespace Amount

variable {w x b a} {r : Rates Z} {c : ℝ}
  (h : w.Amount r x b a c) (av : Availability U p)
include h av

lemma total (Ω : Z) :
    Assembly Ω (w.recipe.k x a) (fun z => c * r.recipe x z) (w.recipe.total Ω x a).β :=
  Recipe.total_assembly av h.revenue Ω


lemma pocket_range (Ω : Z) :
    (w.insert Ω x b a).range = spread (w.recipe.total Ω x a).β (w.cut x b a) := by
  rw [← w.share_spread]
  apply Pocket.take_range
  intro hh
  rw [w.share_spread, w.free_cut _ _ _ hh, (h.total av Ω).spread_top]

lemma earn_spread (Ω : Z) :
    rk (spread (w.recipe.total Ω x a).β (w.cut x b a)) = c * r.earn x b Ω := by
  rw [← h.pocket_range av]
  exact ((len _).rk_monic (w.insert_monic ..)).trans (h.earn Ω)

lemma additive : Mask.Add (fun z => c * r.earn x b z) := by
  apply Mask.add_of_finpartition_limits (f := fun z => gap (w.cut x b a) (w.recipe.k x a z))
  intro Ω
  rw [← h.earn_spread av Ω]
  exact (h.total av Ω).tendsto_spread _

lemma ker_cash (Ω z : Z) :
    (w.cash Ω x b a z).ker = w.kernel x b a (Ω ⊓ z) := by
  have he := congrArg Mor.ker (w.cash_seq Ω x b a z)
  rw [Mor.ker_seq, Mor.ker_seq, (w.insert_monic ..).ker, Mor.pull_bot,
    h.revenue.ker_eq (h.total av Ω)] at he
  exact he

omit av [LengthComplete (bowl U p).C] in
lemma kernel_anti : Antitone (w.kernel x b a) :=
  fun _ _ hij => Mor.pull_mono _ (h.revenue.anti hij)

lemma assembly (Ω : Z) :
    Assembly Ω (w.kernel x b a) (fun z => c * r.earn x b z) (w.cash Ω x b a) where
  anti := h.kernel_anti
  mass := h.additive av
  bound z := by
    have e := h.ker_cash av z z
    rw [inf_idem] at e
    rw [← e, ← (len _).rk_eq_quot_ker, ← h.earn]
    exact (len _).rk_le_tgt _
  add := by
    have ad := (h.total av Ω).add
    constructor
    · apply (w.insert_monic Ω x b a).cancel.mp
      rw [w.cash_seq, ad.bot]
      simp
    · intro i j d
      apply (w.insert_monic Ω x b a).cancel.mp
      simp [w.cash_seq, ad.add d, Mor.add_seq, Mor.seq_add]
  supp z := by
    apply (w.insert_monic Ω x b a).cancel.mp
    rw [w.cash_seq, w.cash_seq, (h.total av Ω).supp]
  kill z := by
    rw [h.ker_cash av]
    exact h.kernel_anti inf_le_right
  attains := h.earn Ω
  generates S hs := by
    apply top_unique
    apply (w.insert_monic Ω x b a).push_le_push.mp
    rw [Mor.push_top, h.pocket_range av]
    apply iSup_le
    intro z
    have e := congrArg Mor.range (w.cash_seq Ω x b a z)
    rw [Mor.range_seq, Mor.range_seq, w.cropped_range] at e
    exact e ▸ Mor.push_mono _ (hs z)


lemma kernel_revenue : Revenue (w.kernel x b a) (fun z => c * r.earn x b z) where
  toMaskBound := (h.assembly av ⊥).toMaskBound
  bot := by rw [kernel, h.revenue.bot, Mor.pull_top]
  sup i j := by simp only [kernel, h.revenue.sup, Mor.pull_inf]
  attain z ε pos := by
    classical
    obtain ⟨q, hq⟩ := ((h.assembly av z).tendsto_stage_len.eventually
      (lt_mem_nhds (sub_lt_self _ pos))).exists
    change _ < _ at hq
    rw [Stage, Length.apply_bipro] at hq
    refine ⟨q,hq.le.trans (le_of_eq ?_)⟩
    exact Finset.sum_attach _ (fun z => len _ ((w.kernel x b a) z).quot)

lemma slit_lower (z : Z) :
    (len _).sb (w.cut x b a) - len _ (w.earns z x b a) ≤ (len _).sb (w.slit x b a z) := by
  rw [← w.push_kernel, Length.sb_push_monic _ (w.cropped_mono ..), ← w.cropped_length]
  apply sub_le_iff_le_add.mpr
  rw [h.earn]
  exact ((len _).sb_add_quot _).ge.trans
    (add_le_add le_rfl ((h.kernel_revenue av).bound z))

lemma slit_cash (Ω z : Z) :
    w.slit x b a z ≤ (w.cropped x b a).insert.push (w.cash Ω x b a z).ker := by
  rw [← w.push_kernel]
  exact Mor.push_mono _ ((h.assembly av Ω).kill z)


variable {x' : Qty} {b' : ℚ} {a' : Batch M.N} {c' : ℝ}
  {f : Tape M a a'} (h' : w.Amount r x' b' a' c') (hf : w.Paid x b x' b' f)
include h' hf

lemma map_seq (Ω : Z) :
    w.map Ω x b x' b' f ≫ₐ w.insert Ω x' b' a' = w.insert Ω x b a ≫ₐ
      act (w.recipe.total Ω x a).β (w.recipe.total Ω x' a').β (mealMap U p f) := by
  apply Pocket.takeMap_insert
  rw [w.share_spread, w.share_spread, spread_natural ((h.total av Ω).comm (h'.total av Ω) hf.sends)]
  exact mono_spread hf.carries

lemma square (Ω z : Z) :
    w.cash Ω x b a z ≫ₐ w.map Ω x b x' b' f =
      w.forward x b x' b' f ≫ₐ w.cash Ω x' b' a' z := by
  apply (w.insert_monic Ω x' b' a').cancel.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, w.cash_seq, h.map_seq av h' hf]
  rw [← Mor.seq_assoc, w.cash_seq, Mor.seq_assoc, (h.total av Ω).comm (h'.total av Ω) hf.sends]
  symm
  rw [← Mor.seq_assoc, hf.forward_seq, Mor.seq_assoc]

end Amount

end Wage

lemma Recipe.Good.pays [GeneralizedBooleanAlgebra Z] {s : Station I}
    [LengthComplete (bowl s.U p).C]
    {r : Recipe s.U p Z} {wide vol fee} (h : Recipe.Good s r wide fee)
    (av : Availability s.U p) (worthy : Worthy s p vol) :
    Wage.Pays s (r.wage wide) (Recipe.rates vol fee) where
  amount := by
    intro x b a y m c pose sw
    have rev := h.earns pose.1 sw
    refine ⟨rev, ?_, ?_⟩
    · change (len _).sb (⊤ : Sb (meal s.U p a)) = c * vol x
      simpa using worthy.price sw
    · exact fun Ω => (Recipe.total_assembly av rev Ω).attains
  sends pose sw pose' sw' le aev f :=
    ⟨h.sends pose.1 sw pose'.1 sw' le aev f, le_top⟩

end LatticeModifications.Cuisine
end OAI.NumberTheory.Langlands
