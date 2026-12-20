module

public import OAI.NumberTheory.ShaFiniteness.Tape.Section
public import OAI.NumberTheory.ShaFiniteness.Tape.Blocks

/-!
# Molded sections

The mold sets possibly different widths in the spectator blocks.
An operator respecting those width changes *blockwise*
maps mold into mold.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA OAI.NumberTheory.HeckeWeil.AR Stage Obj

variable {D : Script}

namespace Cabinet

lemma send_sum (C : Cabinet D) {ι : Type*} {v w : ℝ} (h : v ≤ w)
    (s : Finset ι) {F : ι → D.R} (hg : ∀ i ∈ s, (F i).Good D.n)
    (hw : ∀ i ∈ s, v + (F i).cost D.n ≤ w) :
    C.send (∑ i ∈ s, F i) v w = ∑ i ∈ s, C.send (F i) v w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using C.send_zero h
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hg hw
    rw [Finset.sum_insert hi, C.send_add hg.1 (Op.good_sum hg.2) hw.1,
      ih hg.2 hw.2, Finset.sum_insert hi]
    rw [add_comm, ← le_sub_iff_add_le]
    exact Op.cost_sum_le hg.2 (sub_nonneg.mpr h)
      (fun j hj => by linarith only [hw.2 _ hj])

lemma send_prefix (C : Cabinet D) {v v' w w' : ℝ} {f : D.R}
    (hv : v' ≤ v) (hw : w' ≤ w)
    (hg : f.Good D.n) (h : v + f.cost D.n ≤ w)
    (hf : f = 0 ∨ v' + f.cost D.n ≤ w') :
    (C.send f v w).map (C.send 1 v' v).range ≤ (C.send 1 w' w).range := by
  rcases hf with rfl|hf
  · rw [C.send_zero (by simpa using h)]
    simp
  rw [← Hom.map_top, ← Hom.comp_map, C.send_comp_one hg h hv, ← C.one_comp_send hg hw hf,
    Hom.comp_map]
  exact Hom.map_le_range ..

end Cabinet

variable {ι : Type}

lemma Script.wc_block (D : Script) (b : D.S ⟶ᵢ fixed ι) {v w} (h : v ≤ w) (i : ι) :
    v + (Op.block b i : D.R).cost D.n ≤ w := by
  simpa [Op.cost_block]

namespace Square

variable (S : Square D) (b : D.S ⟶ᵢ fixed ι)

lemma ortho (w : ℝ) : Ortho (fun i => S.send (Op.block b i) w w) := by
  have mul (i j : ι) :
      S.send (Op.block b i) w w * S.send (Op.block b j) w w =
      S.send (Op.block b i * Op.block b j) w w :=
    (S.send_mul (Op.good_block ..) (Op.good_block ..)
      (D.wc_block b le_rfl i) (D.wc_block b le_rfl j)).symm
  classical
  exact ⟨fun i => by rw [mul, Op.block_idem],
    fun hij => by rw [mul, Op.block_mul, ite_eq_right hij, S.send_zero le_rfl]⟩

variable [Fintype ι]

lemma sum_send_block (w : ℝ) : ∑ i, S.send (Op.block b i) w w = 1 := by
  rw [← S.send_sum le_rfl _ (fun _ _ => Op.good_block ..) (fun i _ => D.wc_block b le_rfl i),
    Op.sum_block, S.send_one_self]

def blocks (w : ℝ) := (S.ortho b w).blocks (S.sum_send_block b w)

def mold (w : ℝ) (a : ι → ℝ) :=
  (S.blocks b w).glue fun i => (S.send 1 (a i) w).range

lemma send_mold {f : D.R} (hg : f.Good D.n) {v w}
    {a c : ι → ℝ} (ha : ∀ i, a i ≤ v) (hc : ∀ i, c i ≤ w)
    (hw : v + f.cost D.n ≤ w)
    (hf : ∀ i j, let y := Op.block b i * f * Op.block b j
                 y ≠ 0 → a j + y.cost D.n ≤ c i) :
    (S.send f v w).map (S.mold b v a) ≤ S.mold b w c := by
  classical
  rw [mold, Blocks.glue, Hom.map_iSup]
  refine iSup_le fun j => Ortho.le_of_map_le (S.sum_send_block b w) fun i => ?_
  rw [mold, Blocks.glue]
  refine le_iSup_of_le i (le_inf (Hom.map_le_range ..) ?_)
  have gi := (Op.good_block b i _).mul hg
  have wi := D.wc_mul (Op.good_block ..) hg (D.wc_block b le_rfl i) hw
  rw [← Hom.comp_map, ← S.send_mul (Op.good_block ..) hg (D.wc_block b le_rfl i) hw]
  refine Hom.map_le.mpr fun x hx => ?_
  have hj := (S.ortho b v).apply_of_mem_block (S.sum_send_block b v) hx.1 j
  rw [ite_eq_left rfl] at hj
  rw [← hj, ← Hom.comp_apply, ← S.send_mul gi (Op.good_block ..) wi (D.wc_block b le_rfl j)]
  exact Hom.map_le.mp (S.send_prefix (ha j) (hc i) (gi.mul (Op.good_block ..))
    (D.wc_mul gi (Op.good_block ..) wi (D.wc_block b le_rfl j))
    (or_iff_not_imp_left.mpr (hf i j))) hx.2

end Square

namespace Tape

variable {S : Square D} (t : Tape S) [t.Valid]

lemma send_inj {f : D.R} (hg : f.Good D.n) (hi : Function.Injective (t.act f)) {v w}
    (hw : v + f.cost D.n ≤ w) :
    Function.Injective (S.send f v w) := by
  rw [← Hom.ker_eq_bot, Hom.ker]
  have e := t.sat_act hg hw ⊥
  rw [← Hom.ker, Hom.ker_eq_bot.mpr hi, t.sat_bot] at e
  exact e.symm

variable [Fintype ι] (b : D.S ⟶ᵢ fixed ι)

lemma cheap_block (i : ι) : t.Cheap ((t.blocks b).block i) := by
  rw [blocks_block, ← Hom.map_top]
  exact t.cheap_top.map (Op.good_block ..) (Op.cost_block ..).le

lemma sat_block (i : ι) (w : ℝ) :
    t.sat ((t.blocks b).block i) w = (S.blocks b w).block i := by
  have le (i : ι) :
      (S.blocks b w).block i ≤ t.sat ((t.blocks b).block i) w := by
    have h := t.map_sat_le (Op.good_block ..) (D.wc_block b (le_refl w) i)
      ((Hom.map_top _).le)
    rw [t.sat_top, Pi.top_apply, Hom.map_top] at h
    exact h
  symm
  rcases le_total w 0 with hw|hw
  · exact (S.bot_V hw _).trans (S.bot_V hw _).symm
  refine eq_of_len_eq (le i) ((Finset.sum_eq_sum_iff_of_le
    (fun j _ => len_mono (le j))).mp ?_ i (Finset.mem_univ _))
  simp_rw [t.len_sat_cheap (t.cheap_block b _) hw]
  rw [(S.blocks b w).mass, ← Finset.mul_sum, (t.blocks b).mass,
    t.total_cut, mul_one]
  exact S.V_vol_eq hw

end Tape
end OAI.NumberTheory.ShaFiniteness
