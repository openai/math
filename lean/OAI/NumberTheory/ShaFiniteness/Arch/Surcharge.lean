module

public import OAI.NumberTheory.ShaFiniteness.Arch.Mold
public import OAI.NumberTheory.ShaFiniteness.Direct.Cost

/-!
# Temporary height for offsets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Tape

open OAI.NumberTheory.RankCircuits NSA OAI.NumberTheory.HeckeWeil.AR Stage Obj

variable {D : Script} {S : Square D} (t : Tape S)
    {ι : Type} [Fintype ι] (b : D.S ⟶ᵢ fixed ι) (r : ℝ)

def surcharge (w : ℝ) (a : ι → ℝ) (X : t.Cut) :=
  r * len X - len (t.sat X w ⊓ S.mold b w a)

variable [t.Valid]

lemma surcharge_bot (w a) : t.surcharge b r w a ⊥ = 0 := by
  simp [surcharge, t.sat_bot]

lemma surcharge_separates (w a) :
    (t.blocks b).Separates {X | t.Small X} (t.surcharge b r w a) where
  base := t.basis_small
  block_mem i := (t.cheap_block b i).small
  bot := t.surcharge_bot ..
  submod X _ Y _ := by
    let A := S.mold b w a
    have e := len_val (t.sat X w ⊓ A) (t.sat Y w ⊓ A)
    rw [inf_inf_inf_comm, inf_idem, ← Pi.inf_apply, ← t.sat_inf] at e
    have h : t.sat X w ⊓ A ⊔ t.sat Y w ⊓ A ≤ t.sat (X ⊔ Y) w ⊓ A :=
      sup_le (inf_le_inf_right _ (t.sat_mono le_sup_left _))
        (inf_le_inf_right _ (t.sat_mono le_sup_right _))
    unfold surcharge
    linarith only [e, len_mono h, congrArg (r * ·) (len_val X Y)]
  sum_le_top := by
    have sp : (S.blocks b w).Split (S.mold b w a) := Blocks.split_glue ..
    simp_rw [surcharge, t.sat_block]
    rw [Finset.sum_sub_distrib, ← sp.len_eq, ← Finset.mul_sum, (t.blocks b).mass,
      t.sat_top, Pi.top_apply, top_inf_eq]
    exact le_rfl

lemma ht_separates : (t.blocks b).Separates {X | t.Small X} t.ht where
  base := t.basis_small
  block_mem i := (t.cheap_block b i).small
  bot := t.ht_bot
  submod _ h _ k := t.ht_submodular h k
  sum_le_top := by simp [(t.cheap_block b _).ht]

variable {v w : ℝ} {a c : ι → ℝ} {X : t.Cut}

lemma surcharge_block {i} (h : X ≤ (t.blocks b).block i) (hw : a i ≤ w) :
    t.surcharge b r w a X = r * len X - len (t.sat X (a i)) := by
  have e := t.sat_mono h w
  rw [t.sat_block] at e
  have p := t.prefixClosed_sat X hw
  rw [surcharge]
  nth_rw 1 [← inf_eq_left.mpr e]
  rw [inf_assoc, Square.mold, Blocks.block_inf_glue, ← inf_assoc, inf_eq_left.mpr e,
    inf_comm, ← Hom.map_comap, p, Hom.len_map_of_injective (S.send_one_inj hw)]

lemma surcharge_map {f : D.R} (hg : f.Good D.n) (hi : Function.Injective (t.act f))
    (ha : ∀ i, a i ≤ v) (hc : ∀ i, c i ≤ w)
    (hw : v + f.cost D.n ≤ w)
    (hf : ∀ i j, let y := Op.block b i * f * Op.block b j
                 y ≠ 0 → a j + y.cost D.n ≤ c i) (X : t.Cut) :
    t.surcharge b r w c ((t.act f).map X) ≤ t.surcharge b r v a X := by
  rw [surcharge, surcharge, Hom.len_map_of_injective hi, sub_le_sub_iff_left,
    ← Hom.len_map_of_injective (t.send_inj hg hi hw),
    Hom.map_inf_of_injective (t.send_inj hg hi hw)]
  exact len_mono (inf_le_inf (t.map_sat_le hg hw le_rfl) (S.send_mold b hg ha hc hw hf))

lemma surcharge_diff (hc : ∀ i, c i ≤ v) (hw : v ≤ w) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : t.Small X) (sx : (t.blocks b).Split X) :
    t.surcharge b r v (fun i => c i - δ) X ≤ t.surcharge b r w c X + δ := by
  suffices t.surcharge b r v (fun i => c i - δ) X ≤ t.surcharge b r w c X + δ * len X from
    this.trans (by gcongr; exact mul_le_of_le_one_right hδ (t.len_le_one X))
  rw [(t.surcharge_separates ..).eq_sum hx sx,
    (t.surcharge_separates b r w c).eq_sum hx sx, sx.len_eq, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [t.surcharge_block b r inf_le_left ((sub_le_self _ hδ).trans (hc i)),
    t.surcharge_block b r inf_le_left ((hc i).trans hw)]
  have h := t.len_sec_le [] ((t.cheap_block b i).small.inf hx) (sub_le_self (c i) hδ)
  rw [t.sec_nil, sub_sub_cancel] at h
  linarith only [h]

end OAI.NumberTheory.ShaFiniteness.Tape
