module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Realize
import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.Assembly

/-!
# Construction of the Witt chip

Last ingredient: exactness for general label maps. Surjective
labels are tested by lifting scalar arrows after truncation;
injective labels then follow by lengths.
-/

open OAI.NumberTheory.Langlands.WeightMonodromy

attribute [local instance] MT.Bank.Radial.control MT.Bank.Radial.split

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.WChip

open EN WeightMonodromy.MT
open scoped Ac

variable [Env] {B : Bank} [B.Radial] {p : ℕ} [Fact p.Prime] {m : Mode}
variable (O : Optic B p m) [O.Radial]

local notation "S" => B.geo.socket

namespace Assembly

variable {T U : Type} [AddCommGroup T] [AddCommGroup U]
variable {s h : ℝ} {f : Image}

omit [Env] in
private theorem lift_after_reduce [hT : PPow p T]
    (a : T →+ U) (ha : Function.Surjective a) {k} (b : Z p k →+ U) :
    ∃ (l : ℕ) (q : k ≤ l) (c : Z p l →+ T), a.comp c = b.comp (reduce p q).toAddMonoidHom := by
  obtain ⟨t, ht⟩ := ha (b 1)
  obtain ⟨n, hn⟩ := hT.bound
  let z : ℤ →+ T := ⟨⟨fun r => r • t, zero_smul ..⟩, fun _ _ => add_smul ..⟩
  have hz : z (p^(k+n) : ℕ) = 0 := by
    change ((p^(k+n) : ℕ) : ℤ) • t = 0
    rw [natCast_zsmul, pow_add, mul_smul, hn, smul_zero]
  refine ⟨k+n, Nat.le_add_right .., ZMod.lift _ ⟨z,hz⟩, ext_z ?_⟩
  rw [AddMonoidHom.comp_apply, ← Int.cast_one, ZMod.lift_coe]
  simp [z, ht]

variable [Finite T] [Finite U] [PPow p T] [PPow p U]

private theorem pull (a : T →+ U) (ha : Function.Surjective a) (hf : Valid p s h f) :
    ((S).castAt h a).pull (sub O T h f) = sub O U h f := by
  refine le_antisymm (le_sub O fun k b => ?_) (Mor.push_le_iff.mp (sub_natural O a hf))
  obtain ⟨l,q,c,e⟩ := lift_after_reduce a ha b
  rw [← pull_zval O q hf, ← Mor.push_le_iff, ← Mor.seq_push,
    ← (S).castAt_comp, ← e, (S).castAt_comp, Mor.seq_push]
  exact le_trans (Mor.push_mono _ (Mor.push_le_iff.mpr le_rfl)) (sub_out O hf c)

private theorem push (a : T →+ U) (ha : Function.Injective a) (hf : Valid p s h f) :
    ((S).castAt h a).push (sub O U h f) = sub O T h f := by
  let q : U →+ U ⧸ a.range := QuotientAddGroup.mk' a.range
  have hq : Function.Surjective q := QuotientAddGroup.mk'_surjective _
  have := PPow.of_surjective (p := p) q hq
  have short (h : ℝ) := (S).cast_short h a q ha hq fun _ => QuotientAddGroup.eq_zero_iff _
  have rate_add := (len _).add (short 1)
  simp only [(S).len_cell, max_eq_right zero_le_one, one_mul] at rate_add
  have e := (len _).sb_partition (short h) (sub O U h f)
  rw [pull O q hq hf, len_sub O _ hf, len_sub O _ hf, rate_add, add_div, add_mul] at e
  exact (len_faithful _).sb_eq (sub_natural O a hf)
    ((add_left_cancel e).trans (len_sub O T hf).symm)

end Assembly

open Assembly

private def make (s : ℝ) : WChip B.geo p m s where
  act T _ _ _ := op O T s
  val T _ _ _ := sub O T
  act_natural a z := op_natural O s a z
  val_zero T _ _ _ := sub_zero O T
  val_flat T _ _ _ := sub_flat O T s
  val_mono T _ _ _ := sub_mono O T
  val_inf T _ _ _ := sub_inf O T
  val_sup T _ _ _ := sub_sup O T
  len_val T _ _ _ := len_sub O T
  drop_val T _ _ _ := drop_sub O T
  stable T _ _ _ := Assembly.stable O T
  teich T _ _ _ := Assembly.teich O T
  push_val_le a := sub_natural O a
  push_val a ha := Assembly.push O a ha
  pull_val a ha := Assembly.pull O a ha

private theorem realizes_make (s : ℝ) : (make O s).Realizes O where
  push A l j _ _ hf fit := (read_zval O hf (hf.on fit) A).trans (sub_z O l hf).symm
  monic A l j _ _ hf fit := monic_restrict_aux O A (hf.on fit) (hf.shifted j)
  act A l j {h} _ hf fit x b hb := by
    rw [actAt_apply,
      show (make O s).act (Z p l) x = zring O s l x from op_z O s l x,
      eval_zring]
    exact Displays.iff_incl.mp (shows_zact O hf (hf.on fit) hb)

end OAI.NumberTheory.Langlands.WeightMonodromy.WChip

namespace OAI.NumberTheory.Langlands.WeightMonodromy.WChip

/-- Closed chip theorem. -/
public theorem construction : Theorem where
  exists_realizing O _ s := ⟨make O s, realizes_make O s⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.WChip
