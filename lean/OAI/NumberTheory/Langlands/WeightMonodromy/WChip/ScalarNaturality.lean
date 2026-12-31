module

public import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.ScalarAct
import OAI.NumberTheory.Langlands.LengthPieces

/-!
# Naturality on scalar labels

The scalar action is natural in additive maps of scalar labels.
Profiles are preserved by these maps, with a precise pullback
along truncation (first proved on auxiliary profiles).
-/

open OAI.NumberTheory.Langlands.WeightMonodromy

attribute [local instance] MT.Bank.Radial.control MT.Bank.Radial.split

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.WChip

open EN WeightMonodromy.MT Analysis.Langlands.Square Filter
open scoped Ac

variable {p : ℕ} [Fact p.Prime] {k l : ℕ}

section

variable [Env] {B : Bank} [B.Radial] {m : Mode}
variable (O : Optic B p m) [O.Radial] {A : Sample p 1} {h : ℝ} {f : Image}

local notation "S" => B.geo.socket

public theorem shift_aux (q : k ≤ l) (hf : WFit m A l f) (ht : TopLE f (max 0 h)) :
    ((S).castAt h (Stack.shift q)).push (aux O A l h f) =
      aux O A k h (slide (-((l-k : ℕ) * Real.log p)) f) :=
  aux_push O _ (O.radial.stack_shift A q hf) hf ht

private theorem pull_trunc_aux' (q : k ≤ l) (hf : WFit m A l f) (ht : TopLE f (max 0 h)) :
    ((S).castAt h (Stack.trunc (Nat.sub_le l k)).toAddMonoidHom).pull (aux O A l h f) =
      aux O A (l-k) h f := by
  let r := Nat.sub_le l k
  have e := (S).cast_short h (Stack.shift (p := p) (R := A) q) (Stack.trunc r).toAddMonoidHom
    (Stack.shift_injective q) (Stack.trunc_surj r) fun _ => (Stack.mem_range_shift q _).symm
  have a := (len _).sb_partition e (aux O A l h f)
  rw [shift_aux O q hf ht, len_aux O (hf.shift q) (ht.slide _),
    integral_slide, len_aux O hf ht] at a
  symm
  refine (len_faithful _).sb_eq (Mor.push_le_iff.mp (trunc_aux O r hf ht)) ?_
  rw [len_aux O (hf.truncate r) ht, Nat.cast_sub q, sub_mul, sub_eq_iff_eq_add]
  exact a.symm

public theorem pull_trunc_aux (q : k ≤ l) (hf : WFit m A l f) (ht : TopLE f (max 0 h)) :
    ((S).castAt h (Stack.trunc q).toAddMonoidHom).pull (aux O A l h f) =
      aux O A k h f := by
  obtain ⟨d,hd,rfl⟩ : ∃ d, d ≤ l ∧ k = l-d := ⟨l-k, by omega, by omega⟩
  exact pull_trunc_aux' O hd hf ht

end

/-- Scalar truncation. -/
@[expose] public def reduce (p : ℕ) (q : k ≤ l) : Z p l →+* Z p k :=
  ZMod.castHom (pow_dvd_pow p q) _

public theorem ext_z {T : Type} [AddCommGroup T] {f g : Z p k →+ T}
    (h : f 1 = g 1) : f = g := by
  refine AddMonoidHom.ext fun x => ?_
  have e : x.val • (1 : Z p k) = x := by rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one]
  rw [← e, map_nsmul, map_nsmul, h]

public theorem reduce_surj (p : ℕ) [Fact p.Prime] (q : k ≤ l) : Function.Surjective (reduce p q) :=
  fun y => ⟨(y.val : ℕ), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

variable [Env] {B : Bank} [B.Radial] {m : Mode}
variable (O : Optic B p m) [O.Radial] {s h : ℝ}

local notation "S" => B.geo.socket

public theorem restrict_reduce (q : k ≤ l) (A : Sample p 1) :
    restrict B A k h ≫ₐ (S).castAt h (reduce p q).toAddMonoidHom =
      (S).castAt h (Stack.trunc q).toAddMonoidHom ≫ₐ restrict B A l h := by
  rw [restrict, restrict, ← (S).castAt_comp, ← (S).castAt_comp]
  have e : (scalar A k).comp (reduce p q) = (Stack.trunc q).comp (scalar A l) :=
    Subsingleton.elim ..
  exact congrArg (fun r => (S).castAt h (RingHom.toAddMonoidHom r)) e

public theorem pull_zval (q : k ≤ l) {f} (hf : Valid p s h f) :
    ((S).castAt h (reduce p q).toAddMonoidHom).pull (zval O l h f) =
      zval O k h f := by
  obtain ⟨j,hj⟩ := (hf.ready m l).exists
  have he : (restrict B (seed p) k h).Epic :=
    (S).cast_epic h _ (scalar_injective ..)
  apply he.pull_injective
  rw [← Mor.seq_pull, restrict_reduce, Mor.seq_pull,
    ← read_zval O hf hj (seed p), ← read_zval O hf (WFit.truncate hj q) (seed p),
    (monic_seed ..).pull_push, (monic_seed ..).pull_push,
    pull_trunc_aux O q hj (hf.shifted j)]

private theorem zact_reduce (s h : ℝ) (q : k ≤ l) (x) :
    zact O s k h x ≫ₐ (S).castAt h (reduce p q).toAddMonoidHom =
      (S).castAt h (reduce p q).toAddMonoidHom ≫ₐ zact O s l h x := by
  have hf := valid_flat p s h
  obtain ⟨j,hj⟩ := (hf.ready m l).exists
  have hk : On m p k j (flat p s h) := WFit.truncate hj q
  obtain ⟨A,b,hb⟩ := (entry_eventually l x j).exists
  exact Displays.intertwine (shows_flat O hk (hb.trunc q)) (shows_flat O hj hb)
    (read_flat O hk A) ((S).castAt h (Stack.trunc q).toAddMonoidHom) _
    (trunc_aux O q (hj.fit A) (hf.shifted j)) (restrict_reduce q A)
    ((S).cast_multiplier h (Stack.trunc q) b)

private theorem scalar_multiple {d} (q : k ≤ d) (r : l ≤ d) (a : Z p k →+ Z p l)
    (h : ℝ) :
    ∃ n : ℕ, (S).castAt h a ≫ₐ (S).castAt h (reduce p q).toAddMonoidHom =
      n • (S).castAt h (reduce p r).toAddMonoidHom := by
  let n := (a 1).val
  have e : a.comp (reduce p q).toAddMonoidHom = n • (reduce p r).toAddMonoidHom := by
    apply ext_z
    simp [n, nsmul_eq_mul]
  refine ⟨n, ?_⟩
  rw [← (S).castAt_comp, e, Socket.castAt, map_nsmul]
  exact map_nsmul (((S).W.eval h).mapHom _ _) _ _

public theorem zval_natural (a : Z p k →+ Z p l) {f} (hf : Valid p s h f) :
    ((S).castAt h a).push (zval O l h f) ≤ zval O k h f := by
  let q := le_max_left k l
  let r := le_max_right k l
  obtain ⟨n,e⟩ := scalar_multiple (B := B) q r a h
  rw [← pull_zval O q hf, ← Mor.push_le_iff, ← Mor.seq_push, e]
  apply (Mor.push_nsmul_le ..).trans
  exact Mor.push_le_iff.mpr (pull_zval O r hf).ge

private theorem zact_natural (s h : ℝ) (a : Z p k →+ Z p l) (x) :
    zact O s l h x ≫ₐ (S).castAt h a = (S).castAt h a ≫ₐ zact O s k h x := by
  let q := le_max_left k l
  let r := le_max_right k l
  have hm : ((S).castAt h (reduce p q).toAddMonoidHom).Monic :=
    (S).cast_monic h _ (reduce_surj p q)
  apply hm.cancel.mp
  obtain ⟨n,e⟩ := scalar_multiple (B := B) q r a h
  rw [Mor.seq_assoc, Mor.seq_assoc, zact_reduce O s h q, ← Mor.seq_assoc ((S).castAt h a), e]
  clear e
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, Mor.seq_add, Mor.add_seq, ih, zact_reduce O s h r]

public theorem zring_natural (s : ℝ) (a : Z p k →+ Z p l) (x) :
    zring O s l x ≫ₐ (S).castMap a = (S).castMap a ≫ₐ zring O s k x := by
  refine (S).W.mor_ext fun h => ?_
  rw [AF.map_seq, AF.map_seq, eval_zring, eval_zring]
  exact zact_natural O s h a x

end OAI.NumberTheory.Langlands.WeightMonodromy.WChip
