module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Bars
public import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.ScalarNaturality
public import OAI.NumberTheory.Langlands.LengthPieces

/-!
# Assembling the action

Having constructed the action on scalar labels, extend to finite
p-groups using cyclic coordinates. Scalar-label arrows into
the assembled cell jointly test maps out. Profile inequalities
can be tested both by arrows into the cell and by arrows out.
-/

open OAI.NumberTheory.Langlands.WeightMonodromy

attribute [local instance] MT.Bank.Radial.control MT.Bank.Radial.split

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.WChip.Assembly

open ArithmeticGeometry.Langlands

open EN WeightMonodromy.MT Analysis.Langlands.Square Arrows.Scene.Windows MeasureTheory
open scoped Ac

variable [Env] {B : Bank} [B.Radial] {p : ℕ} [Fact p.Prime] {m : Mode}
variable (O : Optic B p m) [O.Radial]
variable (T : Type) [Finite T] [AddCommGroup T] [PPow p T]
variable {U : Type} [Finite U] [AddCommGroup U] [PPow p U] {l : ℕ}

local notation "S" => B.geo.socket
local notation "E" => B.geo.socket.W.eval

section Action

variable (s : ℝ)

private def act (x : AinfC p) : Mor ((S).cell T) ((S).cell T) :=
  let b := bars p T
  ∑ i, (S).castMap (b.incl i) ≫ₐ zring O s (b.power i) x ≫ₐ (S).castMap (b.proj i)

private theorem act_gen (a : T →+ Z p l) (x : AinfC p) :
    (S).castMap a ≫ₐ act O T s x = zring O s l x ≫ₐ (S).castMap a := by
  let b := bars p T
  rw [← Mor.seq_aid (zring O s l x ≫ₐ (S).castMap a), ← b.total_castMap (S)]
  simp only [Mor.seq_sum, act]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Mor.seq_assoc, ← (S).castMap_comp, ← Mor.seq_assoc,
    ← zring_natural O, (S).castMap_comp]
  simp only [b, Mor.seq_assoc]

public def op : AinfC p →+* Mor ((S).cell T) ((S).cell T) where
  toFun := act O T s
  map_one' := (bars p T).ext_cast _ fun _ => by
    rw [act_gen, map_one]; simp [Mor.one_def]
  map_zero' := (bars p T).ext_cast _ fun _ => by
    rw [act_gen, map_zero]; simp
  map_add' x y := (bars p T).ext_cast _ fun _ => by
    rw [act_gen, Mor.seq_add, act_gen, act_gen, map_add, Mor.add_seq]
  map_mul' x y := (bars p T).ext_cast _ fun _ => by
    rw [act_gen, map_mul, Mor.mul_def, Mor.mul_def, ← Mor.seq_assoc ((S).castMap _),
      act_gen, Mor.seq_assoc, Mor.seq_assoc, act_gen]

variable {T}

public theorem op_gen (a : T →+ Z p l) (x : AinfC p) :
    (S).castMap a ≫ₐ op O T s x = zring O s l x ≫ₐ (S).castMap a :=
  act_gen ..

public theorem op_natural (a : T →+ U) (x : AinfC p) :
    op O U s x ≫ₐ (S).castMap a = (S).castMap a ≫ₐ op O T s x := by
  refine (bars p U).ext_cast _ fun _ => ?_
  rw [← Mor.seq_assoc, op_gen, Mor.seq_assoc, ← Mor.seq_assoc ((S).castMap _),
    ← (S).castMap_comp, op_gen]

public theorem op_z (l : ℕ) (x : AinfC p) : op O (Z p l) s x = zring O s l x := by
  simpa only [(S).castMap_id, Mor.aid_seq, Mor.seq_aid] using op_gen O s (.id (Z p l)) x

public theorem op_gen_eval (a : T →+ Z p l) (x : AinfC p) (h : ℝ) :
    (S).castAt h a ≫ₐ (E h).map (op O T s x) = zact O s l h x ≫ₐ (S).castAt h a := by
  rw [Socket.castAt, ← AF.map_seq, op_gen, AF.map_seq, eval_zring]

end Action

public section

def sub (h : ℝ) (f : Image) : Sb (E h ((S).cell T)) :=
  let b := bars p T
  Finset.univ.sup fun i => ((S).castAt h (b.proj i)).push (zval O (b.power i) h f)

variable {T} {s h : ℝ} {f : Image}

theorem sub_out (hf : Valid p s h f) (a : Z p l →+ T) :
    ((S).castAt h a).push (sub O T h f) ≤ zval O l h f := by
  rw [Mor.push_le_iff]
  refine Finset.sup_le fun i _ => ?_
  rw [← Mor.push_le_iff, ← Mor.seq_push, ← (S).castAt_comp]
  exact zval_natural O _ hf

omit [O.Radial] in
theorem le_sub {P}
    (test : ∀ (k : ℕ) (a : Z p k →+ T), ((S).castAt h a).push P ≤ zval O k h f) :
    P ≤ sub O T h f := by
  let b := bars p T
  rw [← Mor.aid_push P, ← b.total_castAt (S)]
  refine Mor.push_sum_le_of fun i hi => ?_
  rw [Mor.seq_push]
  exact le_trans (Mor.push_mono _ (test _ _))
    (Finset.le_sup (f := fun i => ((S).castAt h (b.proj i)).push (zval O (b.power i) h f)) hi)

theorem sub_in (hf : Valid p s h f) (a : T →+ Z p l) :
    ((S).castAt h a).push (zval O l h f) ≤ sub O T h f := by
  refine le_sub O fun k b => ?_
  rw [← Mor.seq_push, ← (S).castAt_comp]
  exact zval_natural O _ hf

omit [O.Radial] in
theorem sub_le {P}
    (test : ∀ (k : ℕ) (a : T →+ Z p k), ((S).castAt h a).push (zval O k h f) ≤ P) :
    sub O T h f ≤ P :=
  Finset.sup_le fun _ _ => test _ _

theorem sub_z (l : ℕ) (hf : Valid p s h f) : sub O (Z p l) h f = zval O l h f := by
  have hi := sub_in O hf (.id (Z p l))
  have ho := sub_out O hf (.id (Z p l))
  rw [(S).castAt_id, Mor.aid_push] at hi ho
  exact le_antisymm ho hi

theorem sub_natural (a : T →+ U) (hf : Valid p s h f) :
    ((S).castAt h a).push (sub O U h f) ≤ sub O T h f := by
  refine le_sub O fun k b => ?_
  rw [← Mor.seq_push, ← (S).castAt_comp]
  exact sub_out O hf _

variable (T) {g : Image}

theorem sub_zero (h : ℝ) : sub O T h 0 = ⊥ := by
  refine bot_unique (sub_le O fun k a => ?_)
  rw [zval_zero, Mor.push_bot]

theorem sub_flat (s h) : sub O T h (flat p s h) = ⊤ := by
  refine top_unique (le_sub O fun k a => ?_)
  rw [zval_flat]
  exact le_top

theorem sub_mono (hf : Valid p s h f) (hg : Valid p s h g) (e : f ≤ᵐ[rays] g) :
    sub O T h f ≤ sub O T h g :=
  le_sub O fun k _ => le_trans (sub_out O hf _) (zval_mono O k hf hg e)

theorem sub_inf (hf : Valid p s h f) (hg : Valid p s h g) :
    sub O T h (f ⊓ g) = sub O T h f ⊓ sub O T h g := by
  apply le_antisymm
  · exact le_inf (sub_mono O T (hf.inf hg) hf (.of_forall fun _ => inf_le_left))
      (sub_mono O T (hf.inf hg) hg (.of_forall fun _ => inf_le_right))
  · refine le_sub O fun k a => ?_
    rw [zval_inf O k hf hg, Mor.push_le_iff, Mor.pull_inf]
    exact inf_le_inf (Mor.push_le_iff.mp (sub_out O hf a))
      (Mor.push_le_iff.mp (sub_out O hg a))

theorem sub_sup (hf : Valid p s h f) (hg : Valid p s h g) :
    sub O T h (f ⊔ g) = sub O T h f ⊔ sub O T h g := by
  apply le_antisymm
  · refine sub_le O fun k a => ?_
    rw [zval_sup O k hf hg, Mor.push_sup]
    exact sup_le_sup (sub_in O hf a) (sub_in O hg a)
  · exact sup_le (sub_mono O T hf (hf.sup hg) (.of_forall fun _ => le_sup_left))
      (sub_mono O T hg (hf.sup hg) (.of_forall fun _ => le_sup_right))

theorem len_sub (hf : Valid p s h f) :
    (len (S).W.D).sb (sub O T h f) = rate B.geo (.ofFinite T) / Real.log p * ∫ x, f x ∂rays := by
  let b := bars p T
  have hr : rate B.geo (.ofFinite T) = (∑ i, (b.power i : ℝ)) * Real.log p :=
    (B.physicalRad _).trans b.log_card
  rw [hr, mul_div_cancel_right₀ _ (log_prime_pos p).ne', Finset.sum_mul]
  refine (Length.sb_pieces _ _ _ (b.diag_castAt (S) h) (b.off_castAt (S) h) Finset.univ
    (fun i => zval O (b.power i) h f)).trans ?_
  exact Finset.sum_congr rfl fun _ _ => len_zval O _ hf

theorem drop_sub {b t} (st : Step h b t) (hf : Valid p s h f) :
    (S).W.drop h b t (sub O T h f) = sub O T b (peel t f) := by
  have hm := ((S).W.gc_drop_trim (X := ((S).wireFor T).row) st).monotone_l
  apply le_antisymm
  · refine le_sub O fun k a => ?_
    rw [← (S).W.drop_push st]
    exact le_trans (((S).W.gc_drop_trim st).monotone_l (sub_out O hf a)) (drop_zval O k st hf).le
  · refine sub_le O fun k a => ?_
    rw [← drop_zval O k st hf, ← (S).W.drop_push st]
    exact hm (sub_in O hf a)

theorem stable (hf : Valid p s h f) (x) :
    ((E h).map (op O T s x)).push (sub O T h f) ≤ sub O T h f := by
  rw [Mor.push_le_iff]
  refine sub_le O fun k a => ?_
  rw [← Mor.push_le_iff, ← Mor.seq_push, op_gen_eval, Mor.seq_push]
  exact (Mor.push_mono _ (stable_zact O k hf x)).trans (sub_in O hf a)

theorem teich (hf : Valid p s h f)
    (x : unitBall (Tilt p (Cp p))) {d} (hx : Depth p x d) :
    ((E h).map (op O T s (WittVector.teichmuller p x))).push (sub O T h f) =
      sub O T h (spend m p d f) := by
  have hv : Valid p s h (spend m p d f) := hf.spend (hx.deep_iff.mp (deep_zero_iff.mpr x.2))
  apply le_antisymm
  · rw [Mor.push_le_iff]
    refine sub_le O fun k a => ?_
    rw [← Mor.push_le_iff, ← Mor.seq_push, op_gen_eval, Mor.seq_push, teich_zact O k hf x hx]
    exact sub_in O hv a
  · refine sub_le O fun k a => ?_
    rw [← teich_zact O k hf x hx, ← Mor.seq_push, ← op_gen_eval, Mor.seq_push]
    exact Mor.push_mono _ (sub_in O hf a)

end

end OAI.NumberTheory.Langlands.WeightMonodromy.WChip.Assembly
