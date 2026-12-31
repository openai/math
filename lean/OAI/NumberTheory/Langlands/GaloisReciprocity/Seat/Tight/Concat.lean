module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Tight
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Two length inequalities

Applying peel-calculus rank to lattice expressions gives both:
* subadditivity in the opposite profile;
* super-additivity when adding two profiles at the same time as
concatenating specialization windows.

This replaces additivity in the asymptotic argument; it does not
require us to translate windows.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Tight

open ArithmeticIntersections Filter

variable {R : Arith} {K : Sky} {S : Seat R K} {p : Nat.Primes}
variable {P : S.Peeler} {C : R.Bundle} {e : S.P.Eval p}
variable (t : Tight P e C)

private lemma rel_sp (H a b) :
    P.LRel H e (t.sp a b) (t.sp a b) :=
  (t.h.calcL e).sp (t.peels H) _ _

include t in
private lemma rank {H a b} {x y : S.Footage C p a b} (r : P.LRel H e x y) {z : ℝ}
    (le : ∀ᶠ w in atTop,
      z ≤ e.elength (x (w+H.mass)) -
        e.elength (x (w+H.mass) ⊓ S.aper C (w+H.mass) p a b H) -
        e.elength (y w)) :
    z ≤ 0 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w,u,v⟩ := (le.and ((t.h.calcL e).rank r hε)).exists
  rw [zero_add]
  exact u.trans (sub_le_iff_le_add'.mpr v)

lemma subadd (H G a b) :
    t.k (H+G) a b ≤ t.k H a b + t.k G a b := by
  rw [← sub_nonpos, ← sub_sub]
  apply t.rank ((t.h.calcL e).inf (t.rel_sp H a b) (t.h.lrel_aper e H G))
  filter_upwards [eventually_gt_atTop (t.F.mass + G.mass)] with w hw
  have f : t.F.mass < w := (le_add_of_nonneg_right G.mass_nonneg).trans_lt hw
  have h : t.F.mass + H.mass < w + H.mass := by gcongr
  have g : t.F.mass + (H+G).mass < w + H.mass := by rw [Profile.mass_add]; linarith only [hw]
  simp only [Pi.inf_apply]
  rw [t.k_eq g, t.k_eq hw, ← t.k_eq h]
  exact sub_le_sub (sub_le_sub le_rfl (e.elength_mono (inf_le_inf inf_le_left le_rfl))) le_rfl

private noncomputable def U (S : Seat R K) (C : R.Bundle) (p : Nat.Primes)
    (a c : ℝ) (H : Profile K.G) : S.Footage C p a c :=
  fun w => S.aper C w p a c H

private noncomputable def M (S : Seat R K) (C : R.Bundle) (p : Nat.Primes)
    (a b c : ℝ) : S.Footage C p a c :=
  fun w => S.mark C w p a c (c-b)

variable [Arith.EvalRank] {a b c : ℝ} (i : a ≤ b) (j : b ≤ c)

omit [Arith.EvalRank] in
private lemma step_rel (H G a b c) :
    P.LRel H e
      ((t.sp a c ⊓ (U S C p a c H ⊔ M S C p a b c)) ⊔ U S C p a c (H+G))
      ((t.sp a c ⊓ M S C p a b c) ⊔ U S C p a c G) := by
  have r := t.h.calcL e
  refine r.sup (r.inf (t.rel_sp H a c) ?_) (t.h.lrel_aper e H G)
  conv_rhs => rw [← sup_idem (M S C p a b c)]
  exact r.sup (t.h.lrel_seed e H) (r.mark H C a c (c-b))

include i j in
private lemma source {v : ℝ} {H B : Profile K.G}
    (h : t.F.mass + H.mass < v) (g : t.F.mass + B.mass < v) :
    t.k H a b + Arith.width b c * t.r + Arith.width a c * (B.mass * C.rank)
      - t.k B a c ≤
    e.elength ((t.sp a c v ⊓ (U S C p a c H v ⊔ M S C p a b c v)) ⊔
      U S C p a c B v) := by
  rw [sub_le_iff_le_add, ← t.k_eq g, ← t.k_suffix i j h,
    ← t.h.len_aper (e:=e) ((le_add_of_nonneg_left t.F.mass_nonneg).trans g.le),
    ← e.elength_mod]
  exact add_le_add le_rfl (e.elength_mono (inf_le_inf inf_le_left le_rfl))

include i in
private lemma target {w : ℝ} {G : Profile K.G} (g : t.F.mass + G.mass < w) :
    e.elength ((t.sp a c w ⊓ M S C p a b c w) ⊔ U S C p a c G w) =
      Arith.width b c * t.r + Arith.width a c * (G.mass * C.rank) - t.k G b c := by
  rw [eq_sub_iff_add_eq, ← t.k_prefix i g, U, M, e.elength_mod,
    t.len_prefix i ((le_add_of_nonneg_right G.mass_nonneg).trans_lt g),
    t.h.len_aper ((le_add_of_nonneg_left t.F.mass_nonneg).trans g.le)]

include i j in
lemma concat (H G) :
    t.k H a b + t.k G b c ≤ t.k (H+G) a c := by
  rw [← sub_nonpos]
  apply t.rank (t.step_rel H G a b c)
  filter_upwards [eventually_gt_atTop (t.F.mass + G.mass)] with w hw
  have f : t.F.mass < w := (le_add_of_nonneg_right G.mass_nonneg).trans_lt hw
  have h : t.F.mass + H.mass < w + H.mass := by gcongr
  have g : t.F.mass + (H+G).mass < w + H.mass := by rw [Profile.mass_add]; linarith only [hw]
  simp only [Pi.inf_apply, Pi.sup_apply]
  rw [t.target i hw]
  refine le_trans ?_ (sub_le_sub (sub_le_sub (t.source i j h g)
    (e.elength_mono inf_le_right)) le_rfl)
  rw [t.h.len_aper ((le_add_of_nonneg_left t.F.mass_nonneg).trans h.le), Profile.mass_add]
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Tight
