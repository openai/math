module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Grades of slots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

namespace Slots

variable {R : Arith} {G : Type} [TopologicalSpace G] [MeasurableSpace G]
  {u v w : ℝ} {a b c a' b' a'' b'' : Profile G}

variable (S : Slots R G)

theorem inc_monic (w a b) : (S.inc w a b).Monic :=
  Sb.incl_monic _

theorem inc_exact (w a b) : ExactA (S.inc w a b) (S.res w b a) :=
  Mor.exact_ker _

theorem inc_res (w a b) : S.inc w a b ≫ₐ S.res w b a = 0 :=
  (S.inc_exact w a b).seq_eq_zero

theorem induce_inc {X : R.C} (f : Mor X (S.slot w b).obj) (hf : f ≫ₐ S.res w b a = 0) :
    S.induce w a b f ≫ₐ S.inc w a b = f := by
  have h : ∃ g, g ≫ₐ S.inc w a b = f :=
    ⟨_, (S.inc_exact w a b).lift_seq (S.inc_monic ..) f hf⟩
  rw [induce, dite_eq_left h]
  exact h.choose_spec

variable {S}

theorem GOK.refl (ha : S.OK w a) : S.GOK w a a := ⟨ha, ha, le_rfl⟩

theorem GOK.trans (ha : S.GOK w a b) (hb : S.GOK w b c) : S.GOK w a c :=
  ⟨ha.left, hb.right, ha.le.trans hb.le⟩

variable [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
  {p q : Nat.Primes}

namespace Valid

variable (V : S.Valid)
include V

theorem gmono (h : S.GOK u a b) (l : u ≤ w) : S.GOK w a b :=
  ⟨V.mono h.left l, V.mono h.right l, h.le⟩

theorem gzero (h : S.OK w a) : S.GOK w 0 a :=
  ⟨V.zero w, h, a.nonneg⟩

theorem inc_short (h : S.GOK w a b) : ShortExactA (S.inc w a b) (S.res w b a) :=
  ⟨S.inc_monic .., S.inc_exact w a b, V.res_epic h⟩

theorem gres_inc (h : S.GOK w a b) (k : S.GOK w a' b') (x : a' ≤ a) (y : b' ≤ b) :
    S.gres w a b a' b' ≫ₐ S.inc w a' b' = S.inc w a b ≫ₐ S.res w b b' := by
  refine S.induce_inc _ ?_
  rw [Mor.seq_assoc, V.res_trans k ⟨k.right,h.right,y⟩,
    ← V.res_trans ⟨k.left,h.left,x⟩ h, ← Mor.seq_assoc, inc_res, Mor.zero_seq]

theorem gres_self (h : S.GOK w a b) : S.gres w a b a b = aid _ := by
  apply (S.inc_monic w a b).cancel.mp
  rw [V.gres_inc h h le_rfl le_rfl, V.res_self h.right, Mor.aid_seq, Mor.seq_aid]

theorem gres_trans (h : S.GOK w a b) (k : S.GOK w a' b') (m : S.GOK w a'' b'')
    (x : a' ≤ a) (y : b' ≤ b) (x' : a'' ≤ a') (y' : b'' ≤ b') :
    S.gres w a b a' b' ≫ₐ S.gres w a' b' a'' b'' = S.gres w a b a'' b'' := by
  apply (S.inc_monic w a'' b'').cancel.mp
  rw [Mor.seq_assoc, V.gres_inc k m x' y', ← Mor.seq_assoc, V.gres_inc h k x y,
    V.gres_inc h m (x'.trans x) (y'.trans y), Mor.seq_assoc,
    V.res_trans ⟨m.right,k.right,y'⟩ ⟨k.right,h.right,y⟩]

theorem grad_inc (hp : p ∈ S.uses) (h : S.GOK u a b) (l : u ≤ w) :
    S.grad p u w a b ≫ₐ S.inc w a b = S.inc u a b ≫ₐ S.rad p u w b := by
  refine S.induce_inc _ ?_
  rw [Mor.seq_assoc, V.rad_res hp h l, ← Mor.seq_assoc, inc_res, Mor.zero_seq]

theorem grad_self (hp : p ∈ S.uses) (h : S.GOK u a b) : S.grad p u u a b = aid _ := by
  apply (S.inc_monic u a b).cancel.mp
  rw [V.grad_inc hp h le_rfl, V.rad_self hp h.right, Mor.aid_seq, Mor.seq_aid]

private theorem grad_grad_inc (hp : p ∈ S.uses) (hq : q ∈ S.uses) (h : S.GOK u a b)
    (l : u ≤ v) (m : v ≤ w) :
    (S.grad p u v a b ≫ₐ S.grad q v w a b) ≫ₐ S.inc w a b =
      S.inc u a b ≫ₐ S.rad p u v b ≫ₐ S.rad q v w b := by
  rw [Mor.seq_assoc, V.grad_inc hq (V.gmono h l) m, ← Mor.seq_assoc, V.grad_inc hp h l,
    Mor.seq_assoc]

theorem grad_trans (hp : p ∈ S.uses) (h : S.GOK u a b) (l : u ≤ v) (m : v ≤ w) :
    S.grad p u v a b ≫ₐ S.grad p v w a b = S.grad p u w a b := by
  apply (S.inc_monic w a b).cancel.mp
  rw [V.grad_grad_inc hp hp h l m, V.rad_trans hp h.right l m, V.grad_inc hp h (l.trans m)]

theorem grad_comm {v' : ℝ} (hp : p ∈ S.uses) (hq : q ∈ S.uses) (h : S.GOK u a b)
    (l : u ≤ v) (m : u ≤ v') (e : v - u = w - v') :
    S.grad p u v a b ≫ₐ S.grad q v w a b = S.grad q u v' a b ≫ₐ S.grad p v' w a b := by
  apply (S.inc_monic w a b).cancel.mp
  rw [V.grad_grad_inc hp hq h l (by linarith), V.grad_grad_inc hq hp h m (by linarith),
    V.rad_comm hp hq h.right l m e]

theorem grad_monic (hp : p ∈ S.uses) (h : S.GOK u a b) (l : u ≤ w) :
    (S.grad p u w a b).Monic := by
  apply Mor.Monic.of_seq (g := S.inc w a b)
  rw [V.grad_inc hp h l]
  exact (S.inc_monic u a b).seq (V.rad_monic hp h.right l)

theorem grad_gres (hp : p ∈ S.uses) (h : S.GOK u a b) (k : S.GOK u a' b')
    (x : a' ≤ a) (y : b' ≤ b) (l : u ≤ w) :
    S.grad p u w a b ≫ₐ S.gres w a b a' b' = S.gres u a b a' b' ≫ₐ S.grad p u w a' b' := by
  apply (S.inc_monic w a' b').cancel.mp
  rw [Mor.seq_assoc, V.gres_inc (V.gmono h l) (V.gmono k l) x y, ← Mor.seq_assoc,
    V.grad_inc hp h l, Mor.seq_assoc, V.rad_res hp ⟨k.right,h.right,y⟩ l]
  symm
  rw [Mor.seq_assoc, V.grad_inc hp k l, ← Mor.seq_assoc, V.gres_inc h k x y, Mor.seq_assoc]

theorem rk_slot (h : S.OK w a) : R.rk (S.slot w a).obj = S.mult * a.mass :=
  (R.rank_iso (S.slot w a).iso).trans (V.rank h)

theorem rk_grade (h : S.GOK w a b) :
    R.rk (S.grade w a b).obj = S.mult * (b.mass - a.mass) := by
  rw [mul_sub, ← V.rk_slot h.left, ← V.rk_slot h.right]
  exact eq_sub_of_add_eq (R.rk_exact (V.inc_short h)).symm

theorem rank_grade (h : S.GOK w a b) :
    (S.grade w a b).rank = S.mult * (b.mass - a.mass) := V.rk_grade h

theorem deg_grade (h : S.GOK w a b) :
    (S.grade w a b).deg = (S.slot w b).deg - (S.slot w a).deg :=
  eq_sub_of_add_eq (R.deg_exact (V.inc_short h)).symm

theorem deg_grade_sub (h : S.GOK u a b) (l : u ≤ w) :
    (S.grade w a b).deg - (S.grade u a b).deg =
      S.mult * (w - u) * (b.moment - a.moment) := by
  rw [V.deg_grade (V.gmono h l), V.deg_grade h]
  linarith only [V.deg h.right l, V.deg h.left l]

theorem zero_slot (w) : IsZeroA (S.slot w 0).obj := by
  rw [← R.rk_eq_zero_bundle, V.rk_slot (V.zero w), Profile.mass_zero, mul_zero]

theorem inc_zero_isIso (w b) : (S.inc w 0 b).IsIso :=
  (S.inc_monic w 0 b).isIso fun x => (S.inc_exact w 0 b x).mp ((V.zero_slot w).all_eq_zero _)

theorem gres_same (h : S.GOK w a b) (k : S.GOK w a' b) (x : a' ≤ a) :
    S.gres w a b a' b ≫ₐ S.inc w a' b = S.inc w a b := by
  rw [V.gres_inc h k x le_rfl, V.res_self h.right, Mor.seq_aid]

omit V in
private theorem triangle_aux {C : Ac} [Abel C] {X Y Z K L M : C}
    {p : Mor X Y} {q : Mor Y Z} {r : Mor X Z}
    {i : Mor K X} {j : Mor L X} {k : Mor M Y}
    {f : Mor K L} {g : Mor L M}
    (hi : ShortExactA i p) (hj : ShortExactA j r) (hk : ShortExactA k q)
    (hp : p ≫ₐ q = r) (hf : f ≫ₐ j = i) (hg : g ≫ₐ k = j ≫ₐ p) : ShortExactA f g where
  monic := Mor.Monic.of_seq (g := j) (by rw [hf]; exact hi.monic)
  exact x := by
    rw [← hk.monic.eq_zero, ← Mor.seq_apply, hg, Mor.seq_apply, hi.exact]
    apply exists_congr
    intro h
    rw [← hf, Mor.seq_apply]
    exact hj.monic.eq_iff
  epic z := by
    obtain ⟨x,hx⟩ := hi.epic (k z)
    have hz : r x = 0 := by rw [← hp, Mor.seq_apply, hx]; exact (hk.exact _).mpr ⟨_,rfl⟩
    obtain ⟨y,rfl⟩ := (hj.exact x).mp hz
    refine ⟨y,hk.monic ?_⟩
    rw [← Mor.seq_apply, hg, Mor.seq_apply, hx]

/-- Filtration of a grade. -/
theorem triangle (h : S.GOK w a b) (k : S.GOK w b c) :
    ShortExactA (S.gres w b c a c) (S.gres w a c a b) :=
  triangle_aux (V.inc_short k) (V.inc_short (h.trans k)) (V.inc_short h) (V.res_trans h k)
    (V.gres_same k (h.trans k) h.le)
    (V.gres_inc (h.trans k) h le_rfl k.le)

theorem gres_zero (h : S.GOK w a b) (k : S.GOK w a' b') (l : b' ≤ a) :
    S.gres w a b a' b' = 0 := by
  apply (S.inc_monic w a' b').cancel.mp
  rw [V.gres_inc h k (k.le.trans l) (l.trans h.le),
    ← V.res_trans ⟨k.right,h.left,l⟩ h, ← Mor.seq_assoc, inc_res, Mor.zero_seq, Mor.zero_seq]

end Valid
end Slots
end OAI.NumberTheory.Langlands.FundamentalCurve
