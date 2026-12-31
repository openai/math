module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Stride
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Options
import Mathlib.Tactic.Linarith

/-!
# Drift convexity estimate

Equation kernels in direct sums of tensored windows give rise to
call functions shifting across slabs up to an error controlled by
the rank lost. Hence the corrected potential is convex along the
slab including the exits.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

open ArithmeticIntersections Arith

variable {R : Arith} [Compatible R] {t : R.SlopeTilt}
    {T X Y Z : R.C}

namespace Scene

variable (g : Scene t T)

theorem k_pos : 0 < g.s.k := lt_of_lt_of_le zero_lt_one g.hk

theorem r_nonneg w : 0 ≤ g.r w := (g.rank 0 (.mid w)) ▸ R.rk_nonneg _

theorem v_nonneg w : 0 ≤ g.v w :=
  mul_nonneg g.pos.le (mul_nonneg g.k_pos.le (g.r_nonneg _))

def loss (z y : Site) := g.r z.w - g.r y.w

/-- Expense permitted on a discarded kernel or cokernel, at strike s. -/
def allowance (c : ℝ) (z y : Site) (s : ℝ) :=
  c * ((g.s.k + max 0 (-s)) * g.loss z y)

end Scene

section
omit [Compatible R]

theorem ses_pre {f : Mor X Y} {p : Mor Y Z} (h : ShortExactA f p) (e : IsoA T X) :
    ShortExactA (e.hom ≫ₐ f) p := h.of_iso e.symm (.refl _) (.refl _) (by simp) (by simp)

theorem ses_mid {f : Mor X Y} {p : Mor Y Z} (h : ShortExactA f p) (e : IsoA T Y) :
    ShortExactA (f ≫ₐ e.inv) (e.hom ≫ₐ p) :=
  h.of_iso (.refl _) e.symm (.refl _) (by simp) (by simp)

theorem ses_bip {X' Y' Z' : R.C} {f : Mor X Y} {p : Mor Y Z} {f' : Mor X' Y'}
    {p' : Mor Y' Z'} (h : ShortExactA f p) (k : ShortExactA f' p') :
    ShortExactA (bip.map f f') (bip.map p p') :=
  ⟨bip.monic_map h.monic k.monic, bip.exact_map h.exact k.exact,
    bip.epic_map h.epic k.epic⟩

namespace Stride

variable {s : Stride R} {x : Mor X T} {y : Mor Y T} {a : Mor (s.B X) Y}

theorem Across.post (h : s.Across x y a) (f : Mor T Z) :
    s.Across (x ≫ₐ f) (y ≫ₐ f) a := by
  rw [Across,s.B.map_seq, ← h,Mor.seq_assoc,Mor.seq_assoc,Mor.seq_assoc,s.nat]

theorem Across.tensor (h : s.Across x y a) (Z : R.C) :
    s.Across (x ⊗ₐ aid Z) (y ⊗ₐ aid Z) ((s.slide X Z).hom ≫ₐ (a ⊗ₐ aid Z)) := by
  refine (s.slide T Z).hom_monic.cancel.mp ?_
  rw [s.slide_nat,Mor.seq_assoc,Mor.seq_assoc,Mor.seq_assoc,s.j_slide, ← tMap_seq,
    ← tMap_seq,Mor.aid_seq,Mor.aid_seq,h]

theorem j_bip (s : Stride R) (X Y : R.C) :
    s.j (bip X Y) ≫ₐ (s.B.bipIso X Y).hom = bip.map (s.j X) (s.j Y) := by
  apply bip.ext_in
  · simp [s.nat]
  · simp [s.nat]

theorem Across.bip {T' X' Y' : R.C} {x' : Mor X' T'} {y' : Mor Y' T'}
    {a' : Mor (s.B X') Y'}
    (h : s.Across x y a) (k : s.Across x' y' a') :
    s.Across (bip.map x x') (bip.map y y')
      ((s.B.bipIso X X').hom ≫ₐ bip.map a a') := by
  refine (s.B.bipIso T T').hom_monic.cancel.mp ?_
  rw [s.B.bipIso_natural,Mor.seq_assoc,Mor.seq_assoc,Mor.seq_assoc,s.j_bip,
    bip.map_seq_map,bip.map_seq_map,h,k]

theorem iso_tensor (h : (s.j X).IsIso) (Y : R.C) : (s.j (X ⊗ₒ Y)).IsIso := by
  rw [← Mor.seq_aid (s.j _), ← (s.slide X Y).hom_inv, ← Mor.seq_assoc,s.j_slide]
  exact ((tRight Y).map_isIso h).seq (s.slide X Y).inv_isIso

theorem iso_move (h : (s.j X).IsIso) (e : IsoA X Y) : (s.j Y).IsIso := by
  rw [← e.inv_hom_seq (s.j Y), ← s.nat]
  exact e.inv_isIso.seq (h.seq (s.B.iso e).hom_isIso)

end Stride
end

namespace Scene

variable (g : Scene t T)

abbrev base (n : ℕ) z := t.window (g.pin n z)

abbrev map (n : ℕ) z := t.out (g.pin n z)

theorem plus_step (n : ℕ) (z) :
    ∃ a, g.s.Across (g.map n z) (g.map n z.plus) a ∧
      ∃ (K : R.C) (i : Mor K _), ShortExactA i a ∧ g.s.Band K ∧
        R.rk K = g.loss z z.plus := by
  obtain ⟨a,e,h,b⟩ := g.rise n z
  have sh : ShortExactA a.ker.incl a :=
    ⟨a.ker.incl_monic,a.exact_ker,h⟩
  refine ⟨a,e,_,_,sh,b,?_⟩
  have l := R.rk_exact sh
  rw [g.s.rk,g.rank,g.rank] at l
  unfold loss
  linarith only [l]

theorem plus_le (z : Site) : g.r z.plus.w ≤ g.r z.w := by
  obtain ⟨_,_,K,_,_,_,h⟩ := g.plus_step 0 z
  exact sub_nonneg.mp ((R.rk_nonneg K).trans_eq h)

theorem minus_step (n : ℕ) (z) :
    ∃ a, g.s.Across (g.map n z.minus) (g.map n z) a ∧
      ∃ (K : R.C) (i : Mor _ K), ShortExactA a i ∧ g.s.Band K ∧
        R.rk K = g.loss z z.minus := by
  obtain ⟨a,e,h,b⟩ := g.fall n z
  have sh : ShortExactA a a.range.proj :=
    ⟨h,a.exact_range,a.range.proj_epic⟩
  refine ⟨a,e,_,_,sh,b,?_⟩
  have l := R.rk_exact sh
  rw [g.s.rk,g.rank,g.rank] at l
  unfold loss
  linarith only [l]

theorem minus_le (z : Site) : g.r z.minus.w ≤ g.r z.w := by
  obtain ⟨_,_,K,_,_,_,h⟩ := g.minus_step 0 z
  exact sub_nonneg.mp ((R.rk_nonneg K).trans_eq h)


structure Drifts {M : Site → R.C} (c : ℝ) (x : ∀ z, Mor (M z) X) : Prop where
  plus z :
    ∃ a, g.s.Across (x z) (x z.plus) a ∧
      ∃ (K : R.C) (i : Mor K _), ShortExactA i a ∧
        ∀ s, R.call s K ≤ g.allowance c z z.plus s
  minus z :
    ∃ a, g.s.Across (x z.minus) (x z) a ∧
      ∃ (K : R.C) (i : Mor _ K), ShortExactA a i ∧
        ∀ s, R.call s K ≤ g.allowance c z z.minus s

variable {g} {c d : ℝ} {M N : Site → R.C} {x : ∀ z, Mor (M z) X} {y : ∀ z, Mor (N z) Y}

theorem Drifts.post (h : g.Drifts c x) (f : Mor X Y) :
    g.Drifts c (fun z => x z ≫ₐ f) where
  plus z := by
    obtain ⟨a,e,k⟩ := h.plus z
    exact ⟨a,e.post f,k⟩
  minus z := by
    obtain ⟨a,e,k⟩ := h.minus z
    exact ⟨a,e.post f,k⟩

theorem Drifts.bip (h : g.Drifts c x) (k : g.Drifts d y) :
    g.Drifts (c+d) (fun z => bip.map (x z) (y z)) where
  plus z := by
    obtain ⟨_,a,_,_,u,p⟩ := h.plus z
    obtain ⟨_,b,_,_,v,q⟩ := k.plus z
    refine ⟨_,a.bip b,_,_,ses_mid (ses_bip u v) _,fun s => ?_⟩
    rw [R.call_bip,allowance,add_mul]
    exact add_le_add (p s) (q s)
  minus z := by
    obtain ⟨_,a,_,_,u,p⟩ := h.minus z
    obtain ⟨_,b,_,_,v,q⟩ := k.minus z
    refine ⟨_,a.bip b,_,_,ses_pre (ses_bip u v) _,fun s => ?_⟩
    rw [R.call_bip,allowance,add_mul]
    exact add_le_add (p s) (q s)

def price (X : R.C) := R.rk X + R.call 0 X

theorem expense (h : g.s.Band X) {z z' : Site} (hr : R.rk X = g.loss z z')
    (Y : R.C) [IsBundle Y] (s) :
    R.call s (X ⊗ₒ Y) ≤ g.allowance (price Y) z z' s := by
  have b := (R.call_eq_zero_iff ..).mpr h.2
  have hk : 1 ≤ g.s.k + max 0 (-s) := g.hk.trans (le_add_of_nonneg_right (le_max_left ..))
  have p : R.call s X ≤ (g.s.k + max 0 (-s)) * R.rk X := by
    have hs : -(max 0 (-s)) ≤ s := neg_le.mp (le_max_right ..)
    have k := R.call_sub_le X (show -(max 0 (-s)) ≤ g.s.k by linarith only [hk])
    rw [b, sub_zero, sub_neg_eq_add] at k
    exact (R.call_antitone X hs).trans k
  have m := R.call_tensor_upper s 0 X Y
  rw [add_zero] at m
  apply m.trans
  rw [allowance,price,add_mul, ← hr,mul_comm _ (R.rk Y),mul_comm (R.rk X) _]
  exact add_le_add (mul_le_mul_of_nonneg_left p (R.rk_nonneg _))
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (R.rk_nonneg _) hk) (R.call_nonneg ..))

theorem drifts (g : Scene t T) (n) (X : R.C) [IsBundle X] :
    g.Drifts (price X) (fun z => g.map n z ⊗ₐ aid X) where
  plus z := by
    obtain ⟨_,e,_,_,u,h,r⟩ := g.plus_step n z
    exact ⟨_,e.tensor X,_,_,ses_mid (R.exact_right X u) _,expense h r X⟩
  minus z := by
    obtain ⟨_,e,_,_,u,h,r⟩ := g.minus_step n z
    exact ⟨_,e.tensor X,_,_,ses_pre (R.exact_right X u) _,expense h r X⟩

theorem restriction {i : Mor X Y} {p : Mor Y Z} (h : ShortExactA i p)
    (s : ℝ) (u : Sb Y) :
    R.call s u.obj ≤ R.call s (i.pull u).obj + R.call s (p.push u).obj := by
  let v := (u.incl ≫ₐ p).ker
  have r : (v.incl ≫ₐ u.incl).range = ((i.pull u).incl ≫ₐ i).range := by
    rw [Mor.range_seq,v.range_incl,Mor.range_seq,Sb.range_incl,i.push_pull]
    unfold v
    rw [Mor.ker_seq,Mor.push_pull,h.exact.range,u.range_incl,inf_comm]
  have e := (v.incl_monic.seq u.incl_monic).iso ((i.pull u).incl_monic.seq h.monic) r
  rw [← R.call_iso _ e, ← show (u.incl ≫ₐ p).range = p.push u by simp [Mor.range_seq]]
  exact R.call_upper _ (u.incl ≫ₐ p).short_factor

/-- Call comparisons shift strike by the slab step. -/
structure Slides (g : Scene t T) (c : ℝ) (M : Site → R.C) : Prop where
  plus z s :
    R.call (s - g.s.k) (M z) ≤ R.call s (M z.plus) + g.allowance c z z.plus s
  minus z s :
    R.call s (M z) ≤ R.call (s - g.s.k) (M z.minus) + g.allowance c z z.minus s

theorem across_call {x : Mor X Z} {y : Mor Y Z} {a}
    (e : g.s.Across x y a) (h : (g.s.j Z).Monic) (s) :
    R.call (s - g.s.k) x.ker.obj = R.call s (a.pull y.ker).obj := by
  rw [← g.s.call, sub_add_cancel]
  refine R.call_iso s ((g.s.exact.map_monic x.ker.incl_monic).iso
    (a.pull y.ker).incl_monic ?_)
  rw [(g.s.exact.map_exact x.exact_ker).range,Sb.range_incl, ← e,
    ← Mor.seq_assoc, h.ker_seq,Mor.ker_seq]

theorem Drifts.slides (h : g.Drifts c x) (m : (g.s.j X).Monic) :
    g.Slides c (fun z => (x z).ker.obj) where
  plus z s := by
    obtain ⟨a,e,_,_,u,p⟩ := h.plus z
    rw [across_call e m, add_comm]
    apply (restriction u _ _).trans
    rw [u.epic.push_pull]
    exact add_le_add ((R.call_le_of_monic _ (Sb.incl_monic _)).trans (p s)) le_rfl
  minus z s := by
    obtain ⟨a,e,_,_,u,p⟩ := h.minus z
    rw [across_call e m]
    apply (restriction u _ _).trans
    exact add_le_add le_rfl ((R.call_le_of_monic _ (Sb.incl_monic _)).trans (p s))

/-- The corrected potential at strike s. Along a slab it is transported
exactly with shift in strike. Across a boundary in either direction it
can only increase, for the central strikes needed for convexity. -/
def heat (g : Scene t T) (c μ : ℝ) (M : Site → R.C) (z : Site) (s : ℝ) :=
  g.q * (R.call s (M z) - μ * R.net s (g.base 0 z)) - (c + μ) * g.v z.w

theorem heat_diff (g : Scene t T) (c μ : ℝ) (M : Site → R.C) (z : Site) (s : ℝ) :
    g.heat c μ M z s - g.heat c μ M z 0 =
      g.q * (R.call s (M z) - R.call 0 (M z) + s * (μ * g.r z.w)) := by
  unfold heat net base
  rw [g.rank]
  ring

theorem net_shift (g : Scene t T) (s) (X : R.C) :
    R.net s (g.s.B X) = R.net (s - g.s.k) X := by
  rw [net,net,g.s.deg,g.s.rk]
  ring

namespace Slides

variable {μ : ℝ}

private theorem compare (m : 0 ≤ μ) {z y : Site} {a b s : ℝ}
    (cond : y.w = z.w ∨ 0 ≤ s ∧ s ≤ g.s.k)
    (u : R.call a (M z) ≤ R.call b (M y) + g.allowance c z y s)
    (e : R.net a (g.base 0 z) = R.net s X + R.net b (g.base 0 y))
    (h : g.s.Band X) (r : R.rk X = g.loss z y) :
    g.heat c μ M z a ≤ g.heat c μ M y b := by
  have pair : g.allowance c z y s = c * (g.s.k * g.loss z y) ∧
      s * R.rk X ≤ g.s.k * R.rk X := by
    unfold allowance
    rcases cond with b | b
    · simp [r,loss,b]
    · rw [max_eq_left (neg_nonpos.mpr b.1),add_zero]
      exact ⟨rfl,mul_le_mul_of_nonneg_right b.2 (R.rk_nonneg _)⟩
  rw [pair.1] at u
  have l : -(g.s.k * g.loss z y) ≤ R.net s X := by
    have n := h.1.net_nonneg
    rw [← r]
    unfold net at *
    linarith only [pair.2,n]
  have l' := mul_le_mul_of_nonneg_left l m
  unfold loss at u l'
  unfold heat v
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left l' g.pos.le,mul_le_mul_of_nonneg_left u g.pos.le]

variable (h : g.Slides c M) (m : 0 ≤ μ)
include h m

theorem right (z : Site) (s) (cond : z.plus.w = z.w ∨ 0 ≤ s ∧ s ≤ g.s.k) :
    g.heat c μ M z (s - g.s.k) ≤ g.heat c μ M z.plus s := by
  obtain ⟨_,_,_,_,u,b,r⟩ := g.plus_step 0 z
  refine compare m cond (h.plus z s) ?_ b r
  rw [← g.net_shift]
  exact R.net_exact s u

theorem left (z : Site) (s) (cond : z.minus.w = z.w ∨ 0 ≤ s ∧ s ≤ g.s.k) :
    g.heat c μ M z s ≤ g.heat c μ M z.minus (s - g.s.k) := by
  obtain ⟨_,_,_,_,u,b,r⟩ := g.minus_step 0 z
  refine compare m cond (h.minus z s) ?_ b r
  rw [← g.net_shift, add_comm]
  exact R.net_exact s u

theorem convex (z) :
    2 * g.heat c μ M z 0 ≤ g.heat c μ M z.minus 0 + g.heat c μ M z.plus 0 := by
  have p := h.left m z _ (.inr ⟨g.k_pos.le,le_rfl⟩)
  rw [sub_self] at p
  apply le_trans _ (add_le_add p (h.right m z _ (.inr ⟨le_rfl,g.k_pos.le⟩)))
  rw [zero_sub,two_mul, ← sub_nonneg,add_sub_add_comm,g.heat_diff,g.heat_diff,← mul_add]
  refine mul_nonneg g.pos.le ?_
  linarith only [R.call_support 0 g.s.k (M z), R.call_support 0 (-g.s.k) (M z)]

open Walk

theorem step (w : Node) (i) (hi : i < w.depth) (s) :
    g.heat c μ M ⟨w,i+1,hi⟩ s = g.heat c μ M ⟨w,i,hi.le⟩ (s - g.s.k) := by
  have a : (Site.mk w i hi.le).plus = ⟨w,i+1,hi⟩ := dite_eq_left hi
  have b : (Site.mk w (i+1) hi).minus = ⟨w,i,hi.le⟩ := ite_eq_right (Nat.succ_ne_zero _)
  apply le_antisymm
  · simpa only [b] using h.left m _ s (.inl ((congrArg Site.w b).trans rfl))
  · simpa only [a] using h.right m _ s (.inl ((congrArg Site.w a).trans rfl))

theorem transport (w : Node) (i : ℕ) (hi : i ≤ w.depth) (s) :
    g.heat c μ M ⟨w,i,hi⟩ s =
      g.heat c μ M ⟨w,0,w.depth.zero_le⟩ (s - i * g.s.k) := by
  induction i generalizing s with
  | zero => simp
  | succ i ih =>
    rw [h.step m _ _ hi, ih, Nat.cast_succ]
    congr 1
    ring

end Slides

open Walk

theorem root_bound (g : Scene t T) (w : Node) : g.r w ≤ g.r .root := by
  induction w with
  | root => exact le_rfl
  | left w ih =>
    have h := g.minus_le ⟨w,0,w.depth.zero_le⟩
    rw [Site.minus,ite_eq_left rfl] at h
    exact le_trans h ih
  | right w ih =>
    have h := g.plus_le ⟨w,w.depth,le_rfl⟩
    rw [Site.plus,dite_eq_right (lt_irrefl _)] at h
    exact le_trans h ih

theorem Good.v_le {m p} (h : g.Good m p) (w : Node) :
    g.v w ≤ budget p := by
  apply le_trans _ (h.upper .root (by simp))
  rw [Node.root_depth,Nat.cast_zero,zero_add,one_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (g.root_bound w) g.k_pos.le) g.pos.le

end Scene

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
