module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Ghost
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps
import OAI.NumberTheory.Langlands.CAT0ConeTranslation

/-!
# Toolkit for negligible-distance geometry

In particular moving along a line; restrictions preserving norms
(and not decreasing pairings); application to translation and line
preservation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands
open Logic.Langlands.Pulse

variable [Scope] [Clock] {X Y : ∀ [Tick], Type*}
  [∀ [Tick], MetricSpace X] [∀ [Tick], MetricSpace Y]
variable {x y z w u v : ∀ [Tick], X} {f : ∀ [Tick], X → Y}

omit [Clock] in
lemma negligible_of_sq {s a : HR} (h : Negligible s (a^2)) : Negligible s a := by
  by_cases ha : a = 0
  · simp [ha]
  rw [negligible_iff ha]
  intro he
  apply (negligible_iff (pow_ne_zero 2 ha)).mp h
  rw [← inv_pow]; exact he.pow _

lemma gap_le_of_sq {z w : ∀ [Tick], Y} (h : gap2 x y ≤ gap2 z w) :
    gap x y ≤ gap z w := by
  rw [gap, gap, ink_le_iff]; apply negligible_of_sq
  rw [gap2, gap2, ink_le_iff] at h
  apply h.mono (leO_of_le (sq_nonneg _) _)
  pulse
  rcases le_total (dist x y) (dist z w) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    simp
  · rw [max_eq_left (sub_nonneg.mpr h)]
    apply le_trans _ (le_max_left _ _)
    nlinarith only [mul_nonneg (@dist_nonneg _ _ z w) (sub_nonneg.mpr h)]

lemma Hazy.gsubst₂ (h : Hazy x y) (g : Hazy z w) : gap x z = gap y w := by
  rw [h.gsubst, gap_comm, g.gsubst, gap_comm]

variable [∀ [Tick], Zero X] [∀ [Tick], Zero Y]

lemma zero_dot (x : ∀ [Tick], X) : dot 0 x = 0 := (dot_comm 0 x).trans (dot_zero x)

lemma tame_zero : Tame (X:=X) 0 := by rw [Tame,gap_self]; exact moderate_zero

lemma Hazy.tame (h : Hazy x y) (hy : Tame y) : Tame x := by rw [Tame,h.gsubst]; exact hy

lemma hazy_zero : Hazy x 0 ↔ dot x x = 0 := by rw [dot_self,hazy_gap2]

lemma Hazy.of_pair (h : dot x x + dot y y ≤ 2 * dot x y) : Hazy x y := by
  rw [hazy_gap2]
  apply le_antisymm _ (gap2_nonneg x y)
  rw [gap2_eq]; exact sub_nonpos.mpr h

/-- Restriction preserving norm and increasing pairing. -/
structure Preserve (f : ∀ [Tick], X → Y) : Prop where
  self (x : ∀ [Tick], X) : dot (f x) (f x) = dot x x
  le (x y : ∀ [Tick], X) : dot x y ≤ dot (f x) (f y)

lemma Preserve.dist_sq (h : Preserve f) (x y : ∀ [Tick], X) :
    gap2 (f x) (f y) ≤ gap2 x y := by
  rw [gap2_eq,gap2_eq,h.self,h.self]; gcongr; exact h.le x y

lemma Preserve.dist (h : Preserve f) (x y : ∀ [Tick], X) :
    gap (f x) (f y) ≤ gap x y :=
  gap_le_of_sq (h.dist_sq x y)

lemma Preserve.tame (h : Preserve f) (hx : Tame x) : Tame (f x) := by
  rwa [tame_dot,h.self,← tame_dot]

lemma Preserve.hazy (h : Preserve f) (hxy : Hazy x y) : Hazy (f x) (f y) :=
  ((h.dist x y).trans_eq hxy).antisymm (gap_nonneg ..)

lemma Preserve.comp {Z : ∀ [Tick], Type*} [∀ [Tick], MetricSpace Z] [∀ [Tick], Zero Z]
    {g : ∀ [Tick], Y → Z} (h : Preserve g) (k : Preserve f) :
    Preserve (fun x => g (f x)) :=
  ⟨fun x => (h.self _).trans (k.self x), fun x y => (k.le x y).trans (h.le ..)⟩

variable [∀ [Tick], CAT0Cone X] [∀ [Tick], CAT0Cone Y]

lemma Hazy.gsubst_dot₂ (h : Hazy x y) (g : Hazy z w) (hx : Tame x) (hz : Tame z) :
    dot x z = dot y w := by
  rw [h.gsubst_dot hz, dot_comm, g.gsubst_dot (h.symm.tame hx), dot_comm]

lemma Hazy.power (h : Hazy x y) (hx : Tame x) : dot x x = dot y y :=
  h.gsubst_dot₂ h hx hx

lemma dot_dilate_std {c : ℝ} (hc : 0 ≤ c) (x y : ∀ [Tick], X) :
    dot (dilate c x) y = uf.std c * dot x y := by
  rw [dot,dot, ← ink_std_mul]
  apply ink_congr; pulse
  exact pairing_dilate x y hc

variable [∀ [Tick], Add X] [∀ [Tick], SectorPlus X]
  [∀ [Tick], Add Y] [∀ [Tick], SectorPlus Y]

lemma Preserve.plus_bound (h : Preserve f) (x y : ∀ [Tick], X) :
    gap2 (f (x+y)) (f x + f y) ≤ 2 * (dot (f x) (f y) - dot x y) := by
  have t := (add_le_add (h.le x (x+y)) (h.le y (x+y))).trans (dot_super ..)
  rw [dot_comm x, dot_comm y, dot_plus_left,dot_plus_right,dot_comm y] at t
  rw [gap2_comm,gap2_eq,h.self,dot_plus,dot_plus,h.self,h.self]
  linarith only [t]

lemma Preserve.plus (h : Preserve f) (e : dot (f x) (f y) ≤ dot x y) :
    Hazy (f (x+y)) (f x + f y) := by
  rw [hazy_gap2]
  exact le_antisymm ((h.plus_bound x y).trans (by linarith only [e])) (gap2_nonneg ..)

/-! ### Moving along a line -/

/-- A pair of opposites. -/
structure Opp (u v : ∀ [Tick], X) : Prop where
  one : Tame u
  two : Tame v
  opp : Hazy (u+v) 0

lemma opp_iff : Opp u v ↔
    Tame u ∧ Tame v ∧ dot u u + dot v v + 2*dot u v = 0 :=
  ⟨fun h => ⟨h.one,h.two,by rw [← dot_plus, ← hazy_zero]; exact h.opp⟩,
   fun ⟨hu,hv,h⟩ => ⟨hu,hv,by rw [hazy_zero,dot_plus]; exact h⟩⟩

lemma Opp.symm (h : Opp u v) : Opp v u := by
  refine opp_iff.mpr ⟨h.two,h.one,?_⟩
  rw [add_comm (dot v v),dot_comm v u]
  exact (opp_iff.mp h).2.2

lemma Opp.square (h : Opp u v) : dot u u + dot v u = 0 := by
  rw [← dot_plus_left,h.opp.gsubst_dot h.one,zero_dot]

lemma Opp.nonpos (h : Opp u v) (hx : Tame x) : dot x u + dot x v ≤ 0 := by
  rw [dot_comm x u, dot_comm x v]
  refine (dot_super u v x).trans_eq ?_
  rw [h.opp.gsubst_dot hx,zero_dot]

/-- Point living alongside a line. -/
structure Along (u v x : ∀ [Tick], X) : Prop where
  opp : Opp u v
  tame : Tame x
  sat : dot x u + dot x v = 0

lemma Opp.along (h : Opp u v) (hx : Tame x) (le : 0 ≤ dot x u + dot x v) :
    Along u v x := ⟨h,hx,(h.nonpos hx).antisymm le⟩

lemma Opp.along_self (h : Opp u v) : Along u v u :=
  ⟨h,h.one,by rw [dot_comm u v]; exact h.square⟩

namespace Along

lemma symm (h : Along u v x) : Along v u x :=
  ⟨h.opp.symm,h.tame,by rw [add_comm]; exact h.sat⟩

lemma plus (h : Along u v x) (g : Along u v y) : Along u v (x+y) :=
  h.opp.along (h.tame.plus g.tame) (by
    linarith only [dot_super x y u,dot_super x y v,h.sat,g.sat])

lemma plus_dot (h : Along u v x) (g : Along u v y) :
    dot (x+y) u = dot x u + dot y u := by
  linarith only [dot_super x y u,dot_super x y v,h.sat,g.sat,(h.plus g).sat]

lemma cancel (h : Along u v x) : Hazy (x+u+v) x := by
  have c := (opp_iff.mp h.opp).2.2
  have e := h.symm.plus_dot h.opp.along_self.symm
  apply Hazy.of_pair
  have t := dot_super (x+u) v x
  rw [dot_plus_left,dot_comm u,dot_comm v] at t
  rw [dot_plus,dot_plus]
  linarith only [t,h.sat,c,e]

lemma translate (h : Along u v x) (g : Along u v y) :
    dot (x+u) y = dot x y + dot u y := by
  have t := dot_super (x+u) v y
  rw [h.cancel.gsubst_dot g.tame] at t
  linarith only [t,dot_super x u y,dot_comm y u,dot_comm y v,g.sat]

lemma dist (h : Along u v x) (g : Along u v y) :
    gap (x+u) (y+u) = gap x y := by
  refine (gap_tr ..).antisymm ?_
  have t := gap_tr (x+u) (y+u) v
  rwa [h.cancel.gsubst₂ g.cancel] at t

omit [∀ [Tick], SectorPlus X] in
lemma congr (h : Along u v x) (e : Hazy x y) : Along u v y :=
  ⟨h.opp, e.symm.tame h.tame, by
    rw [← e.gsubst_dot h.opp.one, ← e.gsubst_dot h.opp.two,h.sat]⟩

end Along

omit [∀ [Tick], CAT0Cone X] [∀ [Tick], SectorPlus X] in
lemma Preserve.along (h : Preserve f) (q : Opp (f u) (f v)) (g : Along u v x) :
    Along (f u) (f v) (f x) :=
  q.along (h.tame g.tame) (by rw [← g.sat]; exact add_le_add (h.le ..) (h.le ..))

omit [∀ [Tick], CAT0Cone X] [∀ [Tick], SectorPlus X] in
lemma Preserve.dot_along (h : Preserve f) (q : Opp (f u) (f v)) (g : Along u v x) :
    dot (f x) (f u) = dot x u := by
  linarith only [h.le x u,h.le x v,g.sat,(h.along q g).sat]

lemma Preserve.plus_along (h : Preserve f) (q : Opp (f u) (f v)) (g : Along u v x) :
    Hazy (f (x+u)) (f x + f u) :=
  h.plus (h.dot_along q g).le

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
