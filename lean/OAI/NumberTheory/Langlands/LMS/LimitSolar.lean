module

public import OAI.NumberTheory.Langlands.LMS.LimitBasic
public import OAI.NumberTheory.Langlands.BT.Limit.LimitGeometry
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder

/-! # Solar lifts to tight ultralimits -/

namespace OAI.NumberTheory.Langlands.LMS

open Filter Topology

public section

namespace Solar
variable {D : Ac} [Tensor D] [Rows D] {S T : LMS D} {A : Row D} (f : S.Solar T)

theorem gap_nonexp (x y : S A) : gap (f x) (f y) ≤ gap x y := by
  rw [gap, gap, f.rk_map, ← f.rk_map (x ⊓ y)]
  refine sub_le_sub_left (rk_mono (le_inf ?_ ?_)) _
  · exact f.monotone _ inf_le_left
  · exact f.monotone _ inf_le_right

theorem rdist_nonexp (x y : S A) : rdist (f x) (f y) ≤ rdist x y :=
  add_le_add (f.gap_nonexp ..) (f.gap_nonexp ..)

theorem tail_nonexp (x y : S A) {t : ℝ} (ht : 0 ≤ t) :
    tail₂ (f x) (f y) t ≤ tail₂ x y t := by
  have hm : tail₂ (f x) (f (chop x y t)) t = 0 := by
    rw [tail₂_eq_zero, le_shift_iff, ← f.map_shift, ← f.map_shift]
    exact ⟨f.monotone _ (le_chop ..), f.monotone _ (chop_le _ _ ht)⟩
  have h := tail₂_triangle (f x) (f (chop x y t)) (f y) t 0
  rw [add_zero, hm, zero_add, tail₂_zero, ← dist_eq_d₂] at h
  exact h.trans ((f.dist_le ..).trans_eq (dist_chop_self _ _ ht))

end Solar
end

universe v w
variable {ι : Type*} {u : Ultrafilter ι}
  {C : ι → Ac.{v}} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
  {D : Ac.{w}} [Tensor D] [Rows D]
  {T U : LMS D} {A : Row D}

section
variable {G H : ∀ i, LMS (C i)} {a : ∀ i, Row (C i)}
  (L : BT.Limit u (fun i => G i (a i)) (T A))
  (M : BT.Limit u (fun i => H i (a i)) (U A))
  (f : ∀ i, (G i).Solar (H i))

def Respects (g : T A → U A) : Prop :=
  ∀ ⦃x p⦄, L.Rep x p → M.Rep (fun i => f i (x i)) (g p)

theorem lift_row : ∃ g, Respects L M f g := by
  have bd {x p} (hx : L.Rep x p) : BT.Bounded u (fun i => f i (x i)) := by
    simpa only [BT.Bounded, Solar.dist_zero] using hx.bounded
  choose x hx using L.surj
  choose g hg using fun p => (M.rep_iff _).mpr (bd (hx p))
  refine ⟨g, fun y p hy => (hg p).of_rdist (bd hy) ?_⟩
  exact squeeze_zero (fun _ => rdist_nonneg ..) (fun _ => Solar.rdist_nonexp ..)
    (((hx p).eq_iff hy).mp rfl)

namespace Respects
variable {L M f} {g : T A → U A} (h : Respects L M f g)
include h

theorem strong {x p} (hx : L.Strong x p) : M.Strong (fun i => f i (x i)) (g p) := by
  refine ⟨h hx.rep, (h hx.rep).bounded, fun ε hε => ?_⟩
  obtain ⟨t, ht, k⟩ := hx.tame.tails ε hε
  refine ⟨t, ht, ?_⟩
  filter_upwards [k] with i hi
  rw [← (f i).map_zero]
  exact lt_of_le_of_lt ((f i).tail_nonexp _ _ ht) hi

theorem dist_le (p q) : dist (g p) (g q) ≤ dist p q := by
  obtain ⟨x, hx⟩ := L.strong_surj p
  obtain ⟨y, hy⟩ := L.strong_surj q
  exact le_of_tendsto_of_tendsto' ((h.strong hx).tendsto_dist (h.strong hy))
    (hx.tendsto_dist hy) (fun i => (f i).dist_le ..)

theorem dist_zero (p) : dist (g p) 0 = dist p 0 := by
  obtain ⟨x, hx⟩ := L.strong_surj p
  exact tendsto_nhds_unique ((h.strong hx).tendsto_dist (.zero M))
    ((hx.tendsto_dist (.zero L)).congr fun i => ((f i).dist_zero _).symm)

theorem shift (p t) : g (shift p t) = shift (g p) t := by
  obtain ⟨x, hx⟩ := L.surj p
  exact (h (L.rep_shift hx t)).unique ((M.rep_shift (h hx) t).congr
    (.of_forall fun i => ((f i).map_shift ..).symm))

end Respects

public theorem tendsto_J_of_strong [∀ i, (G i).Cone] [T.Cone] [JTheory.{v}] [JTheory.{w}]
    (g : T.Solar U)
    (hs : ∀ ⦃x p⦄, L.Strong x p → M.Strong (fun i => f i (x i)) (g p))
    {x p y q} (hx : L.Strong x p) (hy : M.Rep y q) :
    Tendsto (fun i => (f i).J (x i) (y i)) u (𝓝 (g.J p q)) := by
  simp_rw [g.laws.J_eq, fun i => (f i).laws.J_eq]
  refine (hy.tendsto_busemann ?_).neg
  intro t _
  simp_rw [g.laws.dir_ray, fun i => (f i).laws.dir_ray]
  exact hs (hx.dilate _)

public theorem tendsto_J_of_rep [∀ i, (G i).Cone] [T.Cone] [JTheory.{v}] [JTheory.{w}]
    (g : T.Solar U)
    (hs : ∀ ⦃x p⦄, L.Rep x p → M.Rep (fun i => f i (x i)) (g p))
    {x p y q} (hx : L.Rep x p) (hy : M.Strong y q) :
    Tendsto (fun i => (f i).J (x i) (y i)) u (𝓝 (g.J p q)) := by
  simp_rw [g.laws.J_eq, fun i => (f i).laws.J_eq]
  refine (hy.tendsto_busemann ?_).neg
  intro t _
  simp_rw [g.laws.dir_ray, fun i => (f i).laws.dir_ray]
  exact hs (hx.dilate _)

end

namespace VLimit

variable {R : Row.Limit u C D} {G H : ∀ i, LMS (C i)}
  (L : VLimit R G T) (M : VLimit R H U)
  (f : ∀ i, (G i).Solar (H i))

include L in
public theorem cone [∀ i, (G i).Cone] : T.Cone where
  btc A := by
    obtain ⟨_, ha⟩ := R.surj A
    exact (L.row ha).btc

include L in
public theorem pure [∀ i, (G i).Pure] : T.Pure where
  centered {A} p hp := by
    obtain ⟨_, ha⟩ := R.surj A
    obtain ⟨x, hx⟩ := (L.row ha).strong_surj p
    have h := (L.row ha).tendsto_rk hx.rep
    rw [T.centered_iff]
    simpa [hp] using tendsto_nhds_unique (L.tendsto_cross hx.rep hx)
      ((h.mul h).congr fun i => ((G i).cross_eq_of_pure ..).symm)

theorem lift_rows (A : Row D) :
    ∃ g, ∀ {a} (ha : R.Rep a A), Respects (L.row ha) (M.row ha) f g := by
  classical
  obtain ⟨a, ha⟩ := R.surj A
  obtain ⟨g, hg⟩ := lift_row (L.row ha) (M.row ha) f
  refine ⟨g, fun {b} hb y p hy => ?_⟩
  have he := (R.rep_iff hb).mp ha
  let x : ∀ i, G i (a i) := fun i => if h : b i = a i then h ▸ y i else 0
  have he' : ∀ᶠ i in u, y i ≍ x i :=
    he.mono fun i h => by rw [show x i = _ from dite_eq_left h]; exact (eqRec_heq ..).symm
  apply M.rep_congr hb (hg (L.rep_congr ha hy he'))
  filter_upwards [he, he'] with i hi hi'
  congr 1
  · exact hi.symm
  · exact hi'.symm

theorem exists_solar : ∃ s : T.Solar U,
    ∀ {A a} (ha : R.Rep a A), Respects (L.row ha) (M.row ha) f s.toFun := by
  choose g hg using L.lift_rows M f
  let h A := hg A (R.surj A).choose_spec
  refine ⟨⟨g _, (h _).dist_le, (h _).dist_zero, (h _).shift, ?_, ?_, ?_⟩, hg _⟩
  · intro A B e p
    obtain ⟨_, ha⟩ := R.surj A
    obtain ⟨_, hb, _, he⟩ := R.exists_iso ha e
    obtain ⟨_, hx⟩ := (L.row ha).surj p
    exact (hg _ hb (L.rep_act hb hx e _ he)).unique
      ((M.rep_act hb (hg _ ha hx) e _ he).congr (.of_forall fun i => ((f i).map_act ..).symm))
  · intro A B h p q
    obtain ⟨_, ha⟩ := R.surj A
    obtain ⟨_, hb, k⟩ := R.exists_same ha h
    obtain ⟨_, hx⟩ := (L.row ha).surj p
    obtain ⟨_, hy⟩ := (L.row hb).surj q
    exact (hg _ _ (L.rep_sum hx hy h k)).unique
      ((M.rep_sum (hg _ ha hx) (hg _ hb hy) h k).congr
        (.of_forall fun i => ((f i).map_sum ..).symm))
  · intro A B p q
    obtain ⟨_, ha⟩ := R.surj A
    obtain ⟨_, hb⟩ := R.surj B
    obtain ⟨_, hx⟩ := (L.row ha).surj p
    obtain ⟨_, hy⟩ := (L.row hb).surj q
    exact (hg _ _ (L.rep_mul hx hy)).unique
      ((M.rep_mul (hg _ ha hx) (hg _ hb hy)).congr
        (.of_forall fun i => ((f i).map_mul ..).symm))

public noncomputable def solar : T.Solar U := (L.exists_solar M f).choose

variable {a : ∀ i, Row (C i)} {ha : R.Rep a A}

public theorem rep_solar {x p} (hx : (L.row ha).Rep x p) :
    (M.row ha).Rep (fun i => f i (x i)) (L.solar M f p) :=
  (L.exists_solar M f).choose_spec ha hx

public theorem strong_solar {x p} (hx : (L.row ha).Strong x p) :
    (M.row ha).Strong (fun i => f i (x i)) (L.solar M f p) :=
  ((L.exists_solar M f).choose_spec ha).strong hx

public theorem tendsto_J [∀ i, (G i).Cone] [JTheory.{v}] [JTheory.{w}] {x p y q}
    (hx : (L.row ha).Strong x p) (hy : (M.row ha).Rep y q) :
    Tendsto (fun i => (f i).J (x i) (y i)) u (𝓝 ((L.solar M f).J p q)) := by
  have := L.cone
  exact tendsto_J_of_strong (L.row ha) (M.row ha) f (L.solar M f)
    (fun _ _ => L.strong_solar M f) hx hy

public theorem tendsto_J' [∀ i, (G i).Cone] [JTheory.{v}] [JTheory.{w}] {x p y q}
    (hx : (L.row ha).Rep x p) (hy : (M.row ha).Strong y q) :
    Tendsto (fun i => (f i).J (x i) (y i)) u (𝓝 ((L.solar M f).J p q)) := by
  have := L.cone
  exact tendsto_J_of_rep (L.row ha) (M.row ha) f (L.solar M f)
    (fun _ _ => L.rep_solar M f) hx hy

end VLimit

namespace Limit

variable {G H : ι → LMS D}
  (L : Limit u G T) (M : Limit u H U)
  (f : ∀ i, (G i).Solar (H i))

include L in
public theorem cone [∀ i, (G i).Cone] : T.Cone where
  btc A := (L.row A).btc

include L in
public theorem pure [∀ i, (G i).Pure] : T.Pure where
  centered {A} p hp := by
    obtain ⟨x, hx⟩ := (L.row A).strong_surj p
    have h := (L.row A).tendsto_rk hx.rep
    rw [T.centered_iff]
    simpa [hp] using tendsto_nhds_unique (L.tendsto_cross hx.rep hx)
      ((h.mul h).congr fun i => ((G i).cross_eq_of_pure ..).symm)

theorem exists_solar : ∃ s : T.Solar U,
    ∀ A, Respects (L.row A) (M.row A) f s.toFun := by
  choose g h using fun A => lift_row (L.row A) (M.row A) f
  refine ⟨⟨g _, (h _).dist_le, (h _).dist_zero, (h _).shift, ?_, ?_, ?_⟩, h⟩
  · intro A B e p
    obtain ⟨_, hx⟩ := (L.row A).surj p
    exact (h _ (L.rep_act hx e)).unique
      ((M.rep_act (h _ hx) e).congr (.of_forall fun i => ((f i).map_act ..).symm))
  · intro A B k p q
    obtain ⟨_, hx⟩ := (L.row A).surj p
    obtain ⟨_, hy⟩ := (L.row B).surj q
    exact (h _ (L.rep_sum hx hy k)).unique
      ((M.rep_sum (h _ hx) (h _ hy) k).congr
        (.of_forall fun i => ((f i).map_sum ..).symm))
  · intro A B p q
    obtain ⟨_, hx⟩ := (L.row A).surj p
    obtain ⟨_, hy⟩ := (L.row B).surj q
    exact (h _ (L.rep_mul hx hy)).unique
      ((M.rep_mul (h _ hx) (h _ hy)).congr
        (.of_forall fun i => ((f i).map_mul ..).symm))

public noncomputable def solar : T.Solar U := (L.exists_solar M f).choose

public theorem rep_solar {x p} (hx : (L.row A).Rep x p) :
    (M.row A).Rep (fun i => f i (x i)) (L.solar M f p) :=
  (L.exists_solar M f).choose_spec A hx

public theorem strong_solar {x p} (hx : (L.row A).Strong x p) :
    (M.row A).Strong (fun i => f i (x i)) (L.solar M f p) :=
  ((L.exists_solar M f).choose_spec A).strong hx

public theorem tendsto_J [∀ i, (G i).Cone] [JTheory.{w}] {x p y q}
    (hx : (L.row A).Strong x p) (hy : (M.row A).Rep y q) :
    Tendsto (fun i => (f i).J (x i) (y i)) u (𝓝 ((L.solar M f).J p q)) := by
  have := L.cone
  exact tendsto_J_of_strong (L.row A) (M.row A) f (L.solar M f)
    (fun _ _ => L.strong_solar M f) hx hy

public theorem tendsto_J' [∀ i, (G i).Cone] [JTheory.{w}] {x p y q}
    (hx : (L.row A).Rep x p) (hy : (M.row A).Strong y q) :
    Tendsto (fun i => (f i).J (x i) (y i)) u (𝓝 ((L.solar M f).J p q)) := by
  have := L.cone
  exact tendsto_J_of_rep (L.row A) (M.row A) f (L.solar M f)
    (fun _ _ => L.rep_solar M f) hx hy

end Limit

end OAI.NumberTheory.Langlands.LMS
