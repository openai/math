module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Base
public import OAI.NumberTheory.Langlands.LatticeModifications.Clear

/-!
# Horizontal color passport for the peak

We use one particular pricing mechanism: aperture stock at the two hub
indices, and rent with clearance measured by spire speed and panel gap.
This file connects the low-level layout inequalities (including the
variant where some overhead coordinates vanish) to the width mechanics
of Eagle paths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Supply Filter Wall

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace Site

variable (P : Site l y)

abbrev rent : PeakRent P.s := PeakRent.standard P.s P.fuel

def feather : Feather P.s P.F where
  horiz := P.polar P.F
  x := LinearMap.proj P.i'
  y := LinearMap.proj P.j'



lemma polar_extend {G : Face} (h : G ⊆ P.F) (x : G → ℝ) :
    P.feather.horiz (G.extendTo P.F x) = P.polar G x := by
  change P.polar P.F _ = _
  rw [polar_sum, polar_sum]
  let f (a) := G.extend x a • S.clock.len (P.t.colors a)
  calc
    _ = ∑ a ∈ P.F, f a := Finset.sum_attach P.F f
    _ = ∑ a ∈ G, f a := (Finset.sum_subset h fun a _ ha => by
          unfold f; rw [Face.extend_apply, dite_eq_right ha, zero_smul]).symm
    _ = _ := by
      rw [← Finset.sum_attach]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold f; rw [Face.extend_apply, dite_eq_left i.property]

lemma feather_cover {G : Face} (h : G ⊆ P.F) (x : G → ℝ) :
    P.feather.cover G x = P.span G x :=
  congrArg S.clock.span (P.polar_extend h x)

namespace Good

variable {P} (h : P.Good)
include h

lemma exists_clear : ∃ g, P.Clear g := by
  have e (x : ℝ) (hx : 0 < x) : ∀ᶠ t in atTop, 1 < t*x :=
    (eventually_gt_atTop _).mono fun _ hi => (div_lt_iff₀ hx).mp hi
  have b (j) := e _ (mul_pos (h.sane.native.pos j) (h.gap_pos P.i'.property j))
  obtain ⟨g,hg,u,v⟩ := ((eventually_gt_atTop 0).and
    ((e _ h.fuel_pos).and (eventually_all.mpr b))).exists
  exact ⟨g,hg,u,fun j => by rw [mul_assoc]; exact v j⟩

lemma rent_valid : P.rent.Valid :=
  PeakRent.standard_valid h.sane h.fuel_pos

lemma band {w : P.F → ℝ} (hw : 0 ≤ w) :
    P.feather.horiz w = 0 ∨ P.s.band (P.feather.horiz w) := by
  rcases eq_or_ne w 0 with rfl|hn
  · exact .inl (map_zero _)
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! e
    exact hn (funext e)
  right
  rw [Spire.band_iff]
  intro j
  exact (mul_pos ((hw i).lt_of_ne hi.symm) (h.gap_pos i.property j)).trans_le
    (h.gap_le (fun _ => id) hw i j)

lemma wide {g} (hg : P.Clear g) {w : P.F → ℝ} (hw : 0 ≤ w)
    {a} (ha : 0 < a) (hx : g*a ≤ w P.i') (hy : g*a ≤ w P.j') :
    P.rent.Wide (P.feather.paint (w,a)) := by
  have stock {x} (h' : g*a ≤ x) : a < P.fuel*x :=
    calc
      _ < a*(g*P.fuel) := lt_mul_of_one_lt_right ha hg.stock
      _ = P.fuel*(g*a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h' h.fuel_pos.le
  rw [rent, PeakRent.standard_wide_iff h.sane]
  refine ⟨ha,stock hx,stock hy,?_⟩
  intro k
  have gk := hg.room k
  have wk := h.sane.native.pos k
  let f (c : P.F) := w c * P.gap (S.clock.len (P.t.colors c)) k
  have room {c : P.F} (hc : P.t.colors c = P.hub) (h' : g*a ≤ w c) :
      a < f c * P.s.w k :=
    calc
      _ < a * (g * P.s.w k * P.gap (S.clock.len P.hub) k) :=
            lt_mul_of_one_lt_right ha gk
      _ = g*a * P.gap (S.clock.len (P.t.colors c)) k * P.s.w k := by rw [hc]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h' (h.gap_pos c.property k).le) wk.le
  calc
    _ = a + a := two_mul a
    _ < f P.i' * P.s.w k + f P.j' * P.s.w k :=
          add_lt_add (room rfl hx) (room h.hub hy)
    _ ≤ P.gap (P.polar P.F w) k * P.s.w k := by
      rw [← add_mul, ← Finset.sum_pair h.corners, P.gap_polar]
      exact mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun c _ _ => mul_nonneg (hw c) (h.gap_pos c.property k).le) wk.le

end Good
end Site

namespace Layout

open PIT _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab
variable {P : Site l y} (L : Layout P)

abbrev overhead : P.F → ℚ := Feather.overhead P.F L.hx L.hy L.C

lemma qr_overhead : qr L.overhead = (L.C:ℝ) •
    (P.X.extendTo P.F (qr L.hx) + P.Y.extendTo P.F (qr L.hy)) := by
  rw [overhead,Feather.overhead,map_smul,map_add,Face.extendTo_qr,Face.extendTo_qr]
  exact (IsScalarTower.algebraMap_smul ℝ L.C _).symm

lemma overhead_x (h : P.Good) :
    P.feather.x (qr L.overhead) = L.C * L.wx P.i := by
  change qr L.overhead P.i' = _
  rw [qr_overhead, Pi.smul_apply, Pi.add_apply, Face.extendTo_apply, Face.extendTo_apply,
    Face.extend_apply, Face.extend_apply, dite_eq_left (show (P.i':Col) ∈ P.X from P.i.property),
    dite_eq_right (show (P.i':Col) ∉ P.Y from Finset.disjoint_left.mp h.disjoint P.i.property), add_zero]
  rfl

lemma overhead_y (h : P.Good) :
    P.feather.y (qr L.overhead) = L.C * L.wy P.j := by
  change qr L.overhead P.j' = _
  rw [qr_overhead, Pi.smul_apply, Pi.add_apply, Face.extendTo_apply, Face.extendTo_apply,
    Face.extend_apply, Face.extend_apply,
    dite_eq_right (show (P.j':Col) ∉ P.X from Finset.disjoint_right.mp h.disjoint P.j.property),
    dite_eq_left (show (P.j':Col) ∈ P.Y from P.j.property), zero_add]
  rfl

lemma overhead_total : P.feather.horiz (qr L.overhead) = (L.C:ℝ) • L.total := by
  rw [qr_overhead, map_smul, map_add, P.polar_extend P.left, P.polar_extend P.right]
  rfl

variable {L}

lemma Weak.feather (g : L.Weak) (h : P.Good) : P.feather.Good P.rent L.overhead := by
  refine ⟨fun hw => h.band hw, fun hw => hw P.i', fun hw => hw P.j', ?_, ?_⟩
  · exact smul_nonneg g.pos.le (add_nonneg (Face.extendTo_nonneg g.nn_x)
      (Face.extendTo_nonneg g.nn_y))
  rw [Site.rent, PeakRent.standard_wide_iff h.sane, Feather.paint_ap,
    Feather.paint_mx, Feather.paint_my, Feather.paint_total, L.overhead_x h,
    L.overhead_y h, L.overhead_total]
  refine ⟨zero_lt_one,g.left,g.right,fun k => ?_⟩
  change 2 * 1 < P.gap (_ • _) _ * _
  rw [mul_one, P.gap_smul, mul_right_comm]
  exact g.room k

lemma Full.feather (h : P.Good) (g : L.Good) {μ} (s : L.Full μ) :
    P.feather.Fit P.rent L.hx L.hy L.C μ := by
  refine ⟨P.left,P.right, fun _ w => Finset.mem_union.mp w, g.pos_x,g.pos_y,
    g.pos,s.μ_pos,g.weak.feather h, ?_, ?_⟩
  · rw [P.feather_cover P.left, P.feather_cover P.right]
    exact s.aligned
  · intro i
    obtain ⟨u,hu,v⟩ := s.panel i
    exact ⟨u,(P.feather_cover P.left u).trans hu,v⟩

end Layout
end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
