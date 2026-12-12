module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.DualDifferential

/-!
# Divisors and twisting lines
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Divisors. -/
abbrev Divs (S : Type) := S →₀ ℤ

namespace Line

variable [IsSurface S] {L M : Line S} {f g h s t e : S → ℂ} {x : S} {z : ℂ}
variable {a b : S → ℂ} {c : Tile S}

variable {D : Divs S} {y : S} {k : ℤ}

-- Coordinate normalized with no zero on chart
open Classical in
def peg (x : S) : S → ℂ :=
  fun y => if y = x then 1 else delta (ch x) x y

def patch (D : Divs S) (x : S) : Set S :=
  (Tile.here x).target \ ((D.support : Set S) \ {x})

lemma peg_ne (hy : y ∈ (Tile.here x).target) : peg x y ≠ 0 := by
  rw [peg]
  split
  · exact one_ne_zero
  · exact sub_ne_zero.mpr fun h =>
      ‹y ≠ x› ((Tile.here x).symm.injOn hy (Tile.mem_here x) h)

lemma peg_step (x : S) : (bare S).Step (peg x) x 1 :=
  (delta_step (chart x)).congr (eventually_nhdsWithin_iff.mpr
    (Eventually.of_forall (fun _ (hne : _ ≠ _) => (ite_eq_right hne).symm)))

def spur (D : Divs S) (x : S) : S → ℂ := peg x ^ (-D x)

lemma spur_ne (hy : y ∈ patch D x) : spur D x y ≠ 0 :=
  zpow_ne_zero _ (peg_ne hy.1)

lemma spur_one (hd : D x = 0) : spur D x = 1 := by rw [spur,hd,neg_zero,zpow_zero]

lemma patch_here (hy : y ∈ patch D x) (hd : D y ≠ 0) : y = x := by
  by_contra hn
  exact hy.2 ⟨Finsupp.mem_support_iff.mpr hd,hn⟩

lemma open_patch (D : Divs S) (x : S) : IsOpen (patch D x) :=
  (Tile.here x).open_target.sdiff D.support.finite_toSet.sdiff.isClosed

lemma spur_hol (hy : y ∈ patch D x) (hd : D y = 0) : HolAt (spur D x) y := by
  by_cases hx : y = x
  · subst x
    rw [spur_one hd]; exact hol_const
  refine hol_zpow ?_ (peg_ne hy.1) _
  exact hol_congr (show HolAt (delta (ch x) x) y from ((Tile.here x).hol_symm hy.1).sub hol_const)
    ((eventually_ne_nhds hx).mono fun _ hn => (ite_eq_right hn).symm)

/-- O(D). -/
def bill (D : Divs S) : Line S where
  domain := patch D
  basis := spur D
  mem x := ⟨Tile.mem_here x,fun h => h.2 rfl⟩
  isOpen := open_patch D
  ne _ _ := spur_ne
  change x y z hz := by
    by_cases hd : D z = 0
    · exact (spur_hol hz.1 hd).div₀ (spur_hol hz.2 hd) (spur_ne hz.2)
    have hx := patch_here hz.1 hd
    have hy := patch_here hz.2 hd
    subst x y
    exact hol_congr (hol_const (a := 1)) (((open_patch D z).eventually_mem hz.1).mono
      fun _ h => (div_self (spur_ne h)).symm)

lemma spur_frame (D : Divs S) (x : S) : (bill D).Frame (spur D x) x :=
  (bill D).here x

lemma bill_step (D : Divs S) (x : S) : (bill D).Step 1 x (D x) := by
  have hs : (bare S).Step (spur D x) x (-D x) := by
    simpa [spur] using (peg_step x).zpow (-D x)
  have h := mix_bare.div_step (spur_frame D x).step hs
  rw [zero_sub, neg_neg] at h
  exact h.congr (hs.ev_ne.mono fun _ hy => div_self hy)

/-- L(D). -/
def twist (L : Line S) (D : Divs S) : Line S :=
  (bill D).tensor L

lemma Frame.twist (he : L.Frame e x) (D : Divs S) : (L.twist D).Frame (spur D x * e) x :=
  (spur_frame D x).tensor he

lemma mix_twist : Mix (bill D) L (L.twist D) x :=
  ⟨_,_,spur_frame D x,L.here x,(L.here x).twist D⟩

lemma twist_mero : (L.twist D).Mero s x ↔ L.Mero s x := by
  constructor
  · intro hs
    simpa using mix_twist.div_mero hs (bill_step D x).mero
  · intro hs
    simpa using mix_twist.mero (bill_step D x).mero hs

lemma twist_reg (hd : D x = 0) : (L.twist D).Regular s x ↔ L.Regular s x := by
  rw [((L.here x).twist D).reg_iff, spur_one hd, one_mul]
  exact Iff.rfl

lemma twist_low : (L.twist D).Low s x k ↔ L.Low s x (k-D x) := by
  constructor
  · intro hs
    simpa using mix_twist.div_low hs (bill_step D x)
  · intro hs
    simpa using mix_twist.low (bill_step D x).low hs

lemma twist_step : (L.twist D).Step s x k ↔ L.Step s x (k-D x) := by
  constructor
  · intro hs
    simpa using mix_twist.div_step hs (bill_step D x)
  · intro hs
    simpa using mix_twist.step (bill_step D x) hs

lemma twist_safe : (L.twist D).Safe s x ↔ L.Low s x (-D x) := by
  rw [Safe,twist_low,zero_sub]

lemma dual_of_mix (m : ∀ x, Mix L M (K S) x) : L.Dual M := by
  intro e h x he hh
  obtain ⟨a,b,ha,hb,hab⟩ := m x
  refine ⟨hb.reg_iff.mpr ?_, div_ne_zero hh.dh_ne he.2⟩
  refine hol_congr (((frame_dh hh).1.ratio hab).mul (ha.1.ratio he)) ?_
  filter_upwards [ha.ev_ne] with _ hy
  simp only [Pi.mul_apply,Pi.div_apply]
  field_simp

lemma Dual.twist (d : L.Dual M) (D : Divs S) : (L.twist D).Dual (M.twist (-D)) := by
  apply dual_of_mix
  intro x
  obtain ⟨a,b,ha,hb,hab⟩ := d.mix x
  refine ⟨_,_,ha.twist D,hb.twist (-D),hab.congr ?_⟩
  rw [show spur (-D) x = (spur D x)⁻¹ by simp [spur]]
  filter_upwards [(spur_frame D x).ev_ne] with _ hy
  simp only [Pi.mul_apply,Pi.inv_apply]
  field_simp

lemma dual_bare : (bare S).Dual (K S) :=
  dual_of_mix fun _ => mix_bare

/-- O(D) exhibited with its standard meromorphic section. -/
lemma bare_twist_degree (D : Divs S) :
    ((bare S).twist D).HasDegree (∑ᶠ x, D x) := by
  have hf : (Function.support D).Finite := by
    exact D.support.finite_toSet.subset (fun _ => Finsupp.mem_support_iff.mpr)
  refine ⟨_,hf,rfl,fun x => if D x = 0 then 1 else 0,
    fun x => ⟨_,_,bare_frame.twist D,chart x,?_⟩⟩
  rw [mul_one]
  filter_upwards [(bill D).near x] with y hy
  by_cases hx : y = x
  · subst y
    by_cases hd : D x = 0 <;> simp [hd,spur, zero_zpow]
  rw [ite_eq_left (by_contra fun hd => hx (patch_here hy hd))]
  simp only [spur, Pi.pow_apply]
  rw [zpow_neg, ← show peg x y = ch x y - ch x x from ite_eq_right hx]
  exact (inv_mul_cancel₀ (zpow_ne_zero _ (peg_ne hy.1))).symm

end Line

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
