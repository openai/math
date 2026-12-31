module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Pegged
public import OAI.NumberTheory.Langlands.LatticeModifications.Fuel

/-!
# Calibration rate card
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Finset

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}

namespace Fuel
variable (q : Fuel) (s : Schedule c) (T : Tray)

def rates : Vacuum.RateCard where
  rate x := q.swift (x,T.zoom x.lane) * s.ratio x
  pos _ := mul_pos (q.swift_pos _) (s.ratio_pos _)

lemma rates_scale : (q.rates s T).scale = q.scale s T := rfl

lemma rates_rate (x) : (q.rates s T).rate x =
    q.gears.boost q.d (s.ratio x) x.chip (T.micro x) := by
  change q.gears.boost _ 1 _ (T.micro x) * _ = _
  rw [Gears.boost,Gears.boost,one_mul,mul_comm]

/-- The microscopic parameters are lined up with rate ordering. -/
structure Aligned : Prop where
  sorted : (q.rates s T).Sorted T
  speed : ∀ x ∈ T.badges, ∀ y ∈ T.badges, x.slot = y.slot → T.lags x y →
    x.chip.speed (T.micro x) < y.chip.speed (T.micro y)

variable {q s T}

lemma Aligned.slot (h : q.Aligned s T) {A : Badges} (a : A ⊆ T.badges) {j} (m : j ∈ A.slots) :
    (q.rates s T).slot A j =
      q.ribbon ((A.atSlot j).withZoom T.badgeZoom) *
        q.gears.unit q.d (A.atSlot j) s.ratio Badge.chip T.micro := by
  have ne : (A.atSlot j).Nonempty := by
    obtain ⟨_,a,rfl⟩ := mem_image.mp m
    exact ⟨_, Badges.mem_atSlot.mpr ⟨a,rfl⟩⟩
  obtain ⟨x,hx,t⟩ := exists_max_image _ T.lagsKey ne
  have hx' := Badges.mem_atSlot.mp hx
  have l y (hy : y ∈ A) (ey : y.slot = j) (n : y ≠ x) : T.lags y x :=
    (Tray.lags_total (a hy) (a hx'.1) n).resolve_right fun k =>
      (t y (Badges.mem_atSlot.mpr ⟨hy,ey⟩)).not_gt (Tray.lags_iff.mp k)
  rw [h.sorted.top a hx'.1 hx'.2 l,rates_rate]
  refine (q.twist_one s _ T.badgeZoom _ hx ?_).symm
  intro y hy n
  obtain ⟨hy,ey⟩ := Badges.mem_atSlot.mp hy
  exact h.speed _ (a hy) _ (a hx'.1) (ey.trans hx'.2.symm) (l y hy ey n)

lemma Aligned.unit (h : q.Aligned s T) (d : q.d = c.totalDim)
    {A : Badges} (a : A ⊆ T.badges) :
    (q.rates s T).unit A = q.ribbon (A.withZoom T.badgeZoom) *
      A.unit q.gears s Badge.chip T.micro := by
  rw [Vacuum.RateCard.unit,Badges.unit,
      prod_congr rfl (fun _ m => h.slot a m),prod_mul_distrib,d]
  congr 1
  simp_rw [ribbon_withZoom,prod_inv_distrib]
  have f (j) : A.atSlot j = A.filter (fun x => x.slot = j) := by ext; simp
  simp_rw [f]
  rw [prod_fiberwise_of_maps_to]
  exact fun _ hx => mem_image_of_mem _ hx

lemma Aligned.peg (h : q.Aligned s T) (d : q.d = c.totalDim) (n : T.Names)
    {F R A m} (a : TestWord F T.kit R A m) (p : A.Plain) :
    (q.scale s T).unit m = q.ribbon (A.pay.withZoom T.badgeZoom) *
      A.pay.unit q.gears s Badge.chip T.micro :=
  (h.sorted.testWord n a p).symm.trans (h.unit d (p.badges n a.valid))

end Fuel
end OAI.NumberTheory.Langlands.LatticeModifications
