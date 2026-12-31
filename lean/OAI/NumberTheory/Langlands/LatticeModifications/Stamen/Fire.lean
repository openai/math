module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Coal
import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Interval
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-! Lighting a coal -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open PIT Iris Sponge Sweep Cuisine Supply Filter Spin Bench
open scoped Ac Topology

variable {I C : Type} {M : Machine I} {s : Station I} {l q : Lamps M}
  {m : I → Marker} {x y : Qty} {a b : ℝ} {X Y : Batch M.N}

variable [Serre.Available.{0}] {S T : Finset ℕ} {L R : Qty → ℝ} (D : Kiln s S T q L R)

variable {h : Hearth s.U q} (w : h.setting.Watts)
  [GeneralizedBooleanAlgebra C] {k : BeamTest l C} {o : C → ℝ → Plate q}
  {r : Recipe s.U q C} {wide : Qty → Prop} {Ω : C}

include D

private lemma fare {u} (l : Swell M (s.onSlots S) x X u m a)
    (hx : Fits s.U q X) {f : filament q} {z : ℝ}
    (hr : ∀ᶠ i in s.U.f, ∀ X, Reads (f i) z ((q i).eval X)) :
    rk (interval (fire h hx) (beamCast s.U _ f)) = z * (a * L x) := by
  erw [reads (s := h.setting) (wick h hx) _ (hr.mono fun _ p => p _),
    ← (len _).iso (peek h hx),D.pays.price l]

omit [GeneralizedBooleanAlgebra C] in
lemma Red.compare {t} (red : Red s.U k o t)
    {u} (l : Swell M (s.onSlots S) x X u m a)
    {x' X' u' m'} (l' : Swell M (s.onSlots S) x' X' u' m' a)
    {δ ε : ℝ} (pay : δ * L x' ≤ ε * L x)
    (hx : Fits s.U q X) (hx' : Fits s.U q X') :
    δ * rk (t.app (fire h hx')).range ≤ ε * rk (t.app (fire h hx)).range := by
  obtain ⟨d,f,j,c,rfl⟩ := red
  erw [← interval, ← interval, fare D (h := h) l hx c, fare D (h := h) l' hx' c, mul_left_comm δ,
    mul_left_comm ε,mul_left_comm δ,mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pay (swell_nonneg l))
    (div_nonneg j.positive.le (j.positive.le.trans j.le))

variable [ShadeTools] {H : Qty} {gross : ℚ → ℝ} {mass δ : ℝ}
    (e : Evaporates s o r wide Ω) (mark : ∀ᶠ i in s.U.f, (m i).For s.F ∧ s.Gate (m i))
    (beam : Beaming s S T H y k Ω gross mass δ)
    (cost : ∀ z : ℚ, 0 < z → gross z = L (z • H))

include D e mark beam cost

lemma fire_ray (coal : Coal M (s.onSlots T) (Slots.markers m T) y b Y) (pos : 0 < b) :
    ∃ hy, ∃ p : Bulb (wick h (x := Y) hy),
      Thread.wt p.lamp = 1 ∧ Thread.wt p.dress = (b * mass)⁻¹ ∧
      ∀ {t}, Red s.U k o t →
      ∀ z : ℚ, 0 < z → wide (z • H + y) →
      ∀ {a X}, Coal M (s.onSlots S) (Slots.markers m S) (z • H) a X →
        Warm w p δ t X (r.k (z • H + y) _ Ω) := by
  obtain ⟨_,right⟩ := coal.swell
  obtain ⟨B,py,⟨sy⟩⟩ := coal.fuel
  obtain ⟨g,hg,f⟩ := beam.atMarker m mark B py
  obtain ⟨p,l,dress,n⟩ := superpose h (D.pays'.fits right) sy pos (coal.mass sy) g hg
  refine ⟨_,p,l,dress,?_⟩
  rintro _ ⟨d,t,j,c,rfl⟩ z hz w' a X Xc
  obtain ⟨_,left⟩ := Xc.swell
  obtain ⟨A,x,⟨b'⟩⟩ := Xc.fuel
  have join := D.join mark left right
  have fresh := x.disjoint py.toNode D.bisects.disjoint
  refine ⟨D.pays.fits left,D.fits join,?_⟩
  erw [← interval, interval_beam (s := h.setting) (wick h (D.pays.fits left))]
  refine spark w j b' sy n fresh _ l (swell_nonneg left) (.of_forall fun i => (s.s i).unit_pos _)
    (Xc.mass b') ?_ (f z hz A x) (e w' join ?_ _)
  · rw [cost z hz, ← interval_beam]
    exact fare D left _ c
  · filter_upwards [fresh,x.plain,py.plain] with i hi hx hy j
    let lbl := (b' i).join (sy i) hi
    erw [lbl.only j,lbl.word_eq]
    exact hx.union hy

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
