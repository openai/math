module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Polish
public import OAI.NumberTheory.RankCircuits.XL.Gal.Chart
public import OAI.NumberTheory.RankCircuits.XL.Patch.WashFree
public import OAI.NumberTheory.RankCircuits.XL.Gal.Thin
public import OAI.NumberTheory.RankCircuits.XL.Gal.Spray

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


variable {p q : Nat.Primes} {ι : Type}
variable {G : Type} [Group G] [TopologicalSpace G] {χ : G →* ℤ_[p]ˣ} {r : Resid χ}

open Module Wash

instance spot_nonempty (G : Type) [Nonempty G] : Nonempty (Spot G) :=
  ⟨⟨Classical.ofNonempty, 0, 0⟩⟩

omit [Group G] [TopologicalSpace G] in
lemma spot_zero {d : G → Mat (ZMod p)} (h : ∀ s : Spot G, s.atMat d = 0) :
    d = 0 :=
  funext fun g => Matrix.ext fun i j => h ⟨g,i,j⟩

lemma Resid.finite_swing (r : Resid χ) : Finite r.swing.range :=
  Set.finite_range _

namespace Gauge

/-- No motion tangent on slices. -/
def Sharp (b : Gauge r) : Prop :=
  ∀ (c : Set (Lifting r)) d, d ∈ b.spray c → d ∈ r.swing.range → d = 0

/-- A transverse gauge exists, independent of chamber. -/
theorem exists_sharp [ContinuousMul G] [CompactSpace G] [BaireSpace G] (r : Resid χ) :
    ∃ b : Gauge r, b.Sharp := by
  have := r.finite_swing
  obtain ⟨s, hinj, hsurj⟩ := Thin.coordinates
    (fun u : Spot G => u.see.comp r.swing.range.subtype)
    (fun d h => Subtype.ext (spot_zero h))
  let t j : ℤ_[p] := ((s j).atMat r.rho).val
  have ht (j) : PadicInt.toZMod (t j) = (s j).atMat r.rho := by simp [t]
  have surj : Function.Surjective (fun x j => (s j).atMat (r.motion x)) := by
    intro z
    obtain ⟨⟨_, x, rfl⟩, e⟩ := hsurj z
    exact ⟨x.val,e⟩

  obtain ⟨b,hb⟩ := gauge_selector r s t ht surj
  refine ⟨b, fun c d hm hd => ?_⟩
  obtain ⟨ι, _, z, _, T, rfl⟩ := b.mem_spray.mp hm
  suffices (⟨T.jet,hd⟩ : r.swing.range) = 0 from congrArg Subtype.val this
  apply hinj
  funext j
  change (s j).atMat T.jet = 0
  exact (T.jet_tick (s j).g (s j).i (s j).j).match_d (T.ink_tick (t j)) (fun _ => hb ..)

lemma Sharp.add_inj {b : Gauge r} (h : b.Sharp) (c) :
    Function.Injective (fun x : b.spray c × r.swing.range => x.1.val + x.2.val) := by
  rintro ⟨d,x⟩ ⟨e,y⟩ (he : d.val + x.val = e.val + y.val)
  have he' : d.val - e.val = y.val - x.val := by
    rw [sub_eq_sub_iff_add_eq_add, he, add_comm]
  have hd := h c (d.val - e.val) (sub_mem d.property e.property)
    (he'.symm ▸ sub_mem y.property x.property)
  obtain rfl : d = e := Subtype.ext (sub_eq_zero.mp hd)
  exact Prod.ext rfl (Subtype.ext (add_left_cancel he))

lemma Sharp.thin {b : Gauge r} (h : b.Sharp) (c) {n : ℕ}
    (ht : Thin p (n+3) r.tangent) : Thin p (r.h0+n) (b.spray c) := by
  have hall : Thin p (n+3) (b.spray c × r.swing.range) :=
    ht.inj (fun x => ⟨_, add_mem (b.spray_le _ x.1.property) (r.swing_le x.2.property)⟩)
      (fun _ _ he => h.add_inj c (congrArg Subtype.val he))
  have := r.finite_swing
  have := r.swing_finrank
  exact hall.cancel (Thin.card_module p _).ge (by omega)

section

variable {r : LRes p q}

/-- Smooth criterion. -/
theorem chart_smooth (b : Gauge r) (c)
    (h : Thin p (r.h0 + (if q = p then 3 else 0)) (b.spray c)) :
    Nonempty (Chart b c) := by
  obtain ⟨s,hs⟩ := h.detect (fun u => (Spot.see u).comp (b.spray c).subtype)
    (fun _ hd => Subtype.ext (spot_zero hd))
  let t j : ℤ_[p] := ((s j).atMat r.rho).val
  let J := Fin (r.h0 + (if q = p then 3 else 0))
  refine ⟨{ Index := J
            Labels := J
            finiteIndex := inferInstance
            finiteLabels := inferInstance
            dim := Nat.card_fin _
            tone := Tone.free J
            clear := fun _ => Tone.clear_free J
            coord := fun j V => (s j).atMat (b.slice V).rho - ink p (t j)
            small := ?_
            generation := ?_
            ties := fun _ => ties_free .. }⟩
  · intro V _ j
    exact ((b.slice V).reduction (s j).g (s j).i (s j).j).near_ink
  · intro ι _ z hz R
    constructor
    · exact fun he j => R.sub_mem (he (s j).g (s j).i (s j).j) (sample_ink _ _)
    intro hall
    refine pool_test fun T hk => ?_
    have hm : T.jet ∈ b.spray c := b.mem_spray.mpr ⟨ι,inferInstance,z,hz,T,rfl⟩
    refine congrArg Subtype.val (hs ⟨_,hm⟩ (fun j => ?_))
    have htick := T.jet_tick (s j).g (s j).i (s j).j
    apply htick.zero_d
    apply hk
    refine ⟨htick.mem, ?_⟩
    let x i := (s j).atMat (b.slice (z i)).rho
    change x ∈ R
    rw [← sub_add_cancel x (fun _ => ink p (t j))]
    exact R.add_mem (hall j) (sample_ink _ _)

end
end Gauge

/-- The p-local chart claim for one residual representation. -/
def HasChart (r : LRes p p) : Prop :=
  ∃ b : Gauge r, Nonempty (Chart b Set.univ)

theorem HasChart.of_cocycles (r : LRes p p) (h : Thin p 6 r.cocycles) : HasChart r := by
  obtain ⟨b, hb⟩ := Gauge.exists_sharp r
  refine ⟨b, b.chart_smooth _ ?_⟩
  rw [ite_eq_left rfl]
  exact hb.thin _ (h.inj _ r.cocMap_injective)

end OAI.NumberTheory.RankCircuits.XL.Gal
