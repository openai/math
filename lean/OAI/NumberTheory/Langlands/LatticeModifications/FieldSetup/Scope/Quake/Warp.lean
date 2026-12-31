module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Grip
public import OAI.NumberTheory.Langlands.Cyc.Spring
import OAI.NumberTheory.Langlands.Cyc.CycloBase

/-!
# Chamber extension of quake pairs and their perturbations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake


open Cyc

private lemma scale_native {n : ℕ} {E : Type} {P : Profile n E}
    {f : P.BoxIdx → ℝ} {p w : ℝ} (h : Profile.Native p f) (hw : 0 < w) :
    Profile.Native p (fun i => w * f i) where
  pos i := mul_pos hw (h.pos i)
  leg i := mul_le_mul_of_nonneg_left (h.leg i) hw.le
  cut := (mul_le_mul_of_nonneg_left h.cut hw.le).trans_eq (mul_left_comm ..)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
  {actual : ℤ → S.clock.Panel → StringTag p} {dc : ℝ}

namespace Engine
local notation "o" => Cyc.base p 0
local notation "ι" => algebraMap (AinfC p) (FrameC p)

def depth (e : Engine a actual dc) (x : K p) : ℝ := e.c * min (Cyc.v o) (Cyc.v x)

lemma depth_pos (e : Engine a actual dc) {x : K p} (hx : Good x) : 0 < e.depth x :=
  mul_pos e.positive (lt_min (good_base _ _).vpos hx.vpos)

lemma depth_ge (e : Engine a actual dc) {x : K p} (hx : Cyc.v o ≤ Cyc.v x) :
    dc ≤ e.depth x := by
  unfold depth; rw [min_eq_left hx]; exact e.retains

/-- Baseline and any individual box perturbations can be extended to a
regular family over the chamber. -/
theorem warp (hLaw : DeformLaw) (e : Engine a actual dc)
    {Z : Type} {x : Z → K p} {z₀ : Z} {r : Subring (Z → FrameC p)}
    (hr : UniformRing r) (hl : HasLinear r x) (hB : (fun z => ι (Cyc.B (x z))) ∈ r)
    {T δ D} {target : Set (K p)}
    (H : Chamber (x z₀) target T δ D)
    (hz : x z₀ = o) (hx : ∀ z, BLine.pt (x z) ∈ H.openSet)
    (L : (a.play l (actual 0)).Pair) :
    let w := fun z => H.width (BLine.pt (x z))
    ∃ P : ∀ z, (a.play l (e.tag (x z))).Pair,
      RegularPairs r P ∧
      (∀ d, Grip d L (P z₀)) ∧
      (∀ z, Grip (e.depth (x z)) L (P z)) ∧
      ∀ f g, Profile.Native (p : ℝ) f → Profile.Native (p : ℝ) g →
      (∃ u > 0, ∀ i, u ≤ g i) → (∀ i, g i < f i) →
      a.Ordinary → ∀ L', Box (fun i => T * f i) L L' →
        ∃ P', RegularPairs r P' ∧
          (∀ d, Grip d L' (P' z₀)) ∧
          (∃ d > 0, ∀ z, Grip d L' (P' z)) ∧
          ∀ z, Box (fun i => w z * g i) (P z) (P' z) := by
  intro w

  have ass i : Associated (actual 0 i).α (e.tag (x z₀) i).α := by
    rw [hz]
    exact (e.assoc 0 i).symm
  obtain ⟨b, bp, hb⟩ := H.banded
  have vb z := (pt_mem_band bp.le).mp (hb (hx z))
  have good z := (vb z).1
  let d z := e.depth (x z)
  have qle z : b ≤ min (Cyc.v o) (Cyc.v (x z)) :=
    le_min (by rw [← hz]; exact (vb z₀).2.le) (vb z).2.le
  have ht : RegularTags r (fun z => e.tag (x z)) z₀ d := by
    refine Motif.regularTags hr (fun z => (good z).disk) hB e.supports e.positive
      ⟨b, bp, qle⟩ (fun z => ?_)
    rw [← hz, ← sub_sub_sub_cancel_right _ _ (p.val : AinfC p)]
    exact sub_mem (ideal_anti (min_le_left ..) (good z₀).tall)
      (ideal_anti (min_le_right ..) (good z).tall)
  obtain ⟨L₀, gL⟩ := grip_of_assoc ass L
  obtain ⟨P, hP, can⟩ := hLaw hr ht e.concord (fun z => e.freeze _ _) L₀
  refine ⟨P, hP.toRegularPairs, by rw [hP.center]; exact gL,
    fun z => (gL _).trans ⟨hP.touch z, ht.contact z⟩, ?_⟩
  rintro f g hf hg ⟨u, up, hu⟩ hgf ord L' hb
  obtain ⟨L₁, gL'⟩ := grip_of_assoc ass L'
  obtain ⟨d₁, d₁p, hd₁⟩ := ht.deep
  obtain ⟨v, vp, _, hv⟩ := H.bounded
  let D' := min d₁ (v*u)
  have D'p : 0 < D' := lt_min d₁p (mul_pos vp up)
  have Dd z : D' ≤ d z := (min_le_left ..).trans (hd₁ z)
  have wp z : 0 < w z := vp.trans (hv _ (hx z)).1
  have Dg z i : D' ≤ w z * g i :=
    (min_le_right ..).trans (mul_le_mul (hv _ (hx z)).1.le (hu i) up.le (wp z).le)
  have hT : 0 < T := (wp z₀).trans_eq H.center
  have hs : Stretch r z₀ d (fun i => T * f i) (fun z i => w z * g i) (fun _ => D') :=
    ⟨scale_native hf hT, fun z => scale_native hg (wp z), ⟨_, D'p, fun _ => le_rfl⟩,
      Dd, Dg, fun _ => Dg _, fun i _ => H.interpolate hr hx hl (hg.pos i).le (hgf i)⟩
  obtain ⟨P', hP', box⟩ := can ord _ _ _ hs L₁
    (by rw [hP.center]; exact hb.transfer (fun _ => gL _) (fun _ => gL' _))
  exact ⟨P', hP'.toRegularPairs, by rw [hP'.center]; exact gL',
    ⟨_, D'p, fun z => (gL' _).trans ⟨hP'.touch z, (ht.contact z).mono (Dd z)⟩⟩, box⟩

end Engine

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
