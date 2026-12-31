module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Factory
public import OAI.NumberTheory.Langlands.Reel.Phase

/-!
# Width-zero inverse color of a label
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S} {D : Hub}
    {X : Print K d D} {P : d.I ⊕ d.J → Param (galMask K S)} {w : d.Wire D.K}
    {m : Modulation S}

open Function LieQuotient

open Classical in
/-- Lift the inverse color to `S`. Locally constant. -/
def color (X : Print K d D) (l : X.C.base.G) : S :=
  if h : artin K (X.C.F 0) ≤ X.C.base then
    invFun (fun g : S => (X.C.F 0).proj g) (toArtin h l⁻¹)
  else 1

namespace Sound

variable (h : X.Sound P w m)
include h

theorem lc_color : IsLocallyConstant X.color := by
  have : IsLocallyConstant (fun l => toArtin h.cover l⁻¹) :=
    fun s => (isOpen_discrete s).preimage ((map_continuous (toArtin h.cover)).comp continuous_inv)
  rw [show X.color = _ from funext fun _ => dite_eq_left h.cover]
  exact this.comp (invFun (fun g : S => (X.C.F 0).proj g))

lemma paint_proj (a : K) :
    X.C.paint (X.C.base.proj a) = 1 ↔ a ∈ galMask K S := by
  rw [Reel.paint_proj, GalCompact.artin_apply, h.mask]
  exact Iff.rfl

lemma color_proj (a : galMask K S) :
    (X.C.F 0).proj (X.color ((X.C.base.proj a)⁻¹)) =
      (X.C.F 0).proj (galMask.gal K S a) := by
  rw [color, dite_eq_left h.cover, inv_inv, toArtin_proj]
  exact invFun_eq (f := fun g : S => (X.C.F 0).proj g) ⟨galMask.gal K S a, rfl⟩

lemma record_color {k} (z : TimeGroup (X.C.G k))
    (hz : X.C.paint (X.C.blur k z).2 = 1) :
    ∃ g : S, (X.C.F k).proj g = X.C.record k z ∧
      (X.C.F 0).proj g = (X.C.F 0).proj (X.color (X.C.blur k z).2) := by
  obtain ⟨a, ha⟩ := (X.C.q k).proj_surjective z.2⁻¹
  have he : (X.C.blur k z).2 = (X.C.base.proj a)⁻¹ := by
    rw [← X.C.tr_proj k, ha, map_inv, inv_inv]
    rfl
  rw [he, map_inv, inv_eq_one, h.paint_proj] at hz
  rw [he]
  refine ⟨_, ?_, (h.color_proj ⟨a, hz⟩).symm⟩
  rw [Reel.record, ← map_inv, ← ha, X.C.label_proj]
  rfl

lemma proj_zero {k} {g g' : S} (hg : (X.C.F k).proj g = (X.C.F k).proj g') :
    (X.C.F 0).proj g = (X.C.F 0).proj g' := by
  simpa using congrArg (GField.res (h.quality.initial k)) hg

omit h in
private lemma buffer_eq {x y : D.K} {z : ℂ}
    (hx : Buffered D x z) (hy : Buffered D y z) : x = y := by
  rcases hx with ⟨a,rfl,rfl⟩
  rcases hy with ⟨b,rfl,he⟩
  rw [D.active_injective he]

lemma wire_desc {g g' : S} (hg : (X.C.F 0).proj g = (X.C.F 0).proj g') (p : Bool) :
    w.α p g = w.α p g' ∧ w.β p g = w.β p g' := by
  obtain ⟨hx, hy, -⟩ := h.desc hg
  have hue (p) : d.wave p g = d.wave p g' := by
    funext i
    simp only [ProbeData.wave, hx, hy]
  constructor
  · funext i
    apply buffer_eq (h.cold p g i)
    unfold ProbeData.coldCoeff ProbeData.coldScalar
    rw [hue]
    exact h.cold _ _ _
  · funext i
    apply buffer_eq (h.hot p g i)
    unfold ProbeData.hotCoeff ProbeData.hotScalar
    simp_rw [hue]
    exact h.hot _ _ _

end Sound
end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print
