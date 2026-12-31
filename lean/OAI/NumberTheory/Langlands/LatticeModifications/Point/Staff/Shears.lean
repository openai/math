module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Material
public import OAI.NumberTheory.Langlands.LatticeModifications.Crochet.Equalizer

/-! # Study launches and their width approximation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open Filter _root_.Topology Wall FieldSetup Pie

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {I : Type} (s : Study l I)

abbrev B := Option (M s).Atom

def deskPanel :
    (((g s).shape (g s).base).Panel → ℝ) ≃ₗ[ℝ] (S.clock.Panel → ℝ) where
  toFun v i := v (((g s).panel (g s).base).symm ((), i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w j := w ((g s).panel (g s).base j).2
  left_inv v := by
    funext j
    exact congrArg v (((g s).panel (g s).base).symm_apply_apply j)
  right_inv w := by
    funext i
    exact congrArg (fun v => w v.2) (((g s).panel (g s).base).apply_symm_apply ((),i))

def chair (m : (M s).Atom) : S.clock.Panel → ℝ := by
  refine Marks.casesAtom _ m ?_ (by intro h; cases h)
  rintro ⟨b,hb⟩
  have e : b = false := Finset.mem_singleton.mp hb
  subst b
  intro i w
  exact deskPanel s (((g s).shape (g s).base).deskMask () ((s.shape.profile false).seat w))

set_option backward.isDefEq.respectTransparency.types false in
def notch : ((dyes s).Socket → ℝ) →ₗ[ℝ] (S.clock.Panel → ℝ) :=
  (tally (chair s)).comp ((dyes s).hope p)

lemma notch_x : notch s (x s) = target s := by
  change tally (chair s) ((dyes s).hope p ((dyes s).full _)) = _

  let hn := (g s).neutral () false
  rw [Crochet.calibrate_one _ (good s) hn (deskPanel s).toLinearMap _ (fun _ _ => rfl)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [one_smul, LinearEquiv.coe_coe, ← LinearEquiv.eq_symm_apply]
  rfl

abbrev Dye := B s → (M s).Atom → ℝ
abbrev Goal (χ : Dye s) := (dyes s).Simplex p χ (x s)

lemma goal : ∃ χ, Goal s χ := (good s).simplex (xpos s)

structure Cut where
  y : (dyes s).Socket → ℝ
  m : B s → ℝ

structure Sewn (χ : Dye s) (c : Cut s) (ε : ℝ) : Prop where
  mix : (dyes s).Blend p χ c.y c.m
  openup (k) : c.y k ∈ Set.Icc ((1 - ε) * x s k) ((1 - ε/3) * x s k)
  loose : (g s).Prism () false (target s - notch s c.y)
  warm : (g s).Prism () false (notch s c.y - (1-ε) • target s)

lemma sew {χ} (h : Goal s χ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ c, Sewn s χ c ε := by
  have ht : Tendsto (fun ε : ℝ => ε / 3) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_id'.div_const (3:ℝ)).tendsto 0))
    · filter_upwards [self_mem_nhdsWithin] with e he
      change 0 < e / 3
      exact div_pos he (by norm_num)
  filter_upwards [ht.eventually h.surrounds, self_mem_nhdsWithin] with ε h' hp

  change 0 < ε at hp
  let t := 1 - 2 * (ε/3)
  have ha : ∀ᶠ y in 𝓝 (t • x s), (g s).Prism () false (target s - notch s y) := by
    apply (tendsto_const_nhds.sub ((notch s).continuous_of_finiteDimensional.tendsto _)).eventually
    apply Rise.Prism.eventually
    rw [map_smul, notch_x, show target s - t • target s = (1 - t) • target s by
      rw [sub_smul _ t, one_smul]]
    exact (prism s).smul (by dsimp [t]; linarith)
  have hb : ∀ᶠ y in 𝓝 (t • x s), (g s).Prism () false (notch s y - (1-ε) • target s) := by
    apply (((notch s).continuous_of_finiteDimensional.tendsto _).sub tendsto_const_nhds).eventually
    apply Rise.Prism.eventually
    rw [map_smul, notch_x, ← sub_smul]
    exact (prism s).smul (by dsimp [t]; linarith)
  obtain ⟨y, ⟨hy,m,hm⟩, h₁,h₂⟩ := (h'.and_eventually (ha.and hb)).exists
  rw [show 3 * (ε/3) = ε by ring] at hy
  exact ⟨⟨y,m⟩, hm, hy, h₁,h₂⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
