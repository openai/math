module

public import OAI.NumberTheory.Langlands.BLine.Harm
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.BLine.Trap

/-!
# A low-cost harmonic penalty

A version of the trap lemma for calculus:jensen. We have good
samples in a collar of a box. Near each good sample a small
penalty suffices in a comparison; in the whole region a fixed large
penalty suffices. Catch most harmonic measure near good samples.
There is now a *harmonic* penalty, small at center, which suffices
near each point of the new boundary. Only finitely many samples
are needed.
-/

public section

namespace OAI.NumberTheory.Langlands.Jensen.Power

open BLine Filter Topology Set

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [IsAlgClosed K] [CompleteSpace K]

lemma barrier {b B : Box K} (hb : b.set ⊆ interior B.set) {x : K} (hx : pt x ∈ b.set)
    {Z : Set K} (hz : ∀ p ∈ b.bd, Z ∈ p.cn)
    {δ H : ℝ} (hδ : 0 < δ) (hH : 0 < H)
    {R : ℝ → K → K → Prop}
    (hsmall : ∀ z ∈ Z, ∀ᶠ y in 𝓝 z, R (δ/4) z y)
    (hlarge : ∀ p ∈ B.bd, ∀ z ∈ Z, ∀ᶠ y in p.cn, R H z y) :
    ∃ c : Box K, pt x ∈ c.set ∧ c.set ⊆ B.set ∧
    ∃ f, HarmOn c.set f ∧ f x ≤ δ ∧
    ∃ t : Finset K, t.Nonempty ∧ (t : Set K) ⊆ Z ∧
      ∀ p ∈ c.bd, ∀ᶠ y in p.cn, ∃ z ∈ t, ∃ d ≤ f y, R d z y := by
  classical
  have stay (A : Set K) (p : BLine K) (ha : A ∈ p.cn) :
      ∀ᶠ q in 𝓝 p, A ∈ q.cn := by
    obtain ⟨s, hs, h⟩ := ha
    exact (eventually_eventually_nhds.mpr hs).mono fun q hq => ⟨s, hq, h⟩
  let U := {p : BLine K | Z ∈ p.cn}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr (stay Z)
  obtain ⟨C, -, hp, hsub, h⟩ :=
    Box.exists_trap hb hx hU (fun _ h => hz _ h)
      (div_pos (half_pos hδ) hH)
  let V := {p : BLine K | ∃ z ∈ Z, ∀ᶠ y in p.cn, R (δ/4) z y}
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    rintro p ⟨z,hz,h⟩
    exact (stay {y | R (δ/4) z y} p h).mono fun q hq => ⟨z,hz,hq⟩
  have hcv : C ⊆ V := by
    intro p hp'
    obtain ⟨z,rfl⟩ := hp hp'
    have hz' : Z ∈ (pt z).cn := (hsub hp').1
    rw [cn_pt] at hz'
    have hz'' := mem_of_mem_nhds hz'
    exact ⟨z,hz'', cn_pt z ▸ hsmall z hz''⟩
  obtain ⟨c, hcx, hc, hb', hw⟩ := h V hV hcv
  have hcx := interior_subset hcx
  let φ := fun p => if p ∈ B.bd then δ/2 + H else δ/2
  have hf := c.harmOn_interp φ

  refine ⟨c, hcx, hc, c.interp φ, hf, ?_, ?_⟩
  · rw [← (hf _ hcx).extend_pt, c.extend_interp φ hcx]
    exact (Box.avg_le_mass (u := φ) (r := δ/2) hcx hH.le hw
      (fun p _ h => by simp [φ,h]) (fun p _ h => by simp [φ,h])).trans
      (by rw [div_mul_cancel₀ _ hH.ne', add_halves])
  · have aux (p) (hp : p ∈ c.bd) :
        ∃ z ∈ Z, ∀ᶠ y in p.cn, ∃ d ≤ c.interp φ y, R d z y := by
      have hh := (hf p (c.bd_subset hp)).tendsto
      rw [c.extend_interp_of_mem_bd _ hp] at hh
      by_cases he : p ∈ B.bd
      · obtain ⟨z, hz⟩ := Filter.nonempty_of_mem (hz b.outer.g (b.mem_bd.mpr (.inl rfl)))
        refine ⟨z, hz, ?_⟩
        have hle : H < φ p := by simp [φ, he, hδ]
        filter_upwards [hh.eventually (lt_mem_nhds hle), hlarge p he z hz] with y hy h
        exact ⟨H, hy.le, h⟩
      · obtain ⟨z, hz, h⟩ := (hb' hp).resolve_left he
        refine ⟨z, hz, ?_⟩
        have hle : δ/4 < φ p := by simp [φ, he]; linarith
        filter_upwards [hh.eventually (lt_mem_nhds hle), h] with y hy hy'
        exact ⟨δ/4, hy.le, hy'⟩

    choose! z hz hz' using aux
    refine ⟨c.bd.image z, Finset.Nonempty.image ⟨c.outer.g, c.mem_bd.mpr (.inl rfl)⟩ z, ?_, ?_⟩
    · intro a ha
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
      exact hz p hp
    · intro p hp
      exact (hz' p hp).mono fun _ h => ⟨z p, Finset.mem_image_of_mem z hp, h⟩

end OAI.NumberTheory.Langlands.Jensen.Power
