module

public import OAI.RepresentationTheory.Langlands.Mirabolic.Row
public import OAI.Topology.Langlands.CompactOpen

/-!
# Germs of smooth distributions on row space

A linear functional on row tests, invariant under some open subgroup
of GL, has constant density near the last basis vector. Choose a linear
functional `germ` extracting that density (arbitrarily extended to
nonsmooth distributions). It kills distributions vanishing near the point.
-/

@[expose] public section
noncomputable section

open Filter Function Set Topology
open scoped Matrix

namespace OAI.RepresentationTheory.Langlands.Mirabolic

open NumberTheory.Langlands Topology.Langlands

open MGL

variable {K : Type} [NontriviallyNormedField K] {m : ℕ}

/-- Distributions vanishing near last basis vector. -/
def germKer : Submodule ℂ (Distn m K) where
  carrier := {D | ∃ s ∈ 𝓝 (eLast m K), ∀ Φ : tests m K, support Φ.val ⊆ s → D Φ = 0}
  zero_mem' := ⟨univ, univ_mem, fun _ _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨s,hs,h⟩ ⟨t,ht,g⟩
    exact ⟨_,inter_mem hs ht, fun Φ hΦ => by
      rw [LinearMap.add_apply,h Φ (hΦ.trans inter_subset_left),
        g Φ (hΦ.trans inter_subset_right),add_zero]⟩
  smul_mem' := by
    rintro c _ ⟨s,hs,h⟩
    exact ⟨s,hs,fun Φ hΦ => by rw [LinearMap.smul_apply,h Φ hΦ,smul_zero]⟩

variable [LocalFld K]

lemma nu_ne (s : ℂ) (g : MGL m K) : nu s g ≠ 0 := Units.ne_zero _

lemma nu_add (s t : ℂ) (g : MGL m K) :
    nu (s+t) g = nu s g * nu t g := by rw [nu, LocalChar.normPow_add]; rfl

lemma nu_neg (s : ℂ) (g : MGL m K) :
    nu (-s) g = (nu s g)⁻¹ := by rw [nu, LocalChar.normPow_neg]; rfl

variable [IsUltrametricDist K]

lemma eventually_nu (s : ℂ) :
    ∀ᶠ g : MGL m K in 𝓝 1, nu s g = 1 := by
  let χ := BZ.detChar (n := m) (.normPow K s)
  filter_upwards [eventually_eq_one_char χ] with g hg
  exact congrArg Units.val hg

variable [Geometry K]
open Geometry

lemma exists_germ : ∃ f : (Distn m K) →ₗ[ℂ] ℂ,
    f vol = 1 ∧ ∀ D ∈ germKer, f D = 0 := by
  have h : germKer.mkQ (vol : Distn m K) ≠ 0 := by
    intro e
    obtain ⟨s,hs,h⟩ := (Submodule.Quotient.mk_eq_zero germKer).mp e
    obtain ⟨C,hc,ho,hx,hsub⟩ := get_clopen hs
    exact vol_unit hc ho.isOpen ⟨_,hx⟩ (h _ (by rwa [support_testUnit]))
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℂ h
  refine ⟨f.comp germKer.mkQ, hf, fun D hD => ?_⟩
  have e : germKer.mkQ D = 0 := (Submodule.Quotient.mk_eq_zero germKer).mpr hD
  rw [LinearMap.comp_apply,e,map_zero]

def germ : Distn m K →ₗ[ℂ] ℂ := exists_germ.choose

lemma germ_vol : germ (vol : Distn m K) = 1 := exists_germ.choose_spec.1

lemma germ_eq {D E : Distn m K} {s} (hs : s ∈ 𝓝 (eLast m K))
    (h : ∀ Φ : tests m K, support Φ.val ⊆ s → D Φ = E Φ) :
    germ D = germ E := by
  rw [← sub_eq_zero, ← map_sub]
  exact exists_germ.choose_spec.2 _ ⟨s,hs,fun Φ hΦ => by
    rw [LinearMap.sub_apply,h _ hΦ,sub_self]⟩

lemma germ_density {D : Distn m K} {c : ℂ} {s} (hs : s ∈ 𝓝 (eLast m K))
    (h : ∀ Φ : tests m K, support Φ.val ⊆ s → D Φ = c * vol Φ) :
    germ D = c := by
  have := germ_eq (E := c • vol) hs h
  rwa [map_smul,germ_vol,smul_eq_mul,mul_one] at this

omit [LocalFld K] [IsUltrametricDist K] [Geometry K] in
private lemma invariant_zero {D : Distn m K} {H : Subgroup (MGL m K)}
    (hH : IsCompact (H : Set (MGL m K)))
    {s} (hs : s = lastRow '' (H : Set (MGL m K)))
    (hi : ∀ g ∈ H, ∀ Φ, D (move g Φ) = D Φ)
    (hc : IsCompact s) (ho : IsOpen s)
    (hz : D (testUnit hc ho) = 0)
    (Φ : tests m K) (hΦ : support Φ.val ⊆ s) : D Φ = 0 := by
  classical
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH
  have hf : (range (fun g : H => move g.val Φ)).Finite :=
    ((lc_move Φ).comp_continuous continuous_subtype_val).range_finite
  let A := hf.toFinset
  have mem (φ) : φ ∈ A ↔ ∃ g : H, move g.val Φ = φ := hf.mem_toFinset
  have closed (g) (hg : g ∈ H) (φ) (h : φ ∈ A) : move g φ ∈ A := by
    obtain ⟨k,rfl⟩ := (mem _).mp h
    exact (mem _).mpr ⟨⟨_,H.mul_mem hg k.2⟩, move_mul ..⟩
  let Ψ := ∑ φ ∈ A, φ
  have inv (g) (hg : g ∈ H) : move g Ψ = Ψ := by
    dsimp only [Ψ]
    rw [map_sum]
    exact Finset.sum_bij' (fun φ _ => move g φ) (fun φ _ => move g⁻¹ φ)
      (closed g hg) (closed _ (H.inv_mem hg))
      (fun φ _ => by rw [← move_mul,inv_mul_cancel,move_one])
      (fun φ _ => by rw [← move_mul,mul_inv_cancel,move_one]) (fun _ _ => rfl)
  have e : Ψ = Ψ.val (eLast m K) • testUnit hc ho := by
    apply Subtype.ext
    funext x
    change Ψ.val x = _ * s.indicator 1 x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
      rw [hs] at hx
      obtain ⟨g,hg,rfl⟩ := hx
      change (move g Ψ).val (eLast m K) = _
      rw [inv _ hg]
    · rw [indicator_of_notMem hx,mul_zero]
      dsimp only [Ψ]
      rw [Submodule.coe_sum,Finset.sum_apply]
      refine Finset.sum_eq_zero fun φ hφ => ?_
      obtain ⟨g,rfl⟩ := (mem _).mp hφ
      rw [move_apply]
      by_contra he
      have hy := hΦ he
      rw [hs] at hy hx
      obtain ⟨k,hk,h⟩ := hy
      refine hx ⟨_,H.mul_mem hk (H.inv_mem g.2), ?_⟩
      rw [lastRow_mul,h]
      change act (act x g.val) g.val⁻¹ = x
      simp [act_act]
  have hsum : (A.card : ℂ) * D Φ = 0 := calc
    _ = ∑ _φ ∈ A, D Φ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = D Ψ := by
      dsimp only [Ψ]
      rw [map_sum]
      refine Finset.sum_congr rfl fun φ h => ?_
      obtain ⟨g,rfl⟩ := (mem _).mp h
      rw [hi _ g.2]
    _ = 0 := by rw [e,map_smul,hz,smul_zero]
  have hp : A.card ≠ 0 := Finset.card_ne_zero.mpr ⟨_,(mem _).mpr ⟨1,rfl⟩⟩
  exact (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast hp)

lemma density (D : Distn m K)
    (h : ∀ᶠ g : MGL m K in 𝓝 1, ∀ Φ, D (move g Φ) = D Φ) :
    ∃ s ∈ 𝓝 (eLast m K), ∀ Φ : tests m K, support Φ.val ⊆ s → D Φ = germ D * vol Φ := by
  obtain ⟨H,hH,hsub⟩ := exists_isCO_le (h.and (eventually_nu (-1)))
  let s := lastRow '' (H : Set (MGL m K))
  have hx : eLast m K ∈ s := ⟨1,H.one_mem,lastRow_one⟩
  have hc : IsCompact s := hH.isCompact.image continuous_lastRow
  have ho : IsOpen s := open_last _ hH.isOpen
  let f := testUnit hc ho
  let c := D f / vol f
  have hz : (D - c • vol : Distn m K) f = 0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ (vol_unit hc ho ⟨_,hx⟩)).symm
  have hi : ∀ g ∈ H, ∀ Φ, (D - c • vol : Distn m K) (move g Φ) = (D - c • vol : Distn m K) Φ := by
    intro g hg Φ
    obtain ⟨e,hn⟩ := hsub hg
    simp only [LinearMap.sub_apply,e,LinearMap.smul_apply,vol_move,hn,one_mul]
  have he : ∀ Φ : tests m K, support Φ.val ⊆ s → D Φ = c * vol Φ :=
    fun Φ hΦ => sub_eq_zero.mp (invariant_zero hH.isCompact rfl hi hc ho hz Φ hΦ)
  refine ⟨s,ho.mem_nhds hx,?_⟩
  rwa [germ_density (ho.mem_nhds hx) he]

end OAI.RepresentationTheory.Langlands.Mirabolic
