module

public import OAI.NumberTheory.Transcendence.Geo.Ideal.Basic
public import OAI.NumberTheory.Transcendence.Geo.Proj.UnitOpen

/-! # Density of Cartier complements -/

public section

open Filter Topology
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme

universe u
variable {X : Scheme.{u}} {x : X} {s t : X.Raw}

open IdealSheafData

lemma IdealSheafData.QCAt.exists_pow_mul_mem {I : IdealFamily X} (h : QCAt x I)
    (hs : X.RegAt x s) (ht : X.RegAt x t)
    (he : ∀ᶠ y in 𝓝 x, IsUnit (s y) → t y ∈ I y) :
    ∃ n : ℕ, s x ^ n * t x ∈ I x := by
  obtain ⟨U, hx, hu⟩ := IdealSheafData.exists_affine_nhds
    (he.and (h.eventually.and (hs.eventually.and ht.eventually)))
  have rs : X.RegOn (U.1 : Set X) s := fun y hy ↦ (hu y hy).2.2.1
  have rt : X.RegOn (U.1 : Set X) t := fun y hy ↦ (hu y hy).2.2.2
  obtain ⟨n, hn⟩ := exists_power_mem_sections U.2.isCompact
    (fun y hy ↦ (hu y hy).2.1) rt.sectionOf rs.sectionOf (fun y hy ↦ by
      rw [rs.germOs_sectionOf, rt.germOs_sectionOf]
      exact (hu y hy).1)
  have := mem_sections.mp hn x hx
  rw [map_mul, map_pow, rs.germOs_sectionOf, rt.germOs_sectionOf] at this
  exact ⟨n, this⟩

lemma RegAt.exists_pow_mul_eq_zero (hs : X.RegAt x s) (ht : X.RegAt x t)
    (he : ∀ᶠ y in 𝓝 x, IsUnit (s y) → t y = 0) :
    ∃ n : ℕ, s x ^ n * t x = 0 := by
  obtain ⟨n, hn⟩ := ((⊥ : X.IdealSheafData).qcAt_stalk x).exists_pow_mul_mem hs ht
    (he.mono fun _ h hy ↦ by simp [h hy])
  exact ⟨n, by simpa using hn⟩

lemma RegAt.eq_zero_of_eventually (hs : X.RegAt x s) (ht : X.RegAt x t)
    (h : s x ∈ (X.Os x)⁰) (he : ∀ᶠ y in 𝓝 x, IsUnit (s y) → t y = 0) :
    t x = 0 := by
  obtain ⟨n, hn⟩ := hs.exists_pow_mul_eq_zero ht he
  exact (mul_cancel_left_mem_nonZeroDivisors (pow_mem h n)).mp (by rw [hn, mul_zero])

lemma RegAt.frequently_isUnit (hs : X.RegAt x s) (h : s x ∈ (X.Os x)⁰) :
    ∃ᶠ y in 𝓝 x, IsUnit (s y) :=
  fun hn ↦ one_ne_zero (hs.eq_zero_of_eventually (X.regAt_one _) h
    (hn.mono fun _ nh hy ↦ (nh hy).elim))

lemma RegAt.mem_closure_unitOpen (hs : X.RegAt x s) (h : s x ∈ (X.Os x)⁰) :
    x ∈ closure (X.unitOpen s : Set X) :=
  mem_closure_iff_frequently.mpr (((hs.frequently_isUnit h).and_eventually hs.eventually).mono
    fun _ hy ↦ hy.2.mem_unitOpen.mpr hy.1)

namespace IdealSheafData

variable {I : X.IdealSheafData}

lemma eq_zero_of_eventually {a : X.Os x} (ha : a ∈ (X.Os x)⁰) (hm : a ∈ I.stalk x)
    (ht : X.RegAt x t) (he : ∀ᶠ y in 𝓝 x, y ∉ I.support → t y = 0) :
    t x = 0 := by
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  apply hs.eq_zero_of_eventually ht ha
  filter_upwards [I.eventually_mem_stalk hs hm, he] with y hy ey unit
  exact ey (fun h ↦ (I.mem_support_iff_stalk_le.mp h hy) unit)

lemma mem_closure_compl {a : X.Os x} (ha : a ∈ (X.Os x)⁰) (hm : a ∈ I.stalk x) :
    x ∈ closure (I.support.compl : Set X) :=
  mem_closure_iff_frequently.mpr fun hn ↦
    one_ne_zero (eq_zero_of_eventually ha hm (X.regAt_one _)
      (hn.mono fun _ nh hy ↦ (nh hy).elim))

lemma IsCartier.dense_compl (h : I.IsCartier) :
    Dense (I.support.compl : Set X) := by
  intro x
  obtain ⟨a, ha, eq⟩ := h.exists_stalk x
  exact mem_closure_compl ha (by rw [eq]; exact Ideal.mem_span_singleton_self a)

end IdealSheafData
end AlgebraicGeometry.Scheme
