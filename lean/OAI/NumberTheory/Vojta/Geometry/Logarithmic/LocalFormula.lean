module

public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Volume

/-! # Dlog local generator formula -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ Sp k}
    {n : ℕ} {D : Set X} {x : X}

namespace SmoothN

open cotangent KaehlerDifferential

lemma volume_det (h : SmoothN π n) (x : X) :
    letI := (π.spOs x).toAlgebra
    ∃ (b : Module.Basis (Fin n) (X.Os x) Ω[X.Os x⁄k]) (c : X.Os x),
      IsUnit c ∧ ∀ z, h.volume x z = c * b.det (KaehlerDifferential.D k (X.Os x) ∘ z) := by
  let := (π.spOs x).toAlgebra
  have hh (a : k) : dx π x (π.spOs x a) = 0 := by
    have e := π.comp_spCoord (𝟙 _) a
    rw [Category.comp_id] at e
    rw [π.spOs_apply, e, π.rawMap_apply, dx_rel]
  obtain ⟨u, hu⟩ : ∃ u : Ω[X.Os x⁄k] →ₗ[X.Os x] cotangent π x,
      ∀ a, u (KaehlerDifferential.D k (X.Os x) a) = dx π x a :=
    Diff.exists_ofKaehler (B := X.Os x) (A := k) (E := (family π).diff.stalk x) hh
  obtain ⟨z, hz⟩ := h.exists_chart x
  have hc := (Sp.chart_iff.mp hz).2
  rw [π.pt_ptOs_sp, Sp.toRingHom_pt] at hc
  change (algebraMap k (X.Os x)).FormalChart z at hc
  let w := (h.cot.volume x).compLinearMap u
  have he (t) : w (KaehlerDifferential.D k (X.Os x) ∘ t) = h.volume x t :=
    congrArg (h.cot.volume x) (funext fun i => hu (t i))
  refine ⟨hc.basis, w hc.basis, ?_, ?_⟩
  · have : ⇑hc.basis = KaehlerDifferential.D k (X.Os x) ∘ z :=
      funext hc.basis_apply
    rw [this, he]
    exact h.volume_chart hz
  · intro t
    rw [← he]
    exact DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det hc.basis w) _

open Topology Filter LineBundle

lemma frame_log (h : SmoothN π n) (hc : (boundaryIdeal D).IsCartier) (z : Fin n → X.Raw)
    (hz : ∀ i, X.RegAt x (z i)) (c : IsLogChart π D x (fun i => z i x)) :
    ∃ u : X.Rawˣ, (logCanonical π D).RegAt x u.val ∧ ∀ᶠ y in 𝓝 x,
      (∏ i, z i y) * u.val y = h.volume y (fun i => z i y) * boundarySection D y := by
  let v : X.Raw := fun y => h.volume y (fun i => z i y)
  have hv : (canonical π).RegAt x v :=
    h.cot.regAt_volume fun i => regAt_dx π (hz i)
  obtain ⟨a, ha⟩ := (c.associated hc).symm
  obtain ⟨u, hu, e⟩ := exists_unit_frame (logCanonical π D)
    ((h.volume_chart c.chart).mul a.isUnit)
  have ht : X.RegAt x (∏ i, z i) := (X.regAtSubring x).prod_mem fun _ _ => hz _
  have htu : (logCanonical π D).RegAt x ((∏ i, z i) * u.val) :=
    ht.smul (M := (logCanonical π D).toMod) hu
  refine ⟨u, hu, ?_⟩
  have he : ((∏ i, z i) * u.val) x = (v * boundarySection D) x := by
    rw [Pi.mul_apply, Pi.mul_apply, e, Finset.prod_apply, ← ha, mul_left_comm]
  filter_upwards [Sheets.RegAt.eventuallyEq htu (hv.mul ((cuts_boundary hc).reg x)) he] with y hy
  rw [← Finset.prod_apply]
  exact hy

variable [IsIntegral X]

def genericVolume (h : SmoothN π n) (z : Fin n → X.Fn) : X.Fn :=
  h.volume (genericPoint X) z

lemma genericVolume_det (h : SmoothN π n) :
    letI := π.spFn.toAlgebra
    ∃ (b : Module.Basis (Fin n) X.Fn Ω[X.Fn⁄k]) (c : X.Fn),
      IsUnit c ∧ ∀ z, h.genericVolume z =
        c * b.det (KaehlerDifferential.D k X.Fn ∘ z) :=
  h.volume_det (genericPoint X)

lemma frame_atGen (h : SmoothN π n) (hc : (boundaryIdeal D).IsCartier)
    {z : Fin n → X.Os x} (c : IsLogChart π D x z) :
    ∃ u : X.Rawˣ, (logCanonical π D).RegAt x u.val ∧
      (∏ i, X.toFn x (z i)) * X.atGen u.val =
        h.genericVolume (X.toFn x ∘ z) * X.atGen (boundarySection D) := by
  choose s hs e using fun i => X.exists_regAt (z i)
  obtain rfl : z = (fun i => s i x) := (funext e).symm
  obtain ⟨u, hu, he⟩ := h.frame_log hc s hs c
  refine ⟨u, hu, ?_⟩
  simp only [Function.comp_def, (hs _).toFn]
  have hg : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  exact (he.filter_mono hg).self_of_nhds

end SmoothN

theorem chartGeneratorThm : ChartGeneratorThm := by
  intro k _ X _ π D h
  let := π.spFn.toAlgebra
  have := h.smooth
  obtain ⟨n, e⟩ := constRdim π
  have hn : SmoothN π n := ⟨h.smooth, e⟩
  obtain ⟨b, c, hc, hb⟩ := hn.genericVolume_det
  have hd : X.atGen (boundarySection D) ≠ 0 :=
    nonZeroDivisors.ne_zero ((cuts_boundary h.isCartier).regular h.isCartier (genericPoint X))
  refine ⟨n, b, _, e, mul_ne_zero hd hc.ne_zero, ?_⟩
  intro x z hz
  obtain ⟨u, hu, he⟩ := hn.frame_atGen h.isCartier hz
  refine ⟨u, hu, ?_⟩
  rw [hb] at he
  rw [b.det.map_smul_univ, Finset.prod_inv_distrib, smul_eq_mul, mul_left_comm,
    eq_inv_mul_iff_mul_eq₀ (Finset.prod_ne_zero_iff.mpr (fun i _ => hz.toFn_ne_zero i)),
    he, mul_comm _ (X.atGen _), ← mul_assoc]
  rfl

end OAI.NumberTheory.Vojta.Geometry
