module

public import OAI.NumberTheory.Transcendence.Exponential.Peak.Menu
public import OAI.NumberTheory.Transcendence.Exponential.Peak.Link
public import OAI.NumberTheory.Transcendence.Exponential.Transport.Adapter

/-! # The p-adic adapter

We match the finite menu of dagger bridges to the division grids.
The only extra ingredient for `HasAdapter` beyond this file is the
height estimate. -/

public section

open AlgebraicGeometry Matrix
open scoped DualNumber

namespace OAI.NumberTheory.Transcendence.Exponential.Peak.Link

open Transport Adapter Dagger

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {p : ℕ} [Fact p.Prime] {ρ : qbar →+* ℂ_[p]}
  {ι : Type} [Fintype ι]
  {P Q : Peak K ι} (L : Link P Q ρ)
  {D : Matrix ι ι ℂ_[p]}

/-! ## Finitely many cuts -/

theorem cut_finite [PeakGeometry] :
    ∃ s : Finset P.L, ∀ (n : ℕ) [NeZero n] (y : ι → ZMod n), cut P Q L.lat y ∈ s := by
  let e (j : Fin Q.r) : Q.L := Pi.single j 1
  let b (i : Fin P.r) := ∑ j, |L.lat (e j) i|
  refine ⟨Fintype.piFinset (fun i => Finset.Icc (-b i) (b i)), fun n _ y => ?_⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  rw [Finset.mem_Icc]
  have hn : 0 < (n : ℤ) := by exact_mod_cast NeZero.pos n
  let u := Q.tag y
  suffices |L.lat u i| ≤ b i * n by
    rcases abs_le.mp this with ⟨hl, hr⟩
    rw [← neg_mul] at hl
    exact ⟨(Int.le_ediv_iff_mul_le hn).mpr hl, Int.ediv_le_of_le_mul hn hr⟩
  have eu : u = ∑ j, u j • e j := by
    ext j
    simp [Finset.sum_apply, e, Pi.single_apply]
  rw [eu, map_sum, Finset.sum_apply]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  unfold b
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [map_zsmul, Pi.smul_apply, smul_eq_mul, abs_mul, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  obtain ⟨h₀, h₁⟩ := Q.smallTag_tag y j
  rw [abs_of_nonneg h₀]
  exact h₁.le
/-! ## Matching increments -/

variable {L}

attribute [local instance] finiteDimensional_dual

lemma IsDR.lift (dr : L.IsDR D)
    (x : P.geom.ratPt) (y : Q.geom.ratPt) (a : P.geom.ratPt)
    (hy : Q.geom.ratMap (Sp.pt ρ) y ∈ L.f.U)
    (h : L.f.geo (Q.geom.ratMap (Sp.pt ρ) y) + P.geom.ratMap _ a =
      P.geom.ratMap _ x)
    {A : Type} [CommRing A] [IsLocalRing A] [Algebra ℂ_[p] A] [FiniteDimensional ℂ_[p] A]
    (π : A →ₐ[ℂ_[p]] ℂ_[p])
    {J : Type} [Fintype J] (g : J → (ℂ_[p][ε] →ₐ[ℂ_[p]] A)) (v : J → ι → ℂ_[p]) :
    L.f.artin (Adapter.lift ρ Q.dGeom y g v) + P.geom.ratMap _ a =
      Adapter.lift ρ P.dGeom x g (fun j => Dᵀ *ᵥ v j) := by
  let t := base ρ A
  have h' : L.f.artin (Q.geom.ratMap t y) + P.geom.ratMap t a = P.geom.ratMap t x := by
    have e := congrArg (Dagger.lift P.geom (A := A)) h
    rw [map_add, ← L.f.artin_lift hy] at e
    simpa only [Dagger.lift, AGp.map_ratMap] using e
  let z j := Dagger.map Q.geom (g j) (Q.dualVector ρ (v j))
  have hz (j) (_ : j ∈ Finset.univ) : red Q.geom π (z j) ∈ L.f.U := by
    have e : red Q.geom π (z j) = 0 := reduce_increment ρ π (g j) (direction ρ Q.dGeom (v j))
    rw [e]
    exact L.f.U.zero_mem
  change L.f.artin (Q.geom.ratMap t y + ∑ j, z j) + _ =
    P.geom.ratMap t x + ∑ j, Dagger.map P.geom (g j) (P.dualVector ρ (Dᵀ *ᵥ v j))
  rw [L.f.artin_add π, L.f.artin_sum π _ _ hz, add_right_comm, h']
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [← dr]
    exact L.f.artin_map (dualπ p) (g j) (L.f.dual_mem _)
  · rw [red, AGp.map_ratMap]
    exact hy
  · rw [map_sum]
    exact L.f.U.sum_mem hz

lemma approx_of_bridge
    (dr : L.IsDR D)
    {x : P.geom.ratPt} {y : Q.geom.ratPt} {a : P.geom.ratPt}
    (hy : Q.geom.ratMap (Sp.pt ρ) y ∈ L.f.U)
    (h : L.f.geo (Q.geom.ratMap (Sp.pt ρ) y) + P.geom.ratMap _ a =
      P.geom.ratMap _ x)
    {l : Chart P} {r : Chart Q}
    (hr : Q.geom.ratMap (Sp.pt ρ) y ∈ unitDomain ρ r)
    {F} {W} {error} (ap : L.f.Approximates l r F a W error) :
    Approx ρ l r P.dGeom Q.dGeom D x y F (W.map ρ) error := by
  intro A _ _ _ _ _ _ π _ J _ g v
  dsimp only
  rw [← dr.lift x y a hy h π g v]
  exact ap π _ ((reduce_lift ρ Q.dGeom y g v π) ▸ hr)

/-! ## Matching grids -/

variable {n : ℕ}

omit [Fintype ι] in
lemma here_iff (l : Chart P) (x : ι → ZMod n) :
    Here P l x ↔ (P.gridLocal ρ x).val.support ∈ l.U := by
  rw [gridLocal, AGp.val_ratMap, Scheme.pt.support_map]
  rfl

omit [Fintype ι] in
lemma coords_map (l : Chart P) (x : ι → ZMod n) (i) :
    ρ (coords P l x i) = l.ev (P.gridLocal ρ x).val i := by
  rw [gridLocal, AGp.val_ratMap, AChart.ev_map, Sp.toRingHom_pt]
  rfl

variable [NeZero n] [PeakGeometry]

theorem pulls (dr : L.IsDR D) {T : Matrix ι ι (ZMod n)} (et : L.IsEtMod T)
    {l r η C} {d} (b : L.f.Bridge d l r C)
    (hd : ∀ y : ι → ZMod n, -P.jGeom (cut P Q L.lat y) ∈ d)
    (size : let s := (Q.gridLocal ρ : (ι → ZMod n) → _) ⁻¹' unitDomain ρ r
            (sᶜ.ncard : ℝ) ≤ η * Nat.card (ι → ZMod n)) :
    Pulls ρ P Q D T L.lat l r η C := by
  classical
  let a c := -P.jGeom c
  let w : (ι → ZMod n) → _ := cut P Q L.lat
  have e (y) : L.f.geo (Q.gridLocal ρ y) + P.geom.ratMap _ (a (w y)) =
      P.gridLocal ρ (Tᵀ *ᵥ y) := by
    unfold a
    rw [map_neg, ← sub_eq_add_neg]
    exact et.grid y (w y) (fun _ => rfl)
  refine ⟨_, size, fun y hy => ?_, fun N hN F _ hF => ?_⟩
  · rw [here_iff (ρ := ρ), here_iff (ρ := ρ), ← e y]
    exact ⟨b.target _ hy _ (hd y), hy.1, fun i => by rw [coords_map]; exact hy.2 i⟩
  · have each (c) : ∃ W, SmallPoly (C * N) W ∧ (a c ∈ d →
        L.f.Approximates l r F (a c) W (Real.exp (-(N : ℝ)))) := by
      by_cases h : a c ∈ d
      · obtain ⟨W, sm, ap⟩ := b.pull N (by exact_mod_cast hN) F hF _ h
        exact ⟨_, sm, fun _ => ap⟩
      · exact ⟨0, SmallPoly.zero (mul_nonneg b.nonneg (by positivity)), fun k => (h k).elim⟩
    choose W sm ap using each
    exact ⟨W, sm, fun y hy => approx_of_bridge dr (b.domain _ hy) (e y) hy (ap _ (hd y))⟩

theorem uniform [DecidableEq ι] {X : Pair K p ι} {ℓ : Nat.Primes}
    (dr : L.IsDR X.tr.val) (et : L.IsEt ℓ (X.tt ℓ).val)
    (grids : Q.GridsInTube ρ L.model ℓ)
    (lowP : ∀ l, Low P l ℓ) (lowQ : ∀ r, Low Q r ℓ) :
    Uniform ρ P Q X L.lat ℓ := by
  refine ⟨lowP, lowQ, fun η hη => ?_⟩
  classical
  obtain ⟨cuts, hc⟩ := L.cut_finite
  let d := cuts.image (fun c => -P.jGeom c)
  obtain ⟨C, S, fin, menu⟩ := L.f.finite_menu d L.model L.tube_mem hη
  refine ⟨C, S, fin, Filter.Eventually.of_forall fun m => ?_⟩
  let Y := ι → ZMod (ℓ.1 ^ m)
  let grid : Y → _ := Q.gridLocal ρ
  obtain ⟨l, r, hs, b, h⟩ := menu _ (Mass.empirical grid)
  refine ⟨l, r, hs, pulls dr (et m) b (fun y => Finset.mem_image_of_mem _ (hc _ y)) ?_⟩
  have e : grid ⁻¹' (L.model.tube \ unitDomain ρ r) = (grid ⁻¹' unitDomain ρ r)ᶜ := by
    ext y
    exact ⟨fun hy => hy.2, fun hy => ⟨grids m y, hy⟩⟩
  have pos : 0 < (Nat.card Y : ℝ) := by exact_mod_cast Nat.card_pos
  rw [e, div_lt_iff₀ pos] at h
  exact h.le

end OAI.NumberTheory.Transcendence.Exponential.Peak.Link
