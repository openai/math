module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ReturnCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ParameterRatios
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.DiskRecentering
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.LiftDegree
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootComponents
import OAI.NumberTheory.Transcendence.PeriodBounds.EtalePackets.DiskBranches
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

/-!
# Harvesting a return point

This builds on the proof of the return bounds.
Including work for OversizeProof, adapted from here.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open MarkedSystems

section

variable {Y : Hall} {σ : Type} [Fintype σ] {x : σ → Y.A} {D : Disk Y σ}
variable {T : Type} [CommRing T] [Algebra Y.A T] [Algebra Y.E T] [IsScalarTower Y.E Y.A T]

variable (T) in
private lemma all_lifts [IsDomain T] [Algebra.Etale Y.A T] [Module.Finite Y.A T]
    (onD : D.On x) :
    ∃ L : Finset (OnDisk Y.E D.ball (algebraMap Y.A T ∘ x)),
      L.Nonempty ∧
      ∀ v : (σ → ℂ) → T →+* ℂ,
        (∀ a, ContinuousOn (fun z => v z a) D.ball) →
        (∀ z ∈ D.ball, ∀ a, v z (algebraMap Y.A T a) = D.pt z a) →
          ∃ t ∈ L, ∀ z ∈ D.ball, v z = (t.pt z).toRingHom := by
  classical
  have dz := Metric.mem_ball_self (x := D.center) D.pos
  obtain ⟨b,hb,hx,all⟩ := EtalePackets.branches T ⟨_,dz⟩ Metric.isOpen_ball (convex_ball _ _)
    (fun z => (D.pt z).toRingHom) D.holo
  have section_eq i z (hz : z ∈ D.ball) a : b i z (algebraMap Y.A T a) = D.pt z a :=
    (hx z hz).mapsTo (Set.mem_univ i) a
  let clip z := if z ∈ D.ball then z else D.center
  have mem z : clip z ∈ D.ball := by unfold clip; split <;> assumption
  let t i z : T →ₐ[Y.E] ℂ := ⟨b i (clip z), fun c => by
    change b i _ _ = _
    rw [IsScalarTower.algebraMap_apply Y.E Y.A T, section_eq i _ (mem _)]
    exact (D.pt _).commutes c⟩
  let s i : OnDisk Y.E D.ball (algebraMap Y.A T ∘ x) := {
    pt := t i
    holo a z hz := (hb i a z hz).congr (by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
      change b i y a = b i (clip y) a
      rw [show clip y = y from ite_eq_left hy])
    points z hz := by
      funext j
      change b i (clip z) (algebraMap Y.A T (x j)) = z j
      rw [show clip z = z from ite_eq_left hz, section_eq _ _ hz]
      exact congrFun (onD z hz) j }
  have pos := (Colors.of_finite (A := Y.A) (B := T) le_rfl).bounds.1
  refine ⟨Finset.univ.image s, ⟨_, Finset.mem_image_of_mem s (Finset.mem_univ ⟨0,pos⟩)⟩,
    fun v hv hv' => ?_⟩
  obtain ⟨i,hi⟩ := (all v hv hv').exists
  refine ⟨s i, Finset.mem_image_of_mem _ (Finset.mem_univ i), fun z hz => ?_⟩
  change v z = b i (clip z)
  rw [hi hz, show clip z = z from ite_eq_left hz]

private lemma transfer (s : Sample Y.E T) {δ : ℝ}
    (f : T) (hf : s.point f ≠ 0)
    (pos : 0 < δ) (le : δ ≤ 1)
    (h : ∀ v : (σ → ℂ) → T →+* ℂ,
      (∀ a, ContinuousOn (fun z => v z a) D.ball) →
      (∀ z ∈ D.ball, ∀ a, v z (algebraMap Y.A T a) = D.pt z a) →
        δ ≤ ((s.packet (algebraMap Y.E ℂ) (v '' D.ball)).ncard : ℝ) / Module.finrank ℚ s.L) :
    ∃ c : Catch Y T, c.δ = δ ∧ c.point f ≠ 0 ∧ c.Returns D.ball D.pt ∧
      ∀ {ι : Type} [Fintype ι] (g : ι → Y.A), c.ht g =
        Arith.affineHeight (s.point ∘ algebraMap Y.A T ∘ g) := by
  have : FiniteDimensional Y.E s.L := .of_restrictScalars_finite ℚ Y.E s.L
  let j : s.L →ₐ[Y.E] ℂ := IsAlgClosed.lift
  let K := j.fieldRange.restrictScalars ℚ
  let e := j.equivFieldRange
  let e' : s.L ≃ₐ[ℚ] K := e.restrictScalars ℚ
  have el : Y.E ≤ K := fun z hz => j.fieldRange.algebraMap_mem ⟨z,hz⟩
  have : FiniteDimensional ℚ K := e'.toLinearEquiv.finiteDimensional
  have ecol (x : Y.E) : e' (algebraMap Y.E s.L x) = IntermediateField.inclusion el x :=
    e.commutes x
  let c : Catch Y T := ⟨K,e'.toAlgHom.toRingHom.comp s.point.toRingHom,
    e'.surjective.comp s.onto,el,(fun x => by
      rw [← IsScalarTower.algebraMap_apply]
      exact (congrArg e' (s.point.commutes x)).trans (ecol x)),δ,pos,le⟩
  refine ⟨c,rfl,(map_ne_zero_iff _ e'.injective).mpr hf,?_,fun g => Arith.affineHeight_map j _⟩
  intro v hv hv'
  refine (h v hv hv').trans ?_
  rw [show Module.finrank ℚ s.L = Module.finrank ℚ c.D from e'.toLinearEquiv.finrank_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Nat.cast_le]
  have : NumberField c.D := {}
  refine Set.ncard_le_ncard_of_injOn (fun f => f.comp e'.symm.toAlgHom.toRingHom) ?_ ?_
  · rintro f ⟨hf,z,hz,hz'⟩
    refine ⟨fun x => ?_,z,hz,?_⟩
    · change f (e'.symm (IntermediateField.inclusion el x)) = _
      rw [← ecol, e'.symm_apply_apply]
      exact RingHom.congr_fun hf x
    · rw [hz']
      exact RingHom.ext fun _ => congrArg f (e'.symm_apply_apply _)
  · intro f _ g _ heq
    ext x
    obtain ⟨y,rfl⟩ := e'.symm.surjective x
    exact RingHom.congr_fun heq y

private lemma harvest (ratio : Ratio) [IsDomain T] [Algebra.Etale Y.A T] [Module.Finite Y.A T]
    (onD : D.On x)
    (deg : 0 < sheetDegree Y.E (algebraMap Y.A T ∘ x))
    {M r : ℝ} (hr : 0 < r) (f : T)
    (pre : OnSpot Y.E D.ball (algebraMap Y.A T ∘ x) M r f) :
    ∃ c : Catch Y T, c.point f ≠ 0 ∧ c.Returns D.ball D.pt ∧ 1 + c.ht x ≤ M ∧
      c.δ = r / (sheetDegree Y.E (algebraMap Y.A T ∘ x) * Module.finrank ℚ Y.E : ℝ) := by
  obtain ⟨L,nonempty,all⟩ := all_lifts T onD
  obtain ⟨s,avoid,hs,count⟩ := pre L
  have : NumberField Y.E := {}
  let δ := r / (sheetDegree Y.E (algebraMap Y.A T ∘ x) * Module.finrank ℚ Y.E : ℝ)
  have count' t (ht : t ∈ L) :
      δ ≤ ((s.packet (algebraMap Y.E ℂ) t.image).ncard : ℝ) / Module.finrank ℚ s.L := by
    simpa only [one_mul] using ratio.absolute Y.E s.L _ r 1
      (sheetDegree Y.E (algebraMap Y.A T ∘ x)) (by rw [one_mul]; exact count t ht)
  have pos : 0 < δ := div_pos hr (mul_pos (Nat.cast_pos.mpr deg)
    (Nat.cast_pos.mpr Module.finrank_pos))
  have le : δ ≤ 1 := by
    obtain ⟨t,ht⟩ := nonempty
    refine (count' t ht).trans (div_le_one_of_le₀ ?_ (by positivity))
    rw [Nat.cast_le, ← NumberField.Embeddings.card s.L ℂ, ← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _
  obtain ⟨c,eq,nz,returns,height⟩ := transfer s f avoid pos le (D := D) (by
    intro v hv hv'
    obtain ⟨t,ht,e⟩ := all v hv hv'
    rw [show v '' D.ball = t.image from Set.EqOn.image_eq e]
    exact count' t ht)
  exact ⟨c,nz,returns,(height x ▸ hs),eq⟩

end

open Arith

/-- Through to the spread height; generic degree controls mass denominator.
In the coarse case we can even avoid low degrees (`OversizeProof`). -/
public lemma ReturnCostBounds.more (upper : UpperHeight) (ratio : Ratio) :
  ∀ (ι σ : Type) [Fintype ι] [Fintype σ] (idx : σ → ι),
    ∀ (W : Hall) (g : ι → W.A), Generates W g →
    ∀ (H : Hall) (w : Hom H W), w.ψ.Etale →
    ∀ (τ : Type) [Fintype τ] (h : τ → H.A),
      ∃ B > (0 : ℝ), ∀ C p : ℝ, 1 ≤ C → 1 ≤ p →
        ∀ (e : Equations idx), e.Costs C →
        ∀ (Z Y : Hall) (f : Hom Z W) (u : Hom Y H) (b : Hom Y Z),
          BaseComponent g e f → Corner w f u b →
          (Module.finrank ℚ Y.E : ℝ) ≤ p →
          ∀ D : Disk Y σ, D.On (b.ψ ∘ f.ψ ∘ g ∘ idx) →
            ∀ M r : ℝ, 0 < r →
            ∀ (T : Type) [CommRing T] [Algebra Y.A T] [Algebra Y.E T] [IsScalarTower Y.E Y.A T]
              [Module.Finite Y.A T] [Algebra.Etale Y.A T] [IsDomain T],
              let x := b.ψ ∘ f.ψ ∘ g ∘ idx
              let y := algebraMap Y.A T ∘ x
              0 < sheetDegree Y.E y ∧
              ∀ v, OnSpot Y.E D.ball y M r v →
                ∃ c : Catch Y T, c.point v ≠ 0 ∧ 1 + c.ht x ≤ M ∧ c.Returns D.ball D.pt ∧
                  RawCost (B * C * p) M r (Module.finrank Y.A T) (c.ht (u.ψ ∘ h)) c.δ := by
  intro ι σ _ _ idx W g hg H w hw τ _ h
  obtain ⟨d,col⟩ := Colors.exists_of_etale hw
  obtain ⟨A,bound⟩ := upper H W w hw ι g hg τ h
  obtain ⟨B,hB,hBA,hBd⟩ : ∃ B : ℝ, 0 < B ∧ A ≤ B ∧ (d : ℝ) ≤ B :=
    ⟨max 1 (max A d), by positivity, le_max_of_le_right (le_max_left ..),
      le_max_of_le_right (le_max_right ..)⟩
  refine ⟨B,hB,?_⟩
  intro C p hC hp e he Z Y f u b base cor deg D onD M r hr T _ _ _ _ _ _ _
  obtain ⟨pos,le⟩ := cor.ceiling hw col base T
  refine ⟨pos,fun v pre => ?_⟩
  obtain ⟨c,nz,hc,low,eq⟩ := harvest ratio onD pos hr v pre
  refine ⟨c,nz,low,hc,?_⟩
  have : NumberField c.D := {}
  let t := (c.point.comp (algebraMap Y.A T))
  have ht {α : Type} [Fintype α] (v : α → Y.A) : c.ht v = affineHeight (t ∘ v) :=
    affineHeight_map (algebraMap c.D ℂ) _
  rw [ht] at low
  have hm := (le_add_of_nonneg_right (affineHeight_nonneg _)).trans low
  refine ⟨hm,?_,?_⟩
  · rw [ht]
    have lim := he.height (base.2.solves.map (t.comp b.ψ))
    have htW : 1 + affineHeight (t ∘ (w.comp u).ψ ∘ g) ≤ C * M := by
      rw [cor.comm]
      exact lim.trans (mul_le_mul_of_nonneg_left low (zero_le_one.trans hC))
    refine (bound _ (t.comp u.ψ)).trans ((mul_le_mul hBA htW
      (add_nonneg zero_le_one (affineHeight_nonneg _)) hB.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hp) (by positivity)
  · rw [eq, one_div, inv_div, div_eq_mul_inv, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← mul_assoc]
    apply mul_le_mul _ deg (by positivity) (by positivity)
    refine (Nat.cast_le (α := ℝ)).mpr le |>.trans ?_
    rw [Nat.cast_mul, Nat.cast_mul, mul_comm B C, mul_comm (Module.finrank _ _ : ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul he.degree hBd (by positivity) (by positivity))
      (by positivity)

public theorem ReturnCostBounds.of_prerequisites (upper : UpperHeight) (ratio : Ratio) : ReturnCostBounds := by
  intro ι σ _ _ idx W g hg H w hw τ _ h
  obtain ⟨B,hB,more⟩ := ReturnCostBounds.more upper ratio ι σ idx W g hg H w hw τ h
  refine ⟨B,hB,?_⟩
  intro C p hC hp e he Z Y f u b base cor deg D onD M r hr pre T _ _ _ _ _
  let := Algebra.compHom T (algebraMap Y.E Y.A)
  have : IsScalarTower Y.E Y.A T := .of_algebraMap_eq' rfl
  have : Algebra.Smooth Y.E T := .comp Y.E Y.A T
  obtain ⟨pos,offer⟩ := more C p hC hp e he Z Y f u b base cor deg D onD M r hr T
  obtain ⟨c,-,-,hc⟩ := offer 1 fun L => by
    obtain ⟨s,hs⟩ := pre Y.E (b.le base.1) T _ pos L
    exact ⟨s,by simp,hs⟩
  exact ⟨c,hc⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
