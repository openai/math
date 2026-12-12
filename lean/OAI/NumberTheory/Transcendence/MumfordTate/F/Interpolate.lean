module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.Frame
import OAI.NumberTheory.Transcendence.Compiler.Samples

/-!
# Triangular-grid interpolation for the F frame

Samples on jet coordinates: a triangular grid. Fill out to a full
interpolating cloud using offsets.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.F
open Compiler Compiler.Samples L Matrix

private def Spans (d : ℕ) {I S : Type} [Fintype I] [Fintype S]
    (w : I → S → ℂ) : Prop :=
  ∃ h, Resolves d h w

section
variable {I J S T : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype T]
variable {d k : ℕ}

private theorem spans_grid [DecidableEq S] (hk : d < k) (z : S → Fin k → ℂ)
    (hz : ∀ a, Function.Injective (z a)) :
    Spans d (fun (u : S → Fin k) a => z a (u a)) := by
  obtain ⟨h,hz⟩ := Grid.exists_uniform_tame hz
  exact ⟨_, resolves_grid hz (by simpa)⟩

private theorem Spans.prod {w : I → S → ℂ} {v : I → J → T → ℂ}
    (hw : Spans d w) (hv : ∀ i, Spans d (v i)) :
    Spans d (fun ij : I × J => Sum.elim (w ij.1) (v ij.1 ij.2)) := by
  obtain ⟨h,hw⟩ := hw
  choose g hg using hv
  obtain ⟨b,hb⟩ := (Set.finite_range g).bddAbove
  exact ⟨_, hw.prod (fun i => (hg i).mono (hb (Set.mem_range_self i)))⟩

private theorem Spans.change {w : I → S → ℂ} (hw : Spans d w)
    (j : I → J) (e : S ≃ T) {v : J → T → ℂ}
    (he : ∀ i a, v (j i) (e a) = w i a) : Spans d v := by
  obtain ⟨h,hw⟩ := hw
  refine ⟨h, Resolves.of_comp j ?_⟩
  have eq : v ∘ j = fun i => w i ∘ e.symm := by
    ext i t
    obtain ⟨a,rfl⟩ := e.surjective t
    simp [he]
  exact eq.symm ▸ hw.reindex e

private theorem spans_box [DecidableEq S] (hk : d < k)
    {w : (S → Fin k) → S → ℂ}
    (hw : ∀ a u v, w u a = w v a ↔ u a = v a) :
    Spans d w :=
  (spans_grid hk (fun a i => w (fun _ => i) a)
    (fun _ _ _ => (hw _ _ _).mp)).change id (Equiv.refl _) (fun _ _ => (hw ..).mpr rfl)

private theorem spans_depth [DecidableEq S] (hk : d < k)
    {w : (S → Fin k) → S → ℂ}
    (dep : S → ℕ) (n : ℕ) (hd : ∀ a, dep a ≤ n)
    (hw : ∀ a u v, (∀ b, dep b < dep a → u b = v b) →
      (w u a = w v a ↔ u a = v a)) :
    Spans d w := by
  induction n generalizing S with
  | zero =>
    refine spans_box hk fun a u v => hw a u v fun b hb => ?_
    have := hd a
    omega
  | succ n ih =>
    let p := fun a => dep a ≤ n
    let A := {a // dep a ≤ n}
    let B := {a // ¬dep a ≤ n}
    let join (u : A → Fin k) (v : B → Fin k) (a : S) :=
      if h : dep a ≤ n then u ⟨a,h⟩ else v ⟨a,h⟩
    let v0 : B → Fin k := fun _ => ⟨0,by omega⟩
    have hA : Spans d (fun u (a : A) => w (join u v0) a) := by
      refine ih (fun a => dep a.val) (fun a => a.property) ?_
      intro a u u' hu
      rw [hw]
      · simp [join, a.property]
      · intro b hb
        have h := hb.le.trans a.property
        simpa [join, h] using hu ⟨b,h⟩ hb
    have hB (u : A → Fin k) : Spans d (fun v (a : B) => w (join u v) a) := by
      refine spans_box hk fun a v v' => ?_
      rw [hw]
      · simp [join, a.property]
      · intro b hb
        have := hd a
        simp [join, show dep b ≤ n by omega]
    refine (hA.prod hB).change (fun uv => join uv.1 uv.2) (Equiv.sumCompl p) ?_
    rintro ⟨u,v⟩ (a|b)
    · change w _ (a : S) = w (join u v0) a
      rw [hw]
      · simp [join, a.property]
      · intro b hb
        simp [join, hb.le.trans a.property]
    · rfl

private lemma bound_exp (g : I → ℝ) : ∃ h, 0 ≤ h ∧ ∀ i, g i ≤ Real.exp h := by
  obtain ⟨b,hb⟩ := (Set.finite_range g).bddAbove
  exact ⟨max 0 b, le_max_left .., fun i => (hb (Set.mem_range_self i)).trans
    ((le_max_right ..).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))⟩

private theorem spans_of_map {w : I → S → ℂ} (f : (S → ℂ) →ₗ[ℂ] T → ℂ)
    (he : Fintype.card T = Fintype.card S)
    (h : Spans d (fun i => f (w i))) :
    Spans d w := by
  classical
  let e := Fintype.equivOfCardEq he
  let M := LinearMap.toMatrix' (LinearMap.funLeft ℂ ℂ e.symm ∘ₗ f)
  obtain ⟨b,hb⟩ := h
  have hh : Resolves d b (fun i => M *ᵥ w i + 0) := by
    simp only [M, LinearMap.toMatrix'_mulVec, add_zero]
    exact hb.reindex e
  obtain ⟨u,hu,hM⟩ := bound_exp (fun ij : S × S => ‖M ij.1 ij.2‖)
  exact ⟨_, Resolves.of_affine _ _ hh hu (fun i j => hM (i,j))
    (fun _ => by simpa using Real.exp_nonneg u)⟩

open Module

private theorem spans_fill {w : I → S → ℂ} (f : (S → ℂ) →ₗ[ℂ] T → ℂ)
    (hf : Function.Surjective f)
    (hw : Spans d (fun i => f (w i)))
    (hk : d < k)
    (hc : Fintype.card I ≤ k ^ Fintype.card T) :
    ∃ (J : Type) (_ : Fintype J) (π : J → I) (z : J → f.ker),
      Fintype.card J ≤ k ^ Fintype.card S ∧
      Spans d (fun j => w (π j) + (z j).val) := by
  let K := Fin (finrank ℂ f.ker)
  let e : f.ker ≃ₗ[ℂ] K → ℂ := (finBasis ℂ f.ker).equivFun
  have he : Fintype.card (T ⊕ K) = Fintype.card S := by
    rw [Fintype.card_sum]
    have h := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hf] at h
    simpa [Module.finrank_pi, K] using h
  obtain ⟨g,hg⟩ := e.toLinearMap.exists_extend
  let z (j : I × (K → Fin k)) : f.ker :=
    e.symm ((fun a => ((j.2 a).val : ℂ)) - g (w j.1))
  refine ⟨_, inferInstance, Prod.fst, z, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← he, Fintype.card_sum, pow_add]
    exact Nat.mul_le_mul_right _ hc
  let l : (S → ℂ) →ₗ[ℂ] (T ⊕ K) → ℂ := LinearMap.pi (Sum.elim
    (fun a => LinearMap.proj a ∘ₗ f) (fun a => LinearMap.proj a ∘ₗ g))
  apply spans_of_map l he
  have grid := spans_grid hk (fun (_ : K) (i : Fin k) => (i.val : ℂ))
    (fun _ => Nat.cast_injective.comp Fin.val_injective)
  refine (hw.prod (fun _ => grid)).change id (Equiv.refl _) ?_
  rintro j (a | a)
  · change f (w j.1 + (z j).val) a = f (w j.1) a
    rw [map_add, LinearMap.mem_ker.mp (z j).property, add_zero]
  · have e1 : g (z j).val = e (z j) := DFunLike.congr_fun hg _
    change g (w _ + (z j).val) a = _
    rw [map_add, e1]
    simp [z]

private theorem good_fill [DecidableEq S]
    {u : I → S → QZ} {a : ℝ}
    (w : I → S → ℚ) (hl : ∀ i b, IsLift a 0 (u i b) (w i b))
    {P : GL S ℂ} {Λ : Matrix S S ℂ}
    (f : (S → ℂ) →ₗ[ℂ] T → ℂ)
    (hf : Function.Surjective f)
    (hw : Spans (k-1) (fun i => f (fun b => (w i b : ℂ))))
    (hΛ : ∀ x ∈ f.ker, P.val *ᵥ x ∈ Λ.mulVecLin.range)
    (hk : 0 < k)
    (hc : Fintype.card I ≤ k ^ Fintype.card T) :
    ∃ (J : Type) (_ : Fintype J) (π : J → I) (h : ℝ),
      Fintype.card J ≤ k ^ Fintype.card S ∧ Good P a 0 k (u ∘ π) Λ h := by
  obtain ⟨U, inst, π, z, hb, h, hz⟩ := spans_fill f hf hw (by omega) hc
  have hs (j) : ∃ x, P⁻¹.val *ᵥ Λ *ᵥ x = (z j).val := by
    obtain ⟨x,hx⟩ := hΛ _ (z j).property
    rw [mulVecLin_apply] at hx
    exact ⟨x, by rw [hx, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩
  choose x hx using hs
  obtain ⟨g, -, hg⟩ := bound_exp fun j => ‖x j‖
  refine ⟨U, inst, π, max h g, hb, w ∘ π, x, fun j => hl _, fun j =>
    (hg j).trans (Real.exp_le_exp.mpr (le_max_right ..)), ?_⟩
  simp only [samplePt, hx]
  exact hz.mono (le_max_left ..)

end

namespace Frame
variable {T r : Type} [Fintype T] [DecidableEq T] [Fintype r] [DecidableEq r]

public theorem Seeds.good {s k : ℕ}
    {R S : Frame T r ℂ}
    {P : GL T ℂ} {Q : GL r ℂ}
    {α : ℂ}
    {u : Paths r k → T × Fin s → QZ} {a : ℝ}
    {w : Paths r k → T × Fin s → ℚ}
    (hw : R.Seeds α (fun i b => (w i b : ℂ)))
    (hl : ∀ i b, IsLift a 0 (u i b) (w i b))
    {Λ : Matrix (T × Fin s) (T × Fin s) ℂ}
    (h : R.Passes S P Q)
    (hΛ : Λ.mulVecLin.range = (S.jet α).ker)
    (hs : Fintype.card r ≤ s)
    (hk : 0 < k) :
    ∃ (J : Type) (_ : Fintype J) (π : J → Paths r k) (h : ℝ),
      Fintype.card J ≤ k ^ Fintype.card (T × Fin s) ∧
      Good (across s P) a 0 k (u ∘ π) Λ h := by
  obtain ⟨f,hf,hjet,hker⟩ := h.exists_jet_read α hs
  refine good_fill w hl f hf ?_ (hΛ.symm ▸ hker) hk ?_
  · refine spans_depth (by omega) depth (Fintype.card r) (fun a => a.2.isLt.le) ?_
    intro b i j hij
    rw [hjet _ (hw.1 i), hjet _ (hw.1 j)]
    exact hw.2 b i j hij
  · exact le_of_eq (by rw [Fintype.card_fun, Fintype.card_fin])

end Frame
end OAI.NumberTheory.Transcendence.MumfordTate.F
