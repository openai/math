module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pool
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Gluing
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.ManyUnits
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Local

/-! # Reducing pricing to actions on finite words -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame

open RingTheory.Langlands

open Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Wires A k} {P : Pool W.Live} {d : Model k P}
  {F : W.Frame d} {s : Scores A d.R} [KAction W.scalar]
variable {B : Type} [CommRing B] [Algebra k B]

public lemma Sound.factor_place (h : F.Sound) (ρ : B →ₐ[k] d.R)
    (w : P.Word) (hr : ∀ x, ρ x ∈ d.onWord w.rows) :
    ∃ σ, (h.place w).comp σ = ρ := by
  choose f hf using fun x => h.exists_place w (hr x)
  let σ : B →ₐ[k] W.End w.obj := {
    toFun := f
    map_add' x y := h.injective_place w (by rw [map_add,hf,hf,hf,map_add])
    map_mul' x y := h.injective_place w (by rw [map_mul,hf,hf,hf,map_mul])
    map_one' := h.injective_place w (by rw [map_one,hf,map_one])
    map_zero' := h.injective_place w (by rw [map_zero,hf,map_zero])
    commutes' a := h.injective_place w (by rw [AlgHom.commutes,hf,AlgHom.commutes]) }
  exact ⟨σ, AlgHom.ext hf⟩

public lemma Sound.factor_place_fg (h : F.Sound) (ρ : B →ₐ[k] d.R)
    {C : Subalgebra k B} (hC : C.FG) :
    ∃ w σ, (h.place w).comp σ = ρ.comp C.val := by
  classical
  choose t ht using fun x => d.cover (ρ x)
  obtain ⟨u,rfl⟩ := hC
  obtain ⟨w, hw⟩ := P.exists_word (u.biUnion t)
  have hmem : Algebra.adjoin k (u : Set B) ≤ (d.onWord w.rows).comap ρ :=
    Algebra.adjoin_le (fun x hx =>
      d.mono (show t x ⊆ w.rows from hw.symm ▸ Finset.subset_biUnion_of_mem t hx) (ht x))
  exact ⟨w,h.factor_place _ w (fun x => hmem x.property)⟩

variable [s.Play d]

public lemma Good.factor_place_localize (h : F.Good s) (w : P.Word)
    {r : Reading k d.R B} {n : ℕ} {ρ} (hr : (h.toSound.place w).comp ρ = r.eval n) :
    ∃ σ : r.Local →ₐ[k] W.End w.obj,
      (h.toSound.place w).comp σ = r.localize.eval n ∧ σ.comp r.inc = ρ := by
  have hu (x : r.denom) : IsUnit (ρ x) := (h.place_embeds w).unit (by
    rw [← AlgHom.comp_apply, hr]; exact x.2 n)
  let σ := LocalizationNC.liftAlgHom r.Local hu
  have hσ : ∀ x, σ (r.inc x) = ρ x := LocalizationNC.lift_algebraMap _ _
  refine ⟨σ, ?_, AlgHom.ext hσ⟩
  apply LocalizationNC.ext_iff (M := r.denom) |>.mpr
  intro x
  change h.toSound.place w (σ (r.inc x)) = r.localize.eval n (r.inc x)
  rw [hσ, ← AlgHom.comp_apply, hr, Reading.localize_inc]

public theorem Good.exists_price (h : F.Good s) [(s.meter k).Regular] {fee : d.R → ℝ}
    (hp : ∀ {C : Type} [CommRing C] [Algebra k C] (r : Reading k d.R C),
      r.OK (s.meter k) → Trop.ManyUnits k C →
      ∀ (w : ℕ → P.Word) (σ : ∀ n, C →ₐ[k] W.End (w n).obj),
      (∀ n, (h.toSound.place (w n)).comp (σ n) = r.eval n) →
      ∃ a, r.Prices fee a)
    {r : Reading k d.R B} (hr : r.OK (s.meter k)) :
    ∃ a, r.Prices fee a := by
  apply Reading.exists_price_of_fg hr
  intro C hC
  choose w ρ hρ using fun n => h.toSound.factor_place_fg (r.eval n) hC
  choose σ hσ using fun n =>
    h.factor_place_localize (r := r.comp C.val) (n := n) (w n) (hρ n)
  have hC' := hr.comp C.val
  exact hp _ hC'.localize hC'.manyUnits w σ (fun n => (hσ n).1)

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame
