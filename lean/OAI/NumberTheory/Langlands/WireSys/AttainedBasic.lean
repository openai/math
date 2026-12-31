module

public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.WireSys.MetricClosure
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Functoriality and estimates for attainment closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] {S T : WireSys C} {X : C}

namespace Sub

theorem approx_of_metricClosure {U : S.Sub} {p : S.pred X} (h : U.metricClosure.mem p) :
    U.Approx p := by
  intro ε hε
  obtain ⟨q, hq, d⟩ := mem_metricClosure.mp h ε hε
  refine ⟨tUnit C, _, by rw [mass_unit]; exact zero_lt_one, U.cyl _ hq, ?_⟩
  simpa only [S.dist_cyl, mass_unit, mul_one] using d

theorem AttainClosed.metricClosed {U : S.Sub} (h : U.AttainClosed) : U.MetricClosed :=
  metricClosure_eq.mp <| le_antisymm
    (fun _ _ hp => h (approx_of_metricClosure hp)) U.le_metricClosure

theorem metricClosure_le_attain (U : S.Sub) : U.metricClosure ≤ U.attain :=
  metricClosure_le U.le_attain U.attainClosed_attain.metricClosed

@[simp] theorem attain_metricClosure (U : S.Sub) : U.metricClosure.attain = U.attain :=
  le_antisymm (attain_le U.metricClosure_le_attain U.attainClosed_attain)
    (attain_mono U.le_metricClosure)

theorem attainClosed_iInf {ι : Sort*} {u : ι → S.Sub} (h : ∀ i, (u i).AttainClosed) :
    (⨅ i, u i).AttainClosed :=
  fun _ _ hp => mem_iInf.mpr fun i => h i (hp.mono (iInf_le u i))

theorem attainClosed_top : (⊤ : S.Sub).AttainClosed := fun _ _ _ => trivial

@[simp] theorem attain_top : (⊤ : S.Sub).attain = ⊤ := attain_eq.mpr attainClosed_top

theorem Approx.map {U : S.Sub} {p : S.pred X} (h : U.Approx p) (f : S.Emb T) :
    (f.image U).Approx (f p) := by
  intro ε hε
  obtain ⟨Y, q, hY, hq, d⟩ := h ε hε
  refine ⟨Y, f q, by rwa [← f.mass_eq], f.image_mem hq, ?_⟩
  rwa [← f.app_cyl, f.dist_app, ← f.mass_eq]

theorem approx_image_iff {U : S.Sub} {p : S.pred X} {f : S.Emb T} :
    (f.image U).Approx (f p) ↔ U.Approx p := by
  refine ⟨fun h ε hε => ?_, fun h => h.map f⟩
  obtain ⟨Y, _, hY, ⟨q, hq, rfl⟩, d⟩ := h ε hε
  refine ⟨Y, q, by rwa [f.mass_eq], hq, ?_⟩
  rwa [← f.dist_app, f.app_cyl, f.mass_eq]

end Sub

namespace Emb

variable (f : S.Emb T)

theorem attainClosed_comap {V : T.Sub} (h : V.AttainClosed) :
    (f.comap V).AttainClosed :=
  fun _ _ hp => h ((hp.map f).mono (image_le_iff.mpr le_rfl))

theorem attainClosed_image {U : S.Sub} (hu : U.AttainClosed) (hf : f.range.AttainClosed) :
    (f.image U).AttainClosed := by
  intro X q hq
  have : f.image U ≤ f.range := by
    rintro _ _ ⟨p, -, rfl⟩
    exact f.app_mem_range p
  obtain ⟨p, rfl⟩ := hf (hq.mono this)
  exact f.image_mem (hu (Sub.approx_image_iff.mp hq))

theorem image_attain_le (U : S.Sub) : f.image U.attain ≤ (f.image U).attain :=
  image_le_iff.mpr <| Sub.attain_le (image_le_iff.mp (f.image U).le_attain)
    (f.attainClosed_comap (f.image U).attainClosed_attain)

theorem image_attain_of_attainClosed (U : S.Sub) (hf : f.range.AttainClosed) :
    f.image U.attain = (f.image U).attain := by
  refine le_antisymm (f.image_attain_le U) (Sub.attain_le ?_
    (f.attainClosed_image U.attainClosed_attain hf))
  rw [image_le_iff, comap_image]
  exact U.le_attain

theorem app_mem_attain {U : S.Sub} {p : S.pred X} (hp : U.attain.mem p) :
    (f.image U).attain.mem (f p) :=
  f.image_attain_le U (f.image_mem hp)

/-- Two embeddings are close on a cut if close enough on one good approximation. -/
theorem dist_app_lt (g : S.Emb T) (p : S.pred X) {ε : ℝ} {Y : C} (hY : 0 < S.mass Y)
    {q : S.pred (X ⊗ₒ Y)} (d : dist (S.ten.cyl Y p) q < ε / 3 * S.mass Y)
    (h : dist (f q) (g q) < ε / 3 * S.mass Y) : dist (f p) (g p) < ε := by
  apply lt_of_mul_lt_mul_right _ hY.le
  conv_lhs => rw [f.mass_eq, ← T.dist_cyl, ← f.app_cyl, ← g.app_cyl]
  refine lt_of_le_of_lt (dist_triangle4 _ (f q) (g q) _) ?_
  rw [dist_app, dist_app, dist_comm q]
  linarith

theorem attainClosed_eqLocus (g : S.Emb T) : (f.eqLocus g).AttainClosed := by
  intro X p hp
  apply mem_eqLocus.mpr
  by_contra hn
  let ε := dist (f p) (g p)
  have hε : 0 < ε := dist_pos.mpr hn
  refine lt_irrefl ε ?_
  have h : 0 < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨Y, q, hY, hq, d⟩ := hp _ h
  apply f.dist_app_lt g p hY d
  rw [mem_eqLocus.mp hq, dist_self]
  exact mul_pos h hY

theorem eq_of_mem_attain (g : S.Emb T) {U : S.Sub}
    (h : ∀ ⦃X⦄ ⦃p : S.pred X⦄, U.mem p → f p = g p) {p : S.pred X}
    (hp : U.attain.mem p) : f p = g p :=
  Sub.attain_le h (f.attainClosed_eqLocus g) hp

theorem ext_of_attain_top (g : S.Emb T) {U : S.Sub} (hu : U.attain = ⊤)
    (h : ∀ ⦃X⦄ ⦃p : S.pred X⦄, U.mem p → f p = g p) : f = g :=
  ext fun _ => f.eq_of_mem_attain g h (by rw [hu]; trivial)

end Emb
end OAI.NumberTheory.Langlands.WireSys
