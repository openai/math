module

public import OAI.NumberTheory.Langlands.WireSys.Generate
public import OAI.NumberTheory.Langlands.WireSys.Extend

/-!
# Attainment generation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] {S T : WireSys C} {X : C}

namespace Emb

variable {ι : Type*} {R : ι → WireSys C} {f : ∀ i, (R i).Emb S} {g : ∀ i, (R i).Emb T}

theorem ext_of_generate (hf : (⨆ i, (f i).range).attain = ⊤)
    {e e' : S.Emb T} (h : ∀ i, e.comp (f i) = e'.comp (f i)) : e = e' := by
  have : (⨆ i, (f i).range) ≤ e.eqLocus e' := by
    refine iSup_le fun i => range_le_iff.mpr fun p => ?_
    rw [mem_eqLocus, ← comp_app, h, comp_app]
  exact ext_of_attain_top _ _ hf this

/-- Matching ranks of joint intersections suffice for embedding into an attained target. -/
theorem Joint.extend_attain [Nonempty ι] [T.Attained] (h : Joint f g)
    (hf : (⨆ i, (f i).range).attain = ⊤) :
    ∃! e : S.Emb T, ∀ i, e.comp (f i) = g i := by
  let U := ⨆ i, (f i).range
  obtain ⟨e, he⟩ := h.exists_extension_iSup
  obtain ⟨E, hE, -⟩ := Emb.extend_attain (e := U.incl) (by rw [range_incl]; exact hf) e
  change E.comp U.incl = e at hE
  have H : ∀ i, E.comp (f i) = g i := by
    intro i
    rw [← he i, ← hE]; rfl
  exact ⟨E, H, fun F H' => ext_of_generate hf (fun i => (H' i).trans (H i).symm)⟩

theorem into_generated (U : S.Sub) (hu : ∀ i, (f i).range ≤ U)
    (hd : U ≤ (⨆ i, (f i).range).attain) :
    (⨆ i, ((f i).into U (hu i)).range).attain = ⊤ := by
  rw [U.incl.attain_top_iff, incl_image_iSup_range_into, range_incl]
  exact hd

theorem range_of_generate [S.Attained] (hf : (⨆ i, (f i).range).attain = ⊤)
    {E : S.Emb T} (hE : ∀ i, E.comp (f i) = g i) :
    E.range = (⨆ i, (g i).range).attain := by
  simp_rw [← hE, range_comp]
  rw [← image_iSup, ← image_attain, hf, image_top]

theorem joint_of_all [Fintype ι]
    (h : ∀ {X} (p : ∀ i, (R i).pred X),
      rk (Finset.univ.inf fun i => f i (p i)) = rk (Finset.univ.inf fun i => g i (p i))) :
    Joint f g := by
  classical
  intro s _ X p
  let p' := fun i => if i ∈ s then p i else ⊤
  have H {A : WireSys C} (a : ∀ i, (R i).Emb A) :
      (s.inf fun i => a i (p i)) = Finset.univ.inf fun i => a i (p' i) := by
    refine le_antisymm (Finset.le_inf fun i _ => ?_) (Finset.le_inf fun i hi => ?_)
    · by_cases hi : i ∈ s
      · simpa only [p', ite_eq_left hi] using Finset.inf_le (f := fun i => a i (p i)) hi
      · simp [p', hi]
    · refine (Finset.inf_le (Finset.mem_univ i)).trans ?_
      simp [p', hi]
  rw [H f, H g]
  exact h p'

end Emb

namespace Sub

open Sample

variable {ι : Sort*} [Nonempty ι] {U : ι → S.Sub}

theorem mem_attain_iSup_of_directed (hd : Directed (· ≤ ·) U)
    (ha : ∀ i, (U i).sys.Attained) {x : S.pred X} :
    (⨆ i, U i).attain.mem x ↔
      ∀ ε > 0, ∃ i y, (U i).mem y ∧ dist x y < ε := by
  constructor
  · intro hx ε hε
    obtain ⟨Y, p, hY, hp, d⟩ := mem_attain_iff.mp hx (ε/3) (by positivity)
    obtain ⟨i, hi⟩ := (mem_iSup_of_directed hd).mp hp
    let a : (U i).sys.Sample X := ⟨Y, hY, ⟨p, hi⟩⟩
    let b := a.map (U i).incl
    obtain ⟨y, hy⟩ := a.exists_err_le_D
    refine ⟨i, (U i).incl y, incl_mem .., (b.dist_le_err_add ..).trans_lt ?_⟩
    have hb : b.err x < ε / 3 := (div_lt_iff₀ hY).mpr d
    have hy' : b.err ((U i).incl y) ≤ b.D b := by
      simpa only [b, map_err, D_map]
    linarith [b.D_le_err_add b x]
  · intro h
    apply metricClosure_le_attain _
    refine mem_metricClosure.mpr fun ε hε => ?_
    obtain ⟨i, y, hy, d⟩ := h ε hε
    exact ⟨y, le_iSup U i hy, d⟩

/-- Directed union of attained systems only needs metric closure. -/
theorem attain_iSup_of_directed (hd : Directed (· ≤ ·) U) (ha : ∀ i, (U i).sys.Attained) :
    (⨆ i, U i).attain = (⨆ i, U i).metricClosure := by
  refine le_antisymm ?_ (metricClosure_le_attain _)
  intro X x hx
  refine mem_metricClosure.mpr fun ε hε => ?_
  obtain ⟨i, y, hy, d⟩ := (mem_attain_iSup_of_directed hd ha).mp hx ε hε
  exact ⟨y, le_iSup U i hy, d⟩

end Sub
end OAI.NumberTheory.Langlands.WireSys
