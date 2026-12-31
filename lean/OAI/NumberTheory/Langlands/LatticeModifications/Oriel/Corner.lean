module

import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
import OAI.NumberTheory.Langlands.PairSamples
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.Probe.Travel

public import OAI.NumberTheory.Langlands.LatticeModifications.SceneLight
public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.SkyAPI

/-!
# Sky at any corner of a shining light
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Flight Pair

variable {C D : DGCat.{0}} [Stable C] [Stable D] {M : Metal}
variable {σ : Type} {d : σ → ℕ}
variable (j : Light D M d) {E : Ac.{0}} (H : AF M.C.triCat.ac E)

abbrev sight (j : Light D M d) (x : σ → ℚ) :
    D.triCat ⥤ M.C.triCat := j.h ⋙ tests ℚ d M.C x

theorem sight_exact (x) : TriCat.Exact (sight j x) :=
  j.exact.comp (eval_exact ..)

/-- Sky centered on `a`. -/
abbrev corner (a : σ → ℚ) : Sky σ D.triCat E :=
  ⟨fun x => (sight_exact j (x+a)).af.seq H⟩

variable [Abel E] [Measured E] {H}

theorem corner_lit (h : M.price.Zeroth H) (a b) (X : D.triCat) :
    (corner j H a).Lit b X ↔ ∀ x, b ≤ x → M.ok ((sight j (x+a)).obj X) := by
  refine ⟨fun hz x le => ⟨h.high_iff_zero.mpr (fun i hi => ?_),
    (h.low_pre (sight_exact ..)).mp ?_⟩, ?_⟩
  · exact (hz le (show i ≠ 0 by rintro rfl; norm_num at hi)).of_iso
      (Price.Zeroth.obsPre (sight_exact ..) H X i).symm
  · intro i hi; exact hz le (by rintro rfl; norm_num at hi)
  · intro ho x le i ne
    obtain ⟨hi,lo⟩ := ho x le
    rcases lt_or_gt_of_ne ne with l|g
    · have : (i:ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
      exact (h.low_pre (sight_exact ..)).mpr lo i (by linarith)
    · have : 1 ≤ (i:ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
      exact (h.high_iff_zero.mp hi i (by linarith)).of_iso
        (Price.Zeroth.obsPre (sight_exact ..) H X i)

private theorem scale {P : Price D.triCat} (c : P.DirectComplete)
    {k : ℝ} (h : 0 < k) : (P.scale k 0).DirectComplete := by
  have e : (P.scale k 0).MapBounded P (𝟭 _) := by
    simpa only [Price.scale_inv _ h] using (P.scale k 0).mapBounded_scale (inv_pos.mpr h) (-0)
  intro _ _ s
  obtain ⟨Y,g,v,t⟩ := c (s.map D.triCat.exact_id e)
  exact ⟨Y,g,v,(P.mapBounded_scale h 0).tendsto_cost D.triCat.exact_id t⟩


private theorem map_eq {A B : TriCat.{0}} {f g : A ⥤ B} {hf : TriCat.Exact f}
    {hg : TriCat.Exact g} (e : f = g) : hf.af = hg.af := by subst e; rfl

variable [PricingAPI] [ComparisonAPI] [SkyAPI] [Fintype σ]

/-- Sky path for the light with corner offset. -/
theorem corner_path (m : M.Good) (h : M.price.Zeroth H) (F : C ⟶ D)
    (p : ∀ z ∈ upper, ∃ (P : Price C.triCat) (Q : Price D.triCat) (r s : ℝ),
      P.DirectComplete ∧ Q.DirectComplete ∧ F.Shows P Q r ∧ Light.Glows j Q z s)
    (a : σ → ℚ) :
    (corner j H a).Path (C := C.triCat) F.h := by
  let u : Zoom σ := ⟨1,a,fun _ => one_pos⟩
  let S : {p : Price M.C.triCat // p.Complete} := ⟨_, m.complete⟩
  have hu : (fun _ : σ => Complex.I) ∈ upper := fun _ => by simp
  let k := j.h ⋙ (u.res d M.C).h
  have tk : TriCat.Exact (C := D.triCat) (D := (M.probe d).triCat) k :=
    j.exact.comp (u.display S d hu).exact

  refine SkyAPI.path m.complete h tk (fun x => ?_) ?_
  · have ox : u.level x = x+a := by ext; simp [Zoom.level_apply,u]
    have eq : k ⋙ tests ℚ d M.C x = sight j (x+a) :=
      by rw [← ox]; exact congrArg (j.h ⋙ ·) (u.eval_res d M.C x)
    change Nonempty (AI ((sight_exact j (x+a)).af.seq H)
        ((tk.comp (eval_exact _ _ _ x)).af.seq H))
    rw [map_eq (hg := sight_exact ..) eq]
    exact ⟨.refl _⟩
  · intro τ ht
    have hw : (fun _ : σ => -1 + τ * Complex.I) ∈ upper := by
      intro; simp; exact ht
    obtain ⟨P,Q,r,s,c,c',f,g⟩ := p _ (u.symm.param_mem hw)
    have i := g.shows m
    have b := u.display S d (u.symm.param_mem hw)
    rw [u.param_symm] at b
    exact ⟨_,_,scale (scale c f.pos) i.pos,scale c' i.pos,
      f.display.scale i.pos _, i.display.trans b⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel

