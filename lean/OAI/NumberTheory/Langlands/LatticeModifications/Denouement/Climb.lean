module

public import OAI.NumberTheory.Langlands.LatticeModifications.Denouement.Split
public import OAI.NumberTheory.Langlands.LatticeModifications.Denouement.Letter
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Util

/-!
# At high polarization any finite list of marks moves little

Refines the private argument in `Till.Showcase.ShowcaseGeneration`.
Any smaller plank cone will do; we choose a polarization simultaneously
for all the needed marks. The closure of the cone need not be pointed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Denouement


open _root_.CategoryTheory DG Collapse Lab PIT Wall Chord Teller

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

section

variable {σ : Type} {L : Lab σ} {d : Direction L} {n : ℕ}
    {T : Till d} {M : Lab d.desk.ι}

theorem climb [Price.InitialAPI] (h : T.Ready n) (u : M.tube ⊆ d.cone.tube)
    (r : List d.desk.E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z ∈ M.tube, ∀ e ∈ r,
      (T.home.P.price z).Strict (T.home.P.price z) (T.mark e).h δ := by
  obtain ⟨y,hy⟩ := M.exists_pos
  have y' : d.cone.Pos y := by
    have hw : ic y ∈ M.tube := by simpa [mem_tube]
    simpa [mem_tube] using u hw
  obtain ⟨k,hk,w⟩ := compact_fits (L := d.cone)
    ((r.map d.desk.v).finite_toSet.isCompact)
    (isCompact_singleton (x := y)) (by simpa)
  let s := δ / (4 * n + 1)
  have hs : 0 < s := by unfold s; positivity
  let z := ic (s⁻¹ • k • y)
  have hz : z ∈ M.tube := by
    rw [mem_tube, im_ic]
    exact (hy.smul hk).smul (inv_pos.mpr hs)
  refine ⟨z,hz,fun e he => ?_⟩
  have f : d.cone.Fits (d.desk.v e) (s • im z) := by
    rw [im_ic,smul_inv_smul₀ hs.ne']
    exact w _ (List.mem_map_of_mem he) _ rfl
  apply ((h.moves e).strict h.bench (u hz) hs f).mono
  have : s * (4 * (n:ℝ) + 1) = δ := div_mul_cancel₀ _ (by positivity)
  linarith

end


namespace Letter
variable {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {P : Counter S σ} {M : Machine I}
    {b : Berth M D P} {n : ℕ}

variable {a : b.feasible} {m : Seal.Mode} (h : Letter b n a m)
include h

open CategoryTheory.Limits

omit h in
private lemma killed {C : DGCat.{0}} {E : Type} [AddCommMonoid E]
    {M : E → Mark C} (t : Mark.Law M) (e f) {X}
    (z : (M e).arrow X = 0) : (M (e+f)).arrow X = 0 := by
  obtain ⟨i,g⟩ := t.add e f X
  rw [← cancel_mono i.hom,g,z,zero_comp,zero_comp]

lemma split {s} (u : Split P.dir.desk s) :
    ∃ e f,
      (∃ g, P.dir.desk.Formula s [e] g) ∧
      (∃ g, P.dir.desk.Formula s [f] g) ∧
      (∀ X, ((b.till a).mark (e + f)).arrow X = 0) ∧
      ∀ X, Nonempty (((b.till a).mark (e + f)).obj X ≅ X) := by
  obtain ⟨u,v,k,r,q,⟨_,l⟩,⟨_,r'⟩⟩ := u
  obtain ⟨j,-,z⟩ := h.top
  refine ⟨j • u, j • v, ⟨_,l.mono ?_⟩,⟨_,r'.mono ?_⟩, ?_,?_⟩
  · simp only [List.mem_singleton,forall_eq]
    exact ⟨_,rfl,j,0,add_zero _⟩
  · simp only [List.mem_singleton,forall_eq]
    exact ⟨_,rfl,j,0,add_zero _⟩
  · intro X
    rw [← smul_add,q,smul_comm]
    obtain ⟨d,e⟩ : ∃ d, k = 1 + d := ⟨k-1,by omega⟩
    rw [e,add_smul,one_smul]
    exact killed h.valid.law _ _ (z X)
  · intro X
    rw [← smul_add,q,← mul_smul]
    exact (h.flat _ X).map Iso.symm

end Letter
end OAI.NumberTheory.Langlands.LatticeModifications.Denouement
