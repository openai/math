module
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Extend
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Mesh

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)

variable {p : Nat.Primes} {S : Scene} {α : Type}

open Pane
variable {K : Type} [Field K] [NumberField K]
  {ν : FinEmb K p} {J : ℤ} {P : WPrism ν J}
variable {ι : Type} [Fintype ι]

open Module
variable (w : World S p α) (E : Frame S) (c : Band)

def wave : (α → 𝓞 K) →+ Over K (W p w.M.A) :=
  (w.M.oe E (E.slab c)).comp w.signal.toAddMonoidHom

open scoped Pointwise in
lemma slab_scale {t : ℝ} (ht : 0 < t) :
    E.slab (c.scale t) = t • E.slab c := by
  ext q
  obtain ⟨q,rfl⟩ : ∃ r, q = t • r := ⟨_,(smul_inv_smul₀ ht.ne' q).symm⟩
  rw [Set.smul_mem_smul_set_iff₀ ht.ne']
  exact c.mul_mem_scale ht q.fst


lemma wave_tag [IsGalois ℚ K] (i : Node K J) (n : ℕ) (f : α → 𝓞 K) :
    P.overMap _ (P.β i ^ n) ∣ wave w E c f ↔
    w.Tag E (E.slab (c.scale (rho p i.1.val))) (color ν i) n f := by
  rw [map_pow, ← P.mem_branch_pow, slab_scale _ _ (rho_pos ..)]
  exact (w.tag_iff_shift E (E.slab_cell c) _ _ _ _).symm

variable {L : Type}

def waves (x : α → L → 𝓞 K) : L → Over K (W p w.M.A) :=
  fun l => wave w E c (fun a => x a l)

namespace Ray
variable (R : Ray P S) {h : ℝ}

variable (b : Basis ι ℤ (𝓞 K))

lemma waves_xray (x : α → L → 𝓞 K) :
    xray b (waves w R.E R.c x) = R.imageTone w (stave b ∘ x) := by
  funext j
  rw [xray_apply, waves]
  unfold wave; rw [AddMonoidHom.comp_apply, Model.coord_oe]
  exact congrArg (w.M.wact.e R.E (R.E.slab R.c)) (w.coord_signal b j.2 (fun a => x a j.1))


lemma hear_extended [Fintype L] (fit : R.Fits h)
    {x : α → L → 𝓞 K} {X : Plane P L}
    (mem : waves w R.E R.c x ∈ extend X w.M.A) :
    R.D.dual (flat b X) ≤ R.hears h w (stave b ∘ x) := by
  intro r hr
  refine R.hear_of_proj fit ?_
  rw [← R.waves_xray]
  exact extended_dot b R.D mem hr

end Ray
end OAI.NumberTheory.RankCircuits.WPrism
