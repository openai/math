module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NPol

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti SP SP.Back

variable (g : Op) (hg : g.chi = 1) {X Y : SP} {i : ℤ}

lemma Op.on_power (L : X.H ℂ 2) {j : ℤ} (r : ℕ) (h : r * 2 + i = j)
    (x : X.H ℂ i) :
    g.act X j (pw L r h x) = pw (g.act X 2 L) r h (g.act X i x) :=
  (show (op X ℂ).Maps (op X ℂ) (fun n => g.act X n) from
    fun _ _ _ => g.cup X).powMul L r h x

include hg

lemma Op.fixed_pol {e : X.Emb} {L : X.H ℚ 2} (p : e.Polarity L) :
    g.act X 2 (cx L) = cx L := by
  obtain ⟨x,_,rfl⟩ := p
  unfold cx
  rw [extendH_pullH, g.pull X (projectiveSpace e.ι), g.hyperplane, hg,
    Units.val_one, inv_one, one_smul]

lemma Op.top_fixed_of_chi_one [Kit] (X : SP) (x : X.H ℂ (2 * X.dim)) :
    g.act X _ x = x := by
  obtain ⟨L,p⟩ := pol_exists (emb_exists X).some
  obtain ⟨a,rfl⟩ := (pol_hl p).cx'.top_span x
  have u : g.act X 0 (one X) = one X := g.unit X
  rw [map_smul, g.on_power, g.fixed_pol hg p, u]

end OAI.NumberTheory.Transcendence.MixedTate.Andre
