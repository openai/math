module

public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import Mathlib.Topology.Instances.Real.Lemmas

/-! With common spectators one spectator suffices for attainability. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.WireSys
open scoped Ac
open Filter

variable {C : Ac} [Tensor C]

def Buffer (S : WireSys C) : Prop :=
  ∀ Y : ℕ → C, (∀ n, 0 < S.mass (Y n)) →
    ∃ W : C, 0 < S.mass W ∧ ∀ n, ∃ Z, Nonempty (IsoA (Y n ⊗ₒ Z) W)

theorem Sub.Approx.one_buffer {S : WireSys C} {U : S.Sub} {X} {x : S.pred X}
    (h : U.Approx x) (b : S.Buffer) :
    ∃ W : C, 0 < S.mass W ∧ ∀ ε : ℝ, 0 < ε →
      ∃ p, U.mem p ∧ dist p (S.ten.cyl W x) ≤ ε := by
  obtain ⟨δ,-,pos,l⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose Y p hy hp d using fun n => h _ (pos n)
  obtain ⟨W,hw,k⟩ := b Y hy
  refine ⟨W,hw,fun ε hε => ?_⟩
  obtain ⟨n,hn⟩ := (l.eventually (gt_mem_nhds (div_pos hε hw))).exists
  obtain ⟨Z,⟨e⟩⟩ := k n
  let i := (tLeft X).iso e
  refine ⟨_,U.map i.hom (U.map (tAssoc X (Y n) Z).hom (U.cyl Z (hp n))),?_⟩
  have w : S.ten.cyl W x = S.map i.hom (S.ten.cyl _ x) := (S.ten.cyl_iso e x).symm
  rw [dist_comm,w,S.dist_map_hom, ← S.ten.cyl_assoc, S.dist_map_hom, S.dist_cyl]
  apply (mul_le_mul_of_nonneg_right (d n).le (S.mass_nonneg Z)).trans
  rw [mul_assoc, ← mass_tensor, S.mass_iso e]
  exact (lt_div_iff₀ hw |>.mp hn).le

end OAI.NumberTheory.Langlands.WireSys
