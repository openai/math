module

public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid.GridOp
import Mathlib.Tactic.Linarith

/-!
# Big sign displacement on the grid

Coordinate change for invoking SignAPI.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid
open bipro NFlag

variable {C : Ac} [Abel C] [Measured C] {W : C} {n : ℕ}

section
variable {I K R J : Type} [Finite I] [Finite K] [Finite R] [Finite J]

lemma switch_le [Nonempty I] (F G : NFlag n (Sb (copies I W))) :
    F.switchRms ≤ G.switchRms + 2 * F.rms G := by
  have e : (F.replicate I).rms (G.replicate I) = F.rms G :=
    (F.pairScale_tile G (Equiv.refl (I × I))).rms (by exact_mod_cast Nat.card_pos)
  have eo : G.other.rms F.other = F.rms G := by
    rw [rms_comm, other, other, NFlag.reindex, NFlag.reindex, rms_along, e]
  have e₁ := (F.replicate I).rms_triangle (G.replicate I) F.other
  have e₂ := (G.replicate I).rms_triangle G.other F.other
  unfold switchRms
  linarith

lemma switch_inner [Nonempty J] [Nonempty K] (e : K × R ≃ I)
    (F : NFlag n (Sb (copies I (copies J W)))) (Z : NFlag n (Sb (copies R W)))
    (h : ∀ a (x : I → J → El W), tuple (fun i => tuple (x i)) ∈ F.ge a ↔
      ∀ k j, tuple (fun r => x (e (k,r)) j) ∈ Z.ge a) :
    F.switchRms = Z.switchRms := by
  let d : (I × I) × J ≃ (K × K × J) × (R × R) := {
    toFun := fun ((i,l),j) => (((e.symm i).1,(e.symm l).1,j), (e.symm i).2, (e.symm l).2)
    invFun := fun ((k,l,j),r,s) => ((e (k,r),e (l,s)),j)
    left_inv := by rintro ⟨⟨i,l⟩,j⟩; simp
    right_inv := by rintro ⟨⟨k,l,j⟩,r,s⟩; simp
  }
  let p := (copies.packProd W (Equiv.refl ((I × I) × J))).symm
  have base : F.replicate I = (((Z.replicate R).tile d).along p) := by
    ext a : 1
    apply Sb.ext_tuple₂
    intro x
    rw [ge_replicate]
    change _ ↔ _ ∈ (((Z.replicate R).tile d).ge a).group (Equiv.refl _)
    rw [ge_tile, ge_replicate]
    simp [h,d,Prod.forall]
    refine ⟨fun l _ _ _ _ => l _ _ _, fun l i k j => ?_⟩
    obtain ⟨⟨a,r⟩,rfl⟩ := e.surjective i
    exact l a k j r
  have alt : F.other = ((Z.other.tile d).along p) := by
    ext a : 1
    apply Sb.ext_tuple₂
    intro x
    change _ ↔ _ ∈ ((Z.other.tile d).ge a).group (Equiv.refl _)
    simp [other,h,d,Prod.forall]
    refine ⟨fun l _ _ _ _ => l _ _ _, fun l i k j => ?_⟩
    obtain ⟨⟨a,r⟩,rfl⟩ := e.surjective i
    exact l k a j r
  rw [switchRms, base, alt, rms_along]
  exact ((Z.replicate R).pairScale_tile Z.other d).rms (by exact_mod_cast Nat.card_pos)
end

namespace PolyBasis

variable {Λ Y K : Type} [CommRing Λ] [Fintype Y] [DecidableEq Y]
  [Fintype K] [DecidableEq K] {s : Y → Λˣ} {d t : ℕ}
  (B : PolyBasis K s d t)
  {R I : Type} [Fintype R] [DecidableEq R] [Fintype I]
  (φ : Λ →+* Mor W W) (e : K × R ≃ I)

lemma ref_switch [Nonempty Y] (Z : NFlag n (Sb (copies R W))) (hz : Invariant φ Z) :
    ((Z.replicate Y).along (B.toOuter φ e)).switchRms = Z.switchRms := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  let : Nonempty K := ⟨(B.chart y).2.1⟩
  let : Nonempty (Fin d × Fin B.n) := ⟨(B.chart y).1,(B.chart y).2.2⟩
  apply switch_inner e
  intro a x
  rw [B.toOuter_ref φ e Z hz, Sb.mem_group, Sb.mem_replicate]
  simp only [layout, Equiv.coe_fn_mk]
  constructor
  · rintro h k ⟨j,l⟩
    simpa using h (B.chart.symm (j,k,l))
  exact fun h _ => h _ _

lemma switch_close [Nonempty Y] [Nonempty I] {Z : NFlag n (Sb (copies R W))}
    {H : NFlag n (Sb (copies (Y × R) W))} {D : ℕ}
    (hz : Invariant φ Z)
    (fwd : Loss (aid _) H (Z.replicate Y) D)
    (bwd : Loss (aid _) (Z.replicate Y) H D) :
    Z.switchRms ≤ (H.along (B.toOuter φ e)).switchRms + 2 * D := by
  rw [← B.ref_switch φ e Z hz]
  apply (switch_le _ _).trans
  rw [rms_along]
  gcongr
  exact rms_le _ _ _ (fun i => Mor.sends_aid_iff.mp (bwd i))
    (fun i => Mor.sends_aid_iff.mp (fwd i))

variable [Algebra ℚ Λ] [DecidableEq I] [QLinear C]

lemma pull_motion (H : NFlag n (Sb (copies (Y × R) W))) (r : K → ℚ)
    (m : MatIso I I) (hm : m.mat = Matrix.diagonal (fun i => r (e.symm i).1)) :
    ∃ (σ : IsoA (copies (Y × R) W) _) (g : Y → Λ),
      σ.hom = op φ (Matrix.diagonal (fun x => g x.1)) ∧
      H.d1 (H.along σ) =
        (H.along (B.toOuter φ e)).d1 ((H.along (B.toOuter φ e)).along (m.iso _)) := by
  let p := B.toOuter φ e
  let r' := fun k => algebraMap ℚ Λ (r k)
  refine ⟨(p.trans (m.iso _)).trans p.symm, fun y => r' (B.chart y).2.1, ?_, ?_⟩
  · have mat : m.mat.map (algebraMap ℚ Λ) = Matrix.diagonal (fun i => r' (e.symm i).1) := by
      rw [hm]
      ext i j
      simp only [Matrix.map_apply, Matrix.diagonal_apply]
      split
      · rfl
      · exact _root_.map_zero _
    rw [← B.outer_diag e r', ← mat]
    apply Mor.ext
    intro x
    rw [IsoA.trans_hom, IsoA.trans_hom, Mor.seq_apply, Mor.seq_apply]
    apply p.hom_monic
    rw [IsoA.symm_hom, IsoA.inv_hom_apply]
    exact (B.toOuter_gate φ e m.mat x).symm
  · have h := ((H.along p).pairScale_along ((H.along p).along (m.iso _)) p.symm).d1
    rw [one_mul, along_symm, along_seq H, along_seq] at h
    rwa [along_seq H]

lemma slit [Nonempty Y] [Nonempty I] {h} (hd : d = 2*h) {a D : ℕ}
    {F : NFlag n (Sb (copies (Y × R) W))}
    {Z : NFlag n (Sb (copies R W))}
    (inv : Invariant φ F) (hz : Invariant φ Z)
    (dropLoss : Loss (op φ (B.deg R (dropDeg Λ d h))) F F a)
    (fwd : Loss (aid _) F (Z.replicate Y) D)
    (bwd : Loss (aid _) (Z.replicate Y) F D)
    (motion : ∀ (P : C) (H : NFlag n (Sb (copies I P))),
      Z.switchRms ≤ H.switchRms + 2 * D →
      (∀ (M : Matrix I I ℚ) k, Loss (op φ (B.outer e (M.map (algebraMap ℚ Λ)))) F F k →
        H.MatLoss M k) →
      ∃ (m : MatIso I I) (r : K → ℚ), m.mat = Matrix.diagonal (fun i => r (e.symm i).1) ∧
        2 * (a+100:ℝ) * len C (copies I P) ≤ H.d1 (H.along (m.iso P))) :
    SlitAt (shift φ s).sub usualRank F.state h t ((B.rail R φ).band h) (a:ℤ) := by
  apply B.slit_of_motion φ e hd inv hz dropLoss fwd bwd
  intro H fw bw loss
  obtain ⟨m,r,hm,big⟩ := motion _ _ (B.switch_close φ e hz fw bw)
    (fun _ _ h => B.toOuterLoss φ e H (loss _ _ h))
  obtain ⟨σ,g,eq,disp⟩ := B.pull_motion φ e H r m hm
  refine ⟨σ,g,eq,?_⟩
  rwa [disp,(len C).iso (B.toOuter φ e)]

end PolyBasis
end OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid
