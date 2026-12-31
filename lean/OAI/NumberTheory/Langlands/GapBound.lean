module

public import OAI.NumberTheory.Langlands.GateBound
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Formulating gate bounds for a kernel
-/

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

universe u

variable {N : Ac.{u}} [Abel N] [Tensor N] [Measured N]

section
variable [TensorMeasured N]

public theorem Spigot.IsRank.of_measured : Spigot.IsRank (len N) where
  nonneg := (len N).nonneg
  iso := (len N).iso
  bip := (len N).bip
  tensor := len_tObj

public theorem ActionA.RotorSpec.of_measured :
    (ActionA.regular N).RotorSpec (Langlands.len N) (Langlands.len N) where
  rank := .of_measured
  coherent := ActionA.regular_coherent N
  right_exact := tRight_exact
  len := len_tObj

end

variable {X Y Z : N}

omit [Abel N] [Measured N] in
private theorem carry_swap (f : Mor (X ⊗ₒ Y) Z) (E : N) :
    (tBraid E X).hom ▷ₐ Y ≫ₐ (ActionA.regular N).semi.carried f E =
      (tAssoc ..).hom ≫ₐ E ◁ₐ f ≫ₐ (tBraid ..).hom := by
  change _ ≫ₐ (tAssoc X E Y).hom ≫ₐ X ◁ₐ (tBraid E Y).hom ≫ₐ
    (tAssoc ..).inv ≫ₐ f ▷ₐ E = _
  rw [← raₐ% tHexagon, IsoA.hom_inv_seq, tBraid_nat]

public theorem GateBound.iff_gapBound [TensorExact N] (f : Mor (X ⊗ₒ Y) Z) (size err : ℝ) :
    GateBound (ActionA.regular N).semi (len N) (len N) f size err ↔ GapBound f.ker size err := by
  unfold GateBound GapBound
  apply forall_congr' fun E => forall_congr' fun _ => ?_
  have surj : Function.Surjective (tBraid E X).hom.push :=
    fun U => ⟨(tBraid E X).inv.push U, by simp [← Mor.seq_push]⟩
  let c : Mor ((X ⊗ₒ E) ⊗ₒ Y) (Z ⊗ₒ E) := (ActionA.regular N).semi.carried f E
  change (∀ U : Sb (X ⊗ₒ E), size * (len N).sb U ≤
    (len N).sb (c.push ((tRight Y).sub U)) + err * len N E) ↔ _
  rw [surj.forall]
  apply forall_congr' fun U => ?_
  have sw : ((tRight Y).map (tBraid E X).hom) ≫ₐ c =
      (tAssoc ..).hom ≫ₐ (tLeft E).map f ≫ₐ (tBraid ..).hom := carry_swap f E
  rw [(len N).sb_push_monic (tBraid ..).hom_monic, (tRight_exact Y).sub_push,
    ← Mor.seq_push, sw, Mor.seq_push, Mor.seq_push,
    (len N).sb_push_monic (tBraid ..).hom_monic, (tLeft_exact E).sub_ker]
  unfold gap
  rw [eq_sub_of_add_eq ((len N).sb_push_add _ _)]
  rfl

public theorem GapBound.iff_gateBound [TensorExact N] (K : Sb (X ⊗ₒ Y)) (size err : ℝ) :
    GapBound K size err ↔
      GateBound (ActionA.regular N).semi (len N) (len N) K.proj size err := by
  simpa only [Sb.ker_proj] using (GateBound.iff_gapBound K.proj size err).symm

variable {K : Sb (X ⊗ₒ Y)} {size err : ℝ}

public theorem GapBound.le_of_drip [TensorExact N] {v : Valve Y}
    (hv : v.Drip (ActionA.regular N).semi (len N) (len N) size)
    (hG : GapBound K size err) :
    rk ((X ◁ₐ v.feed ≫ₐ (tAssoc ..).inv).pull ((tRight v.battery).sub K)) ≤ err := by
  have h := hv K.proj _ ((iff_gateBound ..).mp hG)
  change rk (X ◁ₐ v.feed ≫ₐ (tAssoc ..).inv ≫ₐ (tRight v.battery).map K.proj).ker ≤ err at h
  rwa [← Mor.seq_assoc, Mor.ker_seq, ← (tRight_exact _).sub_ker, Sb.ker_proj] at h

variable [TensorMeasured N] {A B : N} {w : Spigot (Y ⊗ₒ B)}

public theorem GapBound.drip [ThickValveAPI.{u, u}]
    (hs : 0 < size) (ha : len N A = size) (hb : len N B = size⁻¹)
    (hw : w.Rotor (len N)) (hG : GapBound K size err) :
    let v := thickValve A B w
    rk ((X ◁ₐ v.feed ≫ₐ (tAssoc ..).inv).pull ((tRight v.battery).sub K)) ≤ err :=
  hG.le_of_drip (ThickValveAPI.drip ActionA.RotorSpec.of_measured.semi hs ha hb hw)

/-! ### Ranks of the source and battery -/

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {N : Ac} [Tensor N] {r : N → ℝ} {size : ℝ} {Y A B : N} {w : Spigot (Y ⊗ₒ B)}

public theorem thickValve_rank_source (hr : Spigot.IsRank r) (ha : r A = size)
    (hw : w.Rotor r) : r (thickValve A B w).source = size := by
  simp [thickValve, hr.tensor, hw.rank, ha]

public theorem thickValve_rank_battery (hr : Spigot.IsRank r) (hs : 0 < size)
    (ha : r A = size) (hb : r B = size⁻¹) (hw : w.Rotor r) :
    r (thickValve A B w).battery = 1 := by
  simp [thickValve, hr.tensor, hw.rank, ha, hb, hs.ne']

end OAI.NumberTheory.Langlands
