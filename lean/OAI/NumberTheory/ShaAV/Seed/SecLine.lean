module

public import OAI.NumberTheory.ShaAV.Seed.Sec
public import OAI.NumberTheory.ShaAV.Line.StandardLine

/-!
# Section spaces as pullbacks
-/

public section

namespace SAV.AV

open PV

variable (X : AV) [X.Standard]

lemma sec_eq (n l : ℕ) :
    X.sec n l = (X.pull X (n • ·) X.hyper ^ l).Γ := by
  have hu := (X.normer_unit n).pow l
  simp only [normerLine, Int.natAbs_natCast, natCast_zsmul, div_pow, ←pow_mul] at hu
  ext f
  rw [mem_sec, ←X.full.Γ_eq]
  exact hu.map_iff

lemma sec_of_form (n : ℕ) {l : ℕ} {f : X → ℂ} (hf : f ∈ X.forms l) :
    (fun x => f (n • x)) ∈ X.sec n l := by
  rw [sec_eq, ←map_pow]
  exact Line.comp_mem (X.forms_le_Γ _ hf) (X.reg_nsmul n)

lemma sec_translate {n l : ℕ} {y : X} (hy : n • y = 0)
    {f : X → ℂ} (hf : f ∈ X.sec n l) : (fun x => f (x-y)) ∈ X.sec n l := by
  rw [sec_eq] at hf ⊢
  have hr : X.Reg X (fun x => x-y) := (Reg.id X).sub (Reg.const X X y)
  have e : (n • ·) ∘ (fun x => x-y) = (n • ·) := by ext; simp [smul_sub, hy]
  have h := Line.comp_mem hf hr
  rw [map_pow, ←pull_comp (X.reg_nsmul n) hr, e] at h
  exact h

end SAV.AV
