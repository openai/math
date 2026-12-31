module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Rated.Mail
public import OAI.ArithmeticGeometry.Langlands.Pack.Prime

/-! Instantiation and cofinite good band. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open Analysis.Langlands ArithmeticGeometry.Langlands

open GaloisReciprocity Tiles Logic.Langlands.Pulse Real

variable [Scope]
variable {T : ∀ [Tick], ℝ}

lemma grows (ht : Huge (glim T)) (x : ℝ) : Often (x ≤ T) := by
  suffices glim x ≤ glim T by pulse [this]; exact id
  exact ((limited_std x).lt ht).le

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {X : Input p} {K : ℝ} {d : ℕ}


/-- Enough for both Travel and Sweep. -/
lemma good_band (X : Input p) (ht : Huge (glim T)) :
    Often (∀ k ∈ Pack.band (T/8) (2*T), k ∈ X.good) := by
  have fin : Set.Finite X.goodᶜ := X.cofinite
  obtain ⟨M,hM⟩ := (fin.image (fun k => log k.val)).bddAbove
  pulse [grows ht (8*M+1)] with h
  intro k hk
  by_contra e
  have lo : _ ≤ log k.val := (Pack.mem_band.mp hk).1
  have hi : log k.val ≤ M := hM ⟨k,e,rfl⟩
  linarith

variable {m : ∀ [Tick], ℕ}

lemma Armed.rated (h : Armed) (X : Input p) (pos : ∀ [Tick], 0 < m) :
    ∃ (K : ℝ) (d : ℕ) (c : ∀ [Tick], Cartridge X m), Rated K d c := by
  obtain ⟨K,d,_,f⟩ := h p X X.q (by exact_mod_cast Nat.succ_pos X.key.n)
  exact ⟨K,d,(fun [Tick] => (f m pos).choose), Often.pure pos,
    Often.pure (fun [Tick] => (f m pos).choose_spec)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
