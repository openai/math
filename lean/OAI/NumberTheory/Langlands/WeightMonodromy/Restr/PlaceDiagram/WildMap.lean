module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.PlaceDiagram.PlaceMap
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Wild
public import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Wild laws transport under exact scaling functors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.PlaceDiagram

open scoped Ac

variable {A G V : Type}
  {C D : Ac} [Abel C] [Abel D]
  {p : PlaceDiagram C A G} {W : World V A G} {v : V}
  {P : PhaseData G} {n k : ℝ} {F : AF C D}

lemma sub_group (e : F.Exact) (r w X l t Y) :
    F.sub (p.group r w X l t Y) = (p.map F).group r w X l t Y :=
  e.sub_range _

lemma sub_joint (e : F.Exact) {ι : Type} [Fintype ι] (r) (w : ι → ℝ) (J x l t) :
    F.sub (p.joint r w J x l t) = (p.map F).joint r w J x l t := by
  classical
  unfold joint
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, e.sub_sup, ih, e.sub_range]
    rfl

variable [Measured C] [Measured D] {r l t : ℝ}

theorem TiltLaw.map {w X z} (h : p.TiltLaw P n r w X l t z) (s : F.Scales k) :
    (p.map F).TiltLaw P (k*n) r w X l t (fun d => F.sub (z d)) where
  mono h₁ h₂ h₃ := F.sub_mono (h.mono h₁ h₂ h₃)
  len_group h₁ h₂ h₃ _ hY := by
    rw [← sub_group s.exact, ← s.exact.sub_inf, ← s.exact.sub_inf, s.sb_mul, s.sb_mul,
      ← mul_sub, h.len_group h₁ h₂ h₃ hY]
    simp only [mul_assoc]
  split h₁ h₂ _ _ hYZ := by
    have a := congrArg F.sub (h.split h₁ h₂ hYZ)
    simpa only [s.exact.sub_inf, s.exact.sub_sup, sub_group s.exact] using a
  sandwich h₁ h₂ _ hs := by
    have a := h.sandwich h₁ h₂ hs
    have b := F.sub_mono a.1
    have c := F.sub_mono a.2
    rw [s.exact.sub_inf, s.exact.sub_range, s.exact.sub_range] at b
    rw [s.exact.sub_sup, s.exact.sub_range, s.exact.sub_range] at c
    exact ⟨b, c⟩

variable [Fintype A]

theorem HasTilt.map (h : p.HasTilt W v P n r l t) (s : F.Scales k) :
    (p.map F).HasTilt W v P (k*n) r l t := by
  obtain ⟨z, law, matchZ⟩ := h
  refine ⟨fun w X d => F.sub (z w X d), fun _ _ hw hX => (law hw hX).map s, ?_⟩
  intro w u X Y hw hu hX hY hs he x hx hr d h₁ h₂
  have a := congrArg F.sub (matchZ hw hu hX hY hs he hx hr h₁ h₂)
  simp only [s.exact.sub_sup, s.exact.sub_range, s.exact.sub_push] at a
  exact a

theorem Wild.map (h : p.Wild W v P n) (s : F.Scales k) :
    (p.map F).Wild W v P (k*n) where
  sheet hx _ hr w J hw hJ ha hu _ _ hlt := by
    rw [← sub_joint s.exact, s.sb_mul, h.sheet hx hr w J hw hJ ha hu hlt]
    simp only [mul_assoc]
  reset ha _ _ hyx hxy hy _ hr w J hw hJ ha' _ hb hf _ hc _ _ hlt := by
    have a := h.reset ha hyx hxy hy hr w J hw hJ ha' hb hf hc hlt
    constructor
    · intro hd
      have b := F.sub_mono (a.1 hd)
      rw [s.exact.sub_ker, sub_joint s.exact] at b
      exact b
    · intro hd
      have b := F.sub_mono (a.2 hd)
      rw [s.exact.sub_ker, sub_joint s.exact] at b
      exact b
  coincide r _ _ hw hu _ _ hX hY _ hs he _ _ hlt dep := by
    obtain ⟨f, monic, eq⟩ := h.coincide r hw hu hX hY hs he hlt dep
    refine ⟨F.map f, s.exact.map_monic monic, ?_⟩
    intro x hx hr
    have a := congrArg F.map (eq hx hr)
    rw [F.map_seq] at a
    exact a
  defect r _ hw _ _ _ hX _ hYZ _ _ hlt := by
    have a := mul_le_mul_of_nonneg_left (h.defect r hw hX hYZ hlt) s.nonneg
    rw [← s.sb_mul, s.exact.sub_inf, sub_group s.exact, sub_group s.exact] at a
    simpa only [mul_assoc] using a
  tilt r l t := (h.tilt r l t).map s

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.PlaceDiagram
