module

public import OAI.NumberTheory.RankCircuits.Freeze.Arrivals

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Crystal.Deck Harp Square Crystal.Port

set_option synthInstance.maxSize 4096

variable {E : Env} {z : Archive}

private theorem bead_unit_std (u : Job E) {w : Z} (hy : pr w ∈ E.level u.d)
    {p} (hp : u.Test p)
    (h c : ℕ) (m j : ℤ) (a b g z : Grid u.d) :
    let t := u.gate h w g /
      (u.gate h (m • w) a * (u.gate c (j • w) b * u.bow b z))
    t ≠ 0 ∧ ∀ σ : FinEmb u.K p, ‖σ t‖ = 1 := by
  have y : pr w ∈ u.main := E.level_mono u.d_dvd hy
  have y' (k : ℤ) : pr (k • w) ∈ u.main := by rw [map_zsmul]; exact u.main.zsmul_mem y _
  have A := u.gate_stamp h y g
  have B := u.gate_stamp h (y' m) a
  have C := u.gate_stamp c (y' j) b
  dsimp only
  refine ⟨div_ne_zero A.ne (mul_ne_zero B.ne (mul_ne_zero C.ne (u.bow.nz _ _))), fun σ => ?_⟩
  have f : ‖σ (u.bow b z)‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one u.d_pos.ne').mp
    rw [← norm_pow,← map_pow,← Bichar.nsmul_left,Grid.killed]
    simp
  rw [map_div₀,norm_div,map_mul,norm_mul,map_mul,norm_mul,A.unit hp,B.unit hp,C.unit hp,f]
  simp

theorem facet_unit {w} (hy : IsLabel E w) {p} (hp : TestPrime E p)
    (i : Iris E) (h c m j x) :
    UnitOver p (facet i h c w m j x) := by
  standardize with hy hp
  exact bead_unit_std _ hy hp ..

private theorem gleams_of_unit {f : Line E} {p}
    (e : ∀ x, UnitOver p (f x)) : Gleams p f := by
  standardize with e
  exact ⟨fun x => (e x).1,fun σ x => (e x).2 σ⟩

theorem bead_street {w} (hy : IsLabel z.E w) {s} (l : Low s)
    (a b h c m j) :
    z.Street s (bead a b h c w m j) := by
  rintro _ hp i rfl
  rw [show bead a b h c w m j i = play (beadWord a b h c w m j i) by standardize; rfl]
  refine (Gleams.unitAt (gleams_of_unit ?_) (z.pool_test l hp)).neutral
  intro x
  rw [show beadWord a b h c w m j i x = facet i h c w m j (ipair (a x) (b x)) by standardize; rfl]
  exact facet_unit hy (z.pool_test l hp) i h c m j _

theorem string_street {s} (l : Low s) (r t : Row) (Γ : Gamma z.E) (h c) {y} (hy : Stringed y)
    (m j) : z.Street s (string r t Γ h c y m j) :=
  string_closed _ _ _ _ _ _ _ _ _ .one (fun p q => p.mul q)
    (fun k => bead_street (hy k) l _ _ _ _ _ _)

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
