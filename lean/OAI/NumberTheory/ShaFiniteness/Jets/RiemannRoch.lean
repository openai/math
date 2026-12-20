module

public import OAI.NumberTheory.ShaFiniteness.Jets.Principal

/-!
# Riemann–Roch, divisor formulation

We use a quick dimension argument directly from the characterization
of principal divisors; this avoids needing a linear identification of
our spaces of functions with the theta section spaces of `EC.RR`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.FF

open OAI.NumberTheory.RankCircuits.EC Divisor Filter Module Function

variable {E : Geo} {f g : FF E} {D D' : Divisor} {P : Pt}

/-- Pole bound by an arbitrary divisor. -/
def Fits (f : FF E) (D : Divisor) : Prop := ∀ P, f.Van P (-D P)

lemma fits_zero (D) : (0 : FF E).Fits D := fun _ => van_zero ..

lemma Fits.add (h : f.Fits D) (k : g.Fits D) : (f+g).Fits D :=
  fun P => (h P).add (k P)

lemma Fits.sub (h : f.Fits D) (k : g.Fits D) : (f-g).Fits D :=
  fun P => (h P).sub (k P)

lemma Fits.smul (h : f.Fits D) (c : ℂ) : (c • f).Fits D :=
  fun P => (h P).smul c

lemma Fits.mul (h : f.Fits D) (k : g.Fits D') : (f*g).Fits (D+D') :=
  fun P => ((h P).mul (k P)).mono (by rw [Finsupp.add_apply]; omega)

lemma Fits.pow (h : f.Fits D) (n : ℕ) : (f ^ n).Fits (n • D) :=
  fun P => ((h P).pow n).mono (by simp)

lemma Fits.mono (h : f.Fits D) (le : D ≤ D') : f.Fits D' :=
  fun P => (h P).mono (neg_le_neg (le P))

lemma Fits.reg (h : f.Fits D) (hp : D P = 0) : f.Reg P :=
  (h P).reg (by omega)

lemma HasDiv.fits (h : f.HasDiv D) : f.Fits (-D) := fun P => by simpa using (h P).van

lemma HasDiv.fits_iff (h : f.HasDiv D) : f.Fits D' ↔ -D' ≤ D :=
  forall_congr' fun P => (h P).van_iff

lemma Fits.hasDiv (h : f.Fits D) (hne : f ≠ 0) (hd : degree D ≤ 0) : f.HasDiv (-D) := by
  obtain ⟨d,k⟩ := exists_div hne
  rwa [eq_of_degree (k.fits_iff.mp h) (by rw [k.deg, map_neg]; omega)]

lemma Fits.zero_of_degree (h : f.Fits D) (hd : degree D < 0) : f = 0 := by
  by_contra ne
  have := (h.hasDiv ne hd.le).deg
  rw [map_neg] at this
  omega

lemma Fits.zero_of_abel (h : f.Fits D) (hd : degree D ≤ 0) (ha : abelSum D ≠ 0) : f = 0 := by
  by_contra ne
  exact ha (by simpa using (h.hasDiv ne hd).abel)

lemma fits_jump_exists (E : Geo) (P) (hd : 0 < degree D)
    (ha : degree D = 1 → abelSum D ≠ P) :
    ∃ f : FF E, f.Fits D ∧ f.Jump P (-D P) := by
  obtain ⟨D',he,hdeg,hab,hp⟩ : ∃ D', 0 ≤ D' ∧ degree D' = degree D ∧
      abelSum D' = abelSum D ∧ D' P = 0 := by
    by_cases h : degree D = 1
    · exact ⟨atom (abelSum D), atom_nonneg _, by simp [h], by simp, atom_ne (Ne.symm (ha h))⟩
    let n := (degree D - 2).toNat
    obtain ⟨Q,hQ⟩ := exists_ne P
    let S := abelSum D - n • Q
    obtain ⟨R,hR,hR'⟩ := ((eventually_cofinite_ne P).and (eventually_cofinite_ne (S-P))).exists
    refine ⟨n • atom Q + atom R + atom (S-R), add_nonneg (add_nonneg
      (nsmul_nonneg (atom_nonneg _) _) (atom_nonneg _)) (atom_nonneg _), ?_, ?_, ?_⟩
    · simp; omega
    · simp only [map_add, map_nsmul, abelSum_atom, S]; abel
    · simp [atom_ne hQ.symm, atom_ne hR.symm, atom_ne (show P ≠ S-R by
        intro e; exact hR' (by rw [e]; abel))]
  obtain ⟨f,k⟩ := principal_exists E (D := D'-D) (by simp [hdeg]) (by simp [hab])
  exact ⟨f, k.fits_iff.mpr (by simpa using he), (k P).congr (by simp [hp])⟩

lemma fits_sub_atom :
    f.Fits (D - atom P) ↔ f.Fits D ∧ f.Van P (-D P + 1) := by
  constructor
  · intro h
    exact ⟨h.mono (sub_le_self _ (atom_nonneg _)),
      (h P).mono (by rw [Finsupp.sub_apply, atom_self]; omega)⟩
  · rintro ⟨h,hp⟩ Q
    rw [Finsupp.sub_apply]
    by_cases he : Q = P
    · subst Q; exact hp.mono (by rw [atom_self]; omega)
    rw [atom_ne he, sub_zero]
    exact h Q

def space (E : Geo) (D : Divisor) : Submodule ℂ (FF E) where
  carrier := {f | f.Fits D}
  zero_mem' := fits_zero D
  add_mem' := Fits.add
  smul_mem' c _ h := Fits.smul h c

lemma mem_space : f ∈ space E D ↔ f.Fits D := Iff.rfl

lemma space_fits (f : space E D) : f.val.Fits D := f.property

lemma space_mono (le : D ≤ D') : space E D ≤ space E D' :=
  fun _ h => Fits.mono h le

lemma space_step (hf : f.Fits D) (hp : f.Jump P (-D P)) :
    Nonempty ((ℂ × space E (D - atom P)) ≃ₗ[ℂ] space E D) := by
  let L : (ℂ × space E (D - atom P)) →ₗ[ℂ] space E D :=
    { toFun := fun x => ⟨x.2.val + x.1 • f,
        (fits_sub_atom.mp (space_fits x.2)).1.add (hf.smul x.1)⟩
      map_add' := by intros; ext; simp [add_smul]; abel
      map_smul' := by intros; ext; simp [smul_add, mul_smul] }
  refine ⟨LinearEquiv.ofBijective L ⟨(injective_iff_map_eq_zero L).mpr ?_, ?_⟩⟩
  · rintro ⟨c,g⟩ h
    have he : g.val + c • f = 0 := congrArg Subtype.val h
    have hc : c = 0 := by
      by_contra ne
      apply (hp.smul ne).not_succ
      rw [eq_neg_of_add_eq_zero_right he]
      exact (fits_sub_atom.mp (space_fits g)).2.neg
    subst c
    exact Prod.ext rfl (Subtype.ext (by simpa using he))
  · intro g
    let c := (g.val / f).eval P
    have hg := space_fits g
    refine ⟨(c, ⟨g.val - c • f, fits_sub_atom.mpr
      ⟨hg.sub (hf.smul c), (hg P).cancel_jump hp⟩⟩), Subtype.ext ?_⟩
    exact sub_add_cancel ..

lemma rr_aux (E : Geo) (D : Divisor) (hd : 0 ≤ degree D)
    (ha : degree D = 0 → abelSum D ≠ 0) :
    FiniteDimensional ℂ (space E D) ∧ finrank ℂ (space E D) = (degree D).toNat := by
  induction eqn : (degree D).toNat generalizing D with
  | zero =>
    have hd0 : degree D = 0 := by omega
    have : space E D = ⊥ :=
      eq_bot_iff.mpr fun _ h => Fits.zero_of_abel h hd0.le (ha hd0)
    rw [this]; exact ⟨inferInstance, by simp⟩
  | succ n ih =>
    obtain ⟨P,hP⟩ := exists_ne (abelSum D)
    obtain ⟨f,hf,hp⟩ := fits_jump_exists E P (D := D) (by omega) (fun _ => hP.symm)
    obtain ⟨e⟩ := space_step hf hp
    have : degree (D - atom P) = n := by simp; omega
    obtain ⟨hfin,hr⟩ := ih (D - atom P) (by omega)
      (fun _ => by simp [sub_ne_zero, hP.symm]) (by omega)
    refine ⟨FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective, ?_⟩
    rw [← e.finrank_eq, finrank_prod, finrank_self, hr]
    omega

lemma rr (E : Geo) (hd : 0 < degree D) :
    finrank ℂ (space E D) = (degree D).toNat :=
  (rr_aux E D hd.le (by intro h; omega)).2

instance (E : Geo) (D : Divisor) : FiniteDimensional ℂ (space E D) := by
  let D' := D⁺ + atom 0
  have hd : 0 < degree D' := by
    have := degree_nonneg (posPart_nonneg D)
    simp [D']; omega
  have := (rr_aux E D' hd.le (fun h => by omega)).1
  have le : space E D ≤ space E D' :=
    space_mono ((le_posPart D).trans (le_add_of_nonneg_right (atom_nonneg _)))
  exact FiniteDimensional.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)

/-- Lower bound valid for every degree (convenient for codimension bounds). -/
lemma degree_le_finrank (E : Geo) (D : Divisor) : degree D ≤ finrank ℂ (space E D) := by
  by_cases hd : 0 < degree D
  · rw [rr E hd]; omega
  omega

end OAI.NumberTheory.ShaFiniteness.Jets.FF
