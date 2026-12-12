module

public import OAI.NumberTheory.Vojta.Unbounded.Four.Arithmetic
public import OAI.NumberTheory.Vojta.Unbounded.Four.MarkedDivisor
public import OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.LocalSlopes
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

/-!
# Comparisons to usual heights, principal divisors, and automorphisms
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight

open OAI.NumberTheory.Transcendence.Arith Filter

variable {F : Type} [Field F] [Algebra K F] [IsCurve F] [RiemannRochBounds]

public lemma divHt_nonneg (P : Place F) {D : Divisor F} (hD : 0 ≤ D) :
    0 ≤ divHt P D :=
  Emb.mean_nonneg ((loc_tropical D).light P) (loc_nonneg P hD)

private lemma compare {D : Divisor F} {L} (h : Tropical D L) :
    ∃ C, ∀ P, |divHt P D - Emb.mean K (L P)| ≤ C :=
  (loc_tropical D).compare_abs h

public lemma divHt_divs (x : F) : ∃ C, ∀ P : Place F, |divHt P (divs x)| ≤ C := by
  obtain ⟨C, hC⟩ := compare (ld_tropical x)
  refine ⟨C, fun P => ?_⟩
  have e : Emb.mean K (ld x P) = 0 := Emb.product_formula (P.res x)
  simpa [e] using hC P

omit [RiemannRochBounds] in
private lemma logMax (v : Emb K) (a : K) :
    max (Real.log (v.abv a)) 0 = v.logsAff (fun _ : Unit => a) := by
  have hn := v.logsAff_nonneg (x := fun _ : Unit => a) (Set.finite_range _)
  refine le_antisymm (max_le ?_ hn) (v.logsAff_le (le_max_right _ _) (fun _ =>
    (Real.le_exp_log _).trans (Real.exp_le_exp.mpr (le_max_left _ _))))
  by_cases ha : a = 0
  · simpa [ha] using hn
  exact (Real.log_le_iff_le_exp (v.abv.pos ha)).mpr
    (v.abv_le_exp_logsAff (Set.finite_range fun _ => a) ())

public lemma divHt_poles (x : F) :
    ∃ C, ∀ P : Place F, |divHt P (poles x) - height (P.res x)| ≤ C := by
  obtain ⟨C, hC⟩ := compare ((ld_tropical x).sup .zero)
  refine ⟨C, fun P => ?_⟩
  have e : (ld x ⊔ 0) P = fun v => v.logsAff (fun _ : Unit => P.res x) :=
    funext fun v => logMax v (P.res x)
  rw [height, ← Emb.mean_logsAff (Set.finite_range _), ← e]
  exact hC P

variable {ι : Type}

omit [RiemannRochBounds] in
private lemma extend {α : Type} {f : α → ℝ} {C : ℝ}
    (h : ∀ᶠ p in cofinite, f p ≤ C) : ∃ C, ∀ p, f p ≤ C := by
  have hb : BddAbove (Set.range f) :=
    IsBoundedUnder.bddAbove_range_of_cofinite ⟨C, h⟩
  obtain ⟨c, hc⟩ := hb
  exact ⟨c, fun p => hc (Set.mem_range_self _)⟩

omit [RiemannRochBounds] in
private lemma logSup [Fintype ι] [Nonempty ι]
    (v : Emb K) (x : ι → K) (hx : ∀ i, x i ≠ 0) :
    (Finset.univ.sup' Finset.univ_nonempty fun i => Real.log (v.abv (x i))) = v.logs x := by
  have h0 : x ≠ 0 := Function.ne_iff.mpr ⟨_, hx (Classical.ofNonempty)⟩
  refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) (v.logs_le h0 fun i => ?_)
  · exact (Real.log_le_iff_le_exp (v.abv.pos (hx i))).mpr (v.abv_le_exp_logs (Set.finite_range _) i)
  · exact (Real.le_exp_log _).trans (Real.exp_le_exp.mpr
      (Finset.le_sup' (fun j => Real.log (v.abv (x j))) (Finset.mem_univ i)))

public lemma divHt_lineDiv [Finite ι] [Nonempty ι] (x : ι → F) (hx : ∀ i, x i ≠ 0) :
    ∃ C, ∀ P : Place F, |divHt P (lineDiv x) - hgt (fun i => P.res (x i))| ≤ C := by
  let := Fintype.ofFinite ι
  let L := Finset.univ.sup' Finset.univ_nonempty fun i => ld (x i)
  have ht : Tropical (lineDiv x) L :=
    Tropical.sup' _ _ (fun i => ld_tropical (x i))
  obtain ⟨C, hC⟩ := compare ht
  have hev : ∀ᶠ P : Place F in cofinite, ∀ i, P.res (x i) ≠ 0 :=
    eventually_all.mpr fun i => eventually_res_ne_zero (hx i)
  apply extend (C := C)
  filter_upwards [hev] with P hP
  have e : L P = fun v => v.logs (fun i => P.res (x i)) := by
    funext v
    unfold L
    rw [Finset.sup'_apply, Finset.sup'_apply]
    exact logSup v _ hP
  rw [hgt, ← Emb.mean_logs (Set.finite_range _), ← e]
  exact hC P

variable (σ : F ≃ₐ[K] F) (j : Place F ≃ Place F)
    (hord : ∀ P x, (j P).ord x = P.ord (σ x))
    (hres : ∀ P x, (j P).res x = P.res (σ x))

include hord hres

private lemma data_equiv {D : Divisor F} {L} (h : Tropical D L) :
    ∃ D', Tropical D' (fun P => L (j P)) ∧ ∀ P, D' P = D (j P) := by
  induction h with
  | zero => exact ⟨_, .zero, fun _ => rfl⟩
  | @of_ne_zero x _ =>
    have e : (fun P => ld x (j P)) = ld (σ x) := by
      funext P v
      rw [ld, ld, hres]
    rw [e]
    exact ⟨_, ld_tropical _, fun _ => by simp [hord]⟩
  | sub _ _ ih jh =>
    obtain ⟨_, h, eh⟩ := ih
    obtain ⟨_, g, eg⟩ := jh
    exact ⟨_, h.sub g, fun _ => by simp [eh, eg]⟩
  | sup _ _ ih jh =>
    obtain ⟨_, h, eh⟩ := ih
    obtain ⟨_, g, eg⟩ := jh
    exact ⟨_, h.sup g, fun _ => by simp [eh, eg]⟩

public lemma divHt_equiv (D D' : Divisor F) (hD : ∀ P, D' P = D (j P)) :
    ∃ C, ∀ P : Place F, |divHt (j P) D - divHt P D'| ≤ C := by
  obtain ⟨d, hd, ed⟩ := data_equiv σ j hord hres (loc_tropical D)
  have : d = D' := Finsupp.ext fun P => (ed P).trans (hD P).symm
  subst d
  exact hd.compare_abs (loc_tropical D')

end OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight
