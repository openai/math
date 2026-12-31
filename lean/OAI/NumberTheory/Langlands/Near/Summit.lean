module

public import OAI.NumberTheory.Langlands.Near.Flat
public import OAI.NumberTheory.Langlands.Near.Slice

/-!
# The snow tower and its flat functions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open ArithmeticGeometry.Langlands

open NearDisc

variable (p : ℕ) [Fact p.Prime]

/-- Compatible roots of disk coordinate. -/
def summit : Tower p (Snow p) where
  root n x := ⟨melt n x, melt_le _ _⟩
  pow n x := Subtype.ext (x.val.val_pow_p n)
  surj n a := by
    obtain ⟨x,e⟩ := melt_lift a.property
    refine ⟨x ^ p ^ n, Subtype.ext ?_⟩
    change melt n _ = _
    rw [map_pow,← e]
    simpa using melt_pow 0 n x

variable {p}

lemma summit_var (n : ℕ) (t : Snow p) :
    (summit p).variableAt n t = melt n t := rfl

abbrev summitBase (p : ℕ) [Fact p.Prime] := (summit p).scalar

variable {H : Type} [Group H] [TopologicalSpace H]
  (S : Samples (summitBase p) H) {U : Levels H}

abbrev Wintry (U : Levels H) := Flurry (S.slice U)

lemma wintry_var (U : Levels H) : Wintry S U Prod.fst :=
  fun n => S.slice_base U ((summit p).var_mem n)

lemma wintry_anti {V : Levels H} (h : U ≤ V) {x} (hx : Wintry S V x) :
    Wintry S U x := fun n => S.slice_anti h (hx n)

lemma wintry_deck {x} (hx : Wintry S U x) (k : H) :
    Wintry S U (fun t => x (t.1,t.2*k)) := fun n => S.deck_slice k (hx n)

lemma wintry_level {x} (hx : Wintry S U x) (k : H) (hk : k ∈ U) (t h) :
    x (t,h*k) = x (t,h) :=
  ext_melt fun n => DFunLike.congr_fun (S.level_slice (hx n) k hk) (t,h)

variable [IsTopologicalGroup H] [CompactSpace H]

lemma wintry_scalar {x} (hx : Wintry S U x)
    (hi : ∀ t h, x (t,h) = x (t,1)) :
    ∃ (n : ℕ) (s : Finset ℕ) (c : ℕ → Snow p), ∀ t h,
      ‖x (t,h) - ∑ i ∈ s, c i * chill n t ^ i‖ ≤ err p := by
  let a := flake (fun t => x (t,1)) 0
  have ea : base a = flake x 0 := Row.ext fun th => congrArg (melt 0) (hi th.1 th.2).symm
  obtain ⟨n,s,d,bd,gap⟩ := (summit p).approximate
    (S.scalar_slice (ea.symm ▸ hx 0)) (tidy_flake _ _) (err_pos p) (err_small p).le
  choose c ec using fun i => melt_lift (bd i)
  refine ⟨n,s,c,fun t h => ?_⟩
  rw [hi t h]
  apply melt_back le_rfl
  rw [norm_sub_rev]
  refine NA.sub_trans_le (melt_sums ..) ?_
  rw [norm_sub_rev]
  simpa only [map_mul,map_pow,ec,melt_chill,Nat.add_zero,Row.sub_apply,Row.sum_apply,
    Row.smul_apply,Row.pow_apply,summit_var,smul_eq_mul,flake_apply] using
    (Row.le _ t).trans gap

variable {S}

/-- Approximate flat trace-one lemma, with any denominator of norm <1. -/
lemma Purity.wintry_trace (pu : Purity S) (U : Levels H)
    {d : Snow p} (dp : 0 < ‖d‖) (do' : ‖d‖ < 1)
    {r : ℝ} (re : err p < r) (ro : r < 1) :
    ∃ x, Wintry S U x ∧ ∀ t, ‖(∑ i, x (t,rep U i)) - d‖ ≤ r := by
  obtain ⟨f,hf,tr,b⟩ := pu.slice_trace U ((one_lt_inv₀ dp).mpr do')
  let z := melt 0 d • f
  have zb : ‖z‖ ≤ 1 := by
    rw [norm_smul,norm_melt]
    exact (mul_le_mul_of_nonneg_left b dp.le).trans_eq (mul_inv_cancel₀ dp.ne')
  obtain ⟨x,hx,gap⟩ := (pu.slice_roots U re ro.le).frost (S.closed_slice U)
    ((err_pos p).trans re).le ro ((S.slice U).smul_mem hf (melt 0 d)) zb
  have trgap := (norm_sumAt (rep U) _).trans gap
  rw [map_sub,map_smul,tr] at trgap
  refine ⟨x,hx,fun t => melt_back re.le (NA.sub_trans_le ((melt_sums ..).trans re.le) ?_)⟩
  simpa [sumAt_apply] using (Row.le _ t).trans trgap

end OAI.NumberTheory.Langlands.Near
