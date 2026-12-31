module

public import OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Block
public import OAI.NumberTheory.Langlands.WD.PureBounds

/-!
# Largest block detected on the rim

For a pure Weil–Deligne pair, the minimal polynomial on tensor
square coinvariants (+ unit) sees the largest Frobenius block
through excess multiplicity on the rim. Here assume split;
later obtained from purity.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits

open Extensions

open Module

open WeilDegree Function _root_.Polynomial

variable {k W : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  {D : WD k W} {w : ℝ}

def square (D : WD k W) : FRep k W := (D.tensor D).coinv.prod 1

def squareMin (D : WD k W) (g : W) := minpoly k ((square D).ρ g)

def radius (g : W) (w : ℝ) := (q W : ℝ) ^ ((deg g : ℝ) * w)

variable (g : W)

section

omit [TopologicalSpace W] [WeilDegree W] [CharZero k]

variable {U V : FRep k W}

private lemma size_iso (h : U.Iso V) :
    largest (U.ρ g) ≤ largest (V.ρ g) := by
  obtain ⟨e⟩ := h.symm
  exact largest_le_quotient e.toLinearMap (e.comm g) e.surjective

private lemma size_pi {I : Type} [Finite I] {Z : I → FRep k W} {n}
    (h : ∀ i, largest ((Z i).ρ g) ≤ n) :
    largest ((FRep.pi Z).ρ g) ≤ n := largest_pi_bound h

omit [IsAlgClosed k]

private lemma min_div (f : U →ₗ[k] V) (hf : Semiconj f (U.ρ g) (V.ρ g)) (hs : Surjective f) :
    minpoly k (V.ρ g) ∣ minpoly k (U.ρ g) :=
  minpoly.dvd _ _ (Jordan.aeval_eq_zero_of_surjective f hf hs _ (minpoly.aeval ..))

private lemma min_iso (h : U.Iso V) :
    minpoly k (V.ρ g) ∣ minpoly k (U.ρ g) := by
  obtain ⟨e⟩ := h
  exact min_div g e.toLinearMap (e.comm g) e.surjective

private lemma min_left :
    minpoly k (U.ρ g) ∣ minpoly k ((U.prod V).ρ g) :=
  min_div g (LinearMap.fst ..) (fun _ => rfl) (fun x => ⟨(x,0), rfl⟩)

private lemma min_pi {I : Type} [Finite I] {Z : I → FRep k W} (i : I) :
    minpoly k ((Z i).ρ g) ∣ minpoly k ((FRep.pi Z).ρ g) :=
  min_div g (LinearMap.proj i) (fun _ => rfl) (Function.surjective_eval _)

private lemma min_roots {x : k} (h : x ∈ (minpoly k (U.ρ g)).roots) : x ∈ U.roots g :=
  Multiset.mem_of_le (roots.le_of_dvd (LinearMap.charpoly_monic _).ne_zero
    (LinearMap.minpoly_dvd_charpoly _)) h

end

private lemma size_tate (U : FRep k W) (b : ℤ) :
    largest ((U.tateWeil b).ρ g) = largest (U.ρ g) := by
  have ne : (q W : k) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt (show 1 < q W from one_lt_q)).ne'
  have e : (U.tateWeil b).ρ g = ((q W : k)^deg g)^b • U.ρ g :=
    LinearMap.ext (U.tateWeil_apply b g)
  rw [e]
  exact largest_smul _ (zpow_ne_zero _ (zpow_ne_zero _ ne))

lemma size_square {m} (h : largest (D.r.ρ g) ≤ m+1) :
    largest ((square D).ρ g) ≤ 2*m+1 := by
  have l : largest ((D.tensor D).r.ρ g) ≤ 2*m+1 := tensor_upper _ h
  obtain ⟨_, π, ses⟩ := (D.tensor D).ses_range_coinv
  have l' : largest ((D.tensor D).coinv.ρ g) ≤ 2*m+1 :=
    le_trans (largest_le_quotient π.toLinearMap (π.comm g) ses.surjective) l
  have o : largest ((1 : FRep k W).ρ g) ≤ 1 := by
    rw [largest_le_iff, defect]
    change ((1 : End k k) - Jordan.ss 1)^1 = 0
    simp
  exact largest_prod_bound l' (o.trans (by omega))

private lemma find_top (hs : D.Split) {b} (hb : D.N ^ b = 0) {m}
    (hm : m < largest (D.r.ρ g)) : ∃ i : Fin b, m < largest ((D.top i).ρ g) := by
  by_contra! h
  apply hm.not_ge
  refine (size_iso g (hs.r_iso hb)).trans (size_pi g (fun i => size_pi g (fun j => ?_)))
  rw [size_tate]
  exact h i

private def diag (D : WD k W) (m : ℕ) :=
  ((D.top m).tensor (D.top m)).tateWeil m

private lemma diag_size {i m : ℕ} (hi : m < largest ((D.top i).ρ g)) :
    2*m < largest ((diag D i).ρ g) := by
  obtain ⟨t, ht⟩ : ∃ t, largest ((D.top i).ρ g) = t+1 :=
    ⟨largest ((D.top i).ρ g) - 1, by omega⟩
  have e : largest (((D.top i).tensor (D.top i)).ρ g) = 2*t+1 :=
    tensor_exact (Group.isUnit g |>.map (D.top i).ρ) ht
  rw [diag, size_tate, e]
  omega

omit [IsAlgClosed k] in
private lemma diag_dvd (hs : D.Split) {b} (hb : D.N ^ b = 0) (i : Fin b) :
    minpoly k ((diag D i).ρ g) ∣ squareMin D g := by
  unfold squareMin square
  refine dvd_trans ?_ (min_left g (U := (D.tensor D).coinv) (V := 1))
  have iso := (WD.Split.iso_tensorModel hb hb hs hs).coinv.trans (D.coinv_tensorModel D b b)
  refine dvd_trans ?_ (min_iso g iso)
  let Z (i j : Fin b) (t : Fin (min i.val j.val + 1)) :=
    ((D.top i).tensor (D.top j)).tateWeil t.val
  refine dvd_trans ?_ (min_pi g (Z := fun i => FRep.pi fun j => FRep.pi (Z i j)) i)
  refine dvd_trans ?_ (min_pi g (Z := fun j => FRep.pi (Z i j)) i)
  exact min_pi g (Z := Z i i) ⟨i.val, by omega⟩

private lemma diag_norm (hp : D.Pure w) {i : ℕ} {x : k}
    (hx : x ∈ (diag D i).roots g) :
    HasAllNorm x (radius g w) := by
  have ho := D.openKer_top i
  have ht := hp.top i
  have hw : (diag D i).Weighs (Scale.all k) (w+w) := by
    rw [diag, FRep.weighs_tateWeil, Int.cast_natCast,
      show w+w - 2*(i : ℝ) = (w-i)+(w-i) by ring]
    exact ht.tensor ht
  rw [radius, show (deg g : ℝ)*w = (deg g : ℝ)*(w+w)/2 by ring]
  exact hw.hasNorm ((ho.tensor ho).tateWeil _) hx

omit [IsAlgClosed k] in
lemma squareMin_monic (D : WD k W) : (squareMin D g).Monic :=
  minpoly.monic (IsIntegral.of_finite ..)

lemma square_hit (hs : D.Split) (hp : D.Pure w) {m}
    (hm : m < largest (D.r.ρ g)) :
    ∃ x ∈ (squareMin D g).roots,
      HasAllNorm x (radius g w) ∧ 2*m < rootMultiplicity x (squareMin D g) := by
  classical
  obtain ⟨b, hb⟩ := D.nilpotent
  obtain ⟨i, hi⟩ := find_top g hs hb hm
  have lt := diag_size g hi
  rw [← not_le, largest_le_mult] at lt
  push Not at lt
  obtain ⟨x, hx⟩ := lt
  rw [← count_roots] at hx
  have le := roots.le_of_dvd (squareMin_monic g D).ne_zero (diag_dvd g hs hb i)
  have mem := Multiset.count_pos.mp (Nat.zero_le _ |>.trans_lt hx)
  refine ⟨x, Multiset.mem_of_le le mem, diag_norm g hp (min_roots g mem), ?_⟩
  rw [← count_roots]
  exact hx.trans_le (Multiset.le_iff_count.mp le x)

lemma radius_one (hw : 0 ≤ w) (hg : 0 ≤ deg g) : 1 ≤ radius g w :=
  Real.one_le_rpow (by exact_mod_cast (show 1 < q W from one_lt_q).le) (by positivity)

/-- Each root has a fixed absolute norm, bounded by the radius. -/
lemma square_norm (hp : D.Pure w) (hw : 0 ≤ w) (hg : 0 ≤ deg g)
    {x} (hx : x ∈ (squareMin D g).roots) :
    ∃ ρ ≤ radius g w, HasAllNorm x ρ := by
  have hr := min_roots g (U := square D) hx
  rw [square, FRep.roots_prod, FRep.roots_one, Multiset.mem_add, Multiset.mem_singleton] at hr
  rcases hr with hr | rfl
  · obtain ⟨m, hm⟩ := (hp.tensor hp).hasNorm_coinv hr
    refine ⟨_, Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 < q W from one_lt_q).le) ?_, hm⟩
    nlinarith [show (0 : ℝ) ≤ (deg g : ℝ)*m by positivity]
  · exact ⟨1, radius_one g hw hg, hasAllNorm_one⟩

lemma square_integral (h : ∀ x ∈ D.r.roots g, IsIntegral ℤ x)
    (z) (hz : z ∈ (squareMin D g).roots) : IsIntegral ℤ z := by
  have hr := min_roots g (U := square D) hz
  rw [square, FRep.roots_prod, FRep.roots_one, Multiset.mem_add, Multiset.mem_singleton] at hr
  rcases hr with hr | rfl
  · have hm : z ∈ (D.r.tensor D.r).roots g :=
      Multiset.mem_of_le ((D.tensor D).roots_coinv_le g) hr
    rw [FRep.roots_tensor, Multiset.mem_tensor] at hm
    obtain ⟨x, hx, y, hy, rfl⟩ := hm
    exact (h x hx).mul (h y hy)
  · exact isIntegral_one

end OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits
