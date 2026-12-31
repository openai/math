module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Surface

/-!
Degree concavity from floor submodularity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

theorem Shape.of_dr {R : ℝ → ℝ} {H : ℝ}
    (bound : ∀ x, 0 ≤ x → 0 ≤ R x ∧ R x ≤ H*x)
    (dr : ∀ x d e, 0 ≤ x → 0 ≤ d → 0 ≤ e →
      R x + R (x+d+e) ≤ R (x+d) + R (x+e)) : Shape H R := by
  have mid x y (hx : 0 ≤ x) (hy : 0 ≤ y) : R x + R y ≤ 2 * R ((x+y)/2) := by
    wlog h : x ≤ y generalizing x y
    · rw [add_comm (R x), add_comm x]; exact this y x hy hx (not_le.mp h).le
    have hd : 0 ≤ (y-x)/2 := by linarith
    convert dr x _ _ hx hd hd using 1 <;> ring_nf
  constructor
  · rintro x y hx hy
    obtain ⟨d, hd, rfl⟩ := exists_nonneg_add_of_le hy
    constructor
    · by_contra! hf
      have iter (n : ℕ) : R (x + n*d) + n*(R x - R (x+d)) ≤ R x := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Nat.cast_succ, add_one_mul, ← add_assoc]
          linarith [dr x (n*d) d hx (by positivity) hd]
      obtain ⟨n,hn⟩ := exists_nat_gt (R x / (R x - R (x+d)))
      rw [div_lt_iff₀ (by linarith)] at hn
      linarith [(bound (x + n*d) (by positivity)).1, iter n]
    · have h := dr 0 x d le_rfl hx hd
      rw [zero_add, zero_add] at h
      rw [add_sub_cancel_left]
      linarith [(bound 0 le_rfl).1, (bound d hd).2]
  · intro x y t hx hy ht
    let z (t : ℝ) := t*x + (1-t)*y
    let E t := t*R x + (1-t)*R y - R (z t)
    let I := Set.Icc (0:ℝ) 1
    have hZ t (ht : t ∈ I) : 0 ≤ z t :=
      add_nonneg (mul_nonneg ht.1 hx) (mul_nonneg (sub_nonneg.mpr ht.2) hy)
    have b : BddAbove (E '' I) := by
      refine ⟨R x + R y, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact sub_le_self _ (bound _ (hZ u hu)).1 |>.trans (add_le_add
        (mul_le_of_le_one_left (bound _ hx).1 hu.2)
        (mul_le_of_le_one_left (bound _ hy).1 (sub_le_self _ hu.1)))
    let M := sSup (E '' I)
    have upper u (hu : u ∈ I) : E u ≤ M := le_csSup b ⟨u,hu,rfl⟩
    suffices M ≤ M/2 from sub_nonpos.mp ((upper _ ht).trans (by linarith))
    refine csSup_le (s := E '' I) ⟨_,_,ht,rfl⟩ ?_
    rintro _ ⟨u,⟨h0,h1⟩,rfl⟩
    rcases le_total (2*u) 1 with h|h
    · have hu : 2*u ∈ I := ⟨by linarith,h⟩
      have hm := mid _ _ (hZ _ hu) hy
      rw [show (z (2*u)+y)/2 = z u by unfold z; ring] at hm
      have h' := upper _ hu
      unfold E at *
      linarith only [hm, h']
    · have hu : 2*u-1 ∈ I := ⟨by linarith, by linarith⟩
      have hm := mid _ _ (hZ _ hu) hx
      rw [show (z (2*u-1)+x)/2 = z u by unfold z; ring] at hm
      have h' := upper _ hu
      unfold E at *
      linarith only [hm, h']

variable {V A Y : Type} [Fintype V] {s : V → Site A Y}

lemma degree_sup_add_inf (s : V → Site A Y) (a b) :
    degree s (a ⊔ b) + degree s (a ⊓ b) = degree s a + degree s b := by
  simp only [degree, total, ← neg_add, ← Finset.sum_add_distrib, ← mul_add,
    Pi.sup_apply, Pi.inf_apply, max_add_min]


lemma degree_add (s : V → Site A Y) (a b) :
    degree s (a+b) = degree s a + degree s b := by
  simp only [degree, total, Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add]

lemma degree_anti (hn : ∀ v, 0 < (s v).n) : Antitone (degree s) :=
  fun _ _ h => neg_le_neg (Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (h v) (hn v).le)

theorem shape_of_submod [Nontrivial V] (hn : ∀ v, 0 < (s v).n)
    (H : ℝ) (r : (V → ℝ) → ℝ)
    (bound : ∀ a, 0 ≤ degree s a → 0 ≤ r a ∧ r a ≤ H * degree s a)
    (const : ∀ a b, degree s a = degree s b → r a = r b)
    (submod : ∀ a b, 0 ≤ degree s (a ⊔ b) → r (a ⊔ b) + r (a ⊓ b) ≤ r a + r b) :
    ∃ R, Shape H R ∧ ∀ a, r a = R (degree s a) := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne V
  let e (v : V) (x : ℝ) : V → ℝ := fun z => if z = v then -(x / (s v).n) else 0
  have de v x : degree s (e v x) = x := by
    simp [degree, total, e, mul_div_cancel₀, (hn v).ne']
  let R x := r (e i x)
  have hr a : r a = R (degree s a) := const _ _ (de i _).symm
  refine ⟨R, Shape.of_dr ?_ ?_, hr⟩
  · intro x hx
    simpa only [de] using bound (e i x) (by rwa [de])
  · intro x d f hx hd hf
    let a := e i x + e i d
    let b := e i x + e j f
    have da : degree s a = x+d := (degree_add ..).trans (by rw [de, de])
    have db : degree s b = x+f := (degree_add ..).trans (by rw [de, de])
    have sup : a ⊔ b = e i x := by
      have hi := div_nonneg hd (hn i).le
      have hj := div_nonneg hf (hn j).le
      funext v
      by_cases h : v = i
      · subst v; simp [a,b,e,hij,hi]
      by_cases k : v = j
      · subst v; simp [a,b,e,h,hj]
      simp [a,b,e,h,k]
    have dc : degree s (a ⊔ b) = x := sup ▸ de i x
    have dd : degree s (a ⊓ b) = x+d+f := by
      linarith only [degree_sup_add_inf s a b, da, db, dc]
    have h := submod a b (by rwa [dc])
    rwa [hr, hr (a ⊓ b), hr a, hr b, dc, dd, da, db] at h

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
