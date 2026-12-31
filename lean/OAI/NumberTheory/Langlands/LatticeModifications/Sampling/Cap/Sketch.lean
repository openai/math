module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap.Canvas
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap.Loom
public import OAI.AlgebraicGeometry.Langlands.Affinoid.Spices

/-!
# Simultaneous interpolation on many caps
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands.Affinoid

namespace Cap
open Silk

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] {r : ℕ}


open MvPolynomial

variable {q p d : ℕ} {ε s j C D : ℝ} {I : Type}

/-- In the sketch, goals include disjointness of the caps on which
the Schwarz estimate is to be used, not disjointness of larger tubes. -/
structure Sketch (f : I → Vec r (T K r)) (c : K) (D : ℝ) (q n k : ℕ) where
  slot : Fin k → I
  disj (x : Leaf K r) (i j : Fin k) :
    (∀ l, ‖x (f (slot i) l)‖ ≤ Real.exp (-D)) →
    (∀ l, ‖x (f (slot j) l)‖ ≤ Real.exp (-D)) → i = j
  cloth : Canvas K r n
  fits (i l) :
    dab K (c⁻¹ • f (slot i)) q (f (slot i) l ^ q - cloth.tap l) = 0

variable {f : I → Vec r (T K r)} {c : K}

open Module (finrank)
private lemma omission (b : Budget r q p d ε s j)
    (deg : ∀ i, Stroke K (c⁻¹ • f i) d)
    (hd : 0 < d)
    {k} (hk : k < b.N) (L : Fin k → I) :
    ∃ P, Crisp b.m P ∧ flex K _ (plug K (Fin r) P) = 1 ∧
      ∀ i, dab K (c⁻¹ • f (L i)) q (plug K _ P) = 0 := by
  let V := restrictTotalDegree (Fin r) K b.m
  let F i := Fleck K (c⁻¹ • f (L i)) q
  have : ∀ i, Module.Finite K (F i) := fun i => ((deg (L i)).fleck q).1
  let u : V →ₗ[K] ∀ i, F i :=
    LinearMap.pi (fun i => ((dab K _ q).comp (plug K _)).toLinearMap ∘ₗ V.subtype)
  have lt : finrank K (∀ i, F i) < finrank K V := by
    rw [num_seats, Fintype.card_fin, Module.finrank_pi_fintype]
    calc
      _ ≤ ∑ _ : Fin k, d * (q+r).choose r := by
        exact Finset.sum_le_sum fun i _ => by simpa using ((deg (L i)).fleck q).2
      _ = k * (d * (q+r).choose r) := by simp
      _ < _ := (Nat.mul_lt_mul_of_pos_right hk
        (Nat.mul_pos hd (Nat.choose_pos (by omega)))).trans_le b.slots
  obtain ⟨p,hp,e⟩ : ∃ p, p ≠ 0 ∧ u p = 0 := by
    by_contra! h
    exact lt.not_ge (LinearMap.finrank_le_finrank_of_injective (f := u)
      ((injective_iff_map_eq_zero u).mpr (fun p he => by_contra fun z => h p z he)))
  obtain ⟨t,ht,he⟩ := normalize_crisp (show p.val ≠ 0 from
    fun z => hp (Subtype.ext z)) ((mem_restrictTotalDegree _ b.m p.val).mp p.2)
  refine ⟨_,ht,he,fun i => ?_⟩
  rw [map_smul,map_smul]
  change t • u p i = _
  simp [e]

private lemma omit_small {a : T K r} (ha : Taut a) {f : Vec r (T K r)} {t : K}
    (ht : 0 < ‖t‖) (htc : ‖t‖ < ‖c‖)
    (deg : Stroke K (c⁻¹ • f) d) (e : dab K (c⁻¹ • f) q a = 0)
    (x : Leaf K r) (hx : ∀ l, ‖x (f l)‖ ≤ ‖t‖) :
    ‖x a‖ < 1 := by
  have hc := ht.trans htc
  have h : ‖c⁻¹ * t‖ < 1 := by
    rwa [norm_mul,norm_inv,inv_mul_lt_iff₀ hc,mul_one]
  have hy (l) : ‖x ((c⁻¹ • f) l)‖ ≤ ‖c⁻¹ * t‖ := by
    rw [Pi.smul_apply, map_smul, norm_smul, norm_mul]
    gcongr
    exact hx _
  obtain ⟨z,hz⟩ := pool_pt x fun l => (hy l).trans h.le
  rw [← hz]
  apply lt_of_le_of_lt (deg.degree.schwarz _ (dab_zero_iff.mp e) z _ h.le
    (mul_ne_zero (inv_ne_zero (norm_pos_iff.mp hc)) (norm_pos_iff.mp ht)) _)
  · exact pow_lt_one₀ (norm_nonneg _) h (by omega)
  · exact fun z => ha (z.comp _)
  intro i
  rw [pulse_X, hz]
  exact hy i

lemma sketch (b : Budget r q p d ε s j)
    (L : Loom f C d)
    (deg : ∀ i, Stroke K (c⁻¹ • f i) d)
    (hc : ‖c‖ = Real.exp (-C))
    (hr : 0 < r) (hd : 0 < d) (lt : C < D)
    {t : K} (ht : ‖t‖ = Real.exp (-D)) :
    Nonempty (Sketch f c D q b.n b.N) := by
  have ht' : 0 < ‖t‖ := by rw [ht]; positivity
  have tc : ‖t‖ < ‖c‖ := by rw [ht,hc]; exact Real.exp_lt_exp.mpr (neg_lt_neg lt)
  have c0 := ht'.trans tc
  let M := d * (q+r).choose r
  have room : M + b.m ≤ b.n-r-1 := by
    have : M ≤ r * M := Nat.le_mul_of_pos_left M hr
    have : _ := b.room
    dsimp [M] at *
    omega
  suffices h : ∀ k ≤ b.N, Nonempty (Sketch f c D q b.n k) from h _ le_rfl
  intro k hk
  induction k with
  | zero =>
    exact ⟨⟨Fin.elim0, fun _ i => i.elim0, ⟨0, by have := b.room; omega, fun _ => Crisp.zero⟩,
      fun i => i.elim0⟩⟩
  | succ k ih =>
    obtain ⟨W⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨P,hP,eP,zP⟩ := omission b deg hd hk W.slot
    obtain ⟨m,hm,res⟩ := L.residue
    obtain ⟨y,hy⟩ := flex_dodge _ eP hm
    obtain ⟨i,hi⟩ := res y
    have good (x : Leaf K r) (h : ∀ l, ‖x (f i l)‖ ≤ ‖c‖) :
        ‖x (plug K _ P)‖ = 1 := hy x (hi x (hc ▸ h))
    have disj (x : Leaf K r) (g : Fin k)
        (hi : ∀ l, ‖x (f i l)‖ ≤ Real.exp (-D))
        (hg : ∀ l, ‖x (f (W.slot g) l)‖ ≤ Real.exp (-D)) : False :=
      (omit_small hP.taut ht' tc (deg _) (zP g) x (ht.symm ▸ hg)).ne
        (good x (fun l => (hi l).trans (ht ▸ tc.le)))
    let φ := dab K (c⁻¹ • f i) q
    have ge (z : Fleck K (c⁻¹ • f i) q →ₐ[K] K) : ‖z (φ (plug K _ P))‖ = 1 := good (z.comp φ) fun l => by
      have u := dab_pool (c⁻¹ • f i) q z l
      rwa [Pi.smul_apply, map_smul, map_smul, norm_smul, norm_inv,
        inv_mul_le_iff₀ c0, mul_one] at u
    have e (l) : Taut (f i l ^ q - W.cloth.tap l) := Taut.sub
      (fun x => by rw [map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (L.bound i x l))
      (W.cloth.tap_taut _)
    obtain ⟨fin,sz⟩ := (deg i).fleck q
    rw [Fintype.card_fin] at sz
    choose p hp eq using fun l => (e l).shrink hP.taut φ ge M sz
    let F : Canvas K r b.n := ⟨fun l => W.cloth.paint l + p l * P,
      W.cloth.size, fun l => (W.cloth.crisp l).add (((hp l).mul hP).mono room)⟩
    have tap (l) : F.tap l = W.cloth.tap l + plug K _ (p l) * plug K _ P := by
      unfold Canvas.tap
      dsimp only [F]
      rw [map_add,map_mul,add_assoc]
    refine ⟨⟨Fin.cons i W.slot, ?_, F, ?_⟩⟩
    · intro x j l
      cases j using Fin.cases <;> cases l using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ] <;> intro h h'
      · trivial
      · exact (disj x _ h h').elim
      · exact (disj x _ h' h).elim
      · exact congrArg _ (W.disj x _ _ h h')
    intro j l
    rw [tap, ← sub_sub, map_sub]
    cases j using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, sub_eq_zero]
      exact (eq l).symm
    | succ j =>
      rw [Fin.cons_succ, W.fits, map_mul, zP, mul_zero, sub_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap
