module

public import OAI.NumberTheory.Langlands.Price.PostageLaw
public import OAI.NumberTheory.Langlands.Price.Deformation.DeformationAPI
import OAI.NumberTheory.Langlands.Price.PostPath
import OAI.NumberTheory.Langlands.Price.SRC
import OAI.NumberTheory.Langlands.Price.RankNull

/-!
# Specialization via postage

Alternating sum to recover D-differences invariant to escape at either
end; difference across the tilt reads the secondary charge.
-/

namespace OAI.NumberTheory.Langlands.Price
namespace PostTransfer

open DG CategoryTheory Filter Topology

variable {C E : DGCat.{0}} [Stable C] [Stable E]
    {P : Price C.triCat} {Q : Price E.triCat}
    {W : C.Obj → ℂ} {V : E.Obj → ℂ} {k : ℝ}
    {X U : Diag seq C} {Y T : Diag seq E} {f : X ⟶ U} {g : Y ⟶ T}
    {p q : ℝ} {t : ℂ}

lemma dd (s : P.SRC f) (pq : ∃ n : ℕ, q = p + 2 * n) :
    Tendsto (fun i : ℕ => P.D p (X.ob i) - P.D q (X.ob i)) atTop
      (𝓝 (P.D p (U.ob 0) - P.D q (U.ob 0))) := by
  obtain ⟨n,rfl⟩ := pq
  induction n with
  | zero => simp
  | succ n ih =>
    let b := p + 2 * n
    have e (A) : P.D p A - P.D (p + 2 * n.succ) A =
        (P.D p A - P.D b A) + P.r b A - P.r (b+1) A := by
      rw [show p + 2 * n.succ = b+1+1 by dsimp [b]; push_cast; ring, r_eq, r_eq]
      ring
    simp only [e]
    exact (ih.add (s.r b 0)).sub (s.r (b+1) 0)

/-- At a quiet endpoint the error itself converges. -/
lemma error (s : P.SRC f) (z : P.r (p-1/2) (U.ob 0) = 0)
    (e : C.Obj → ℝ) (h : ∀ A, |e A| ≤ 13 * P.r (p-1/2) A) :
    Tendsto (fun i : ℕ => e (X.ob i)) atTop (𝓝 (e (U.ob 0))) := by
  have hx := h (U.ob 0)
  rw [z, mul_zero, abs_nonpos_iff] at hx
  rw [hx]
  apply squeeze_zero_norm (fun i => show ‖_‖ ≤ _ from h (X.ob i))
  simpa only [z, mul_zero] using (s.r (p-1/2) 0).const_mul 13

structure Far (P : Price C.triCat) (A : C.Obj) (p q : ℝ) : Prop where
  high : P.High (p+1) A
  low : P.Low (q-1/2) A

lemma Far.rp {A} (b : Far P A p q) {r : ℝ} (hr : r ≤ p) : P.r r A = 0 :=
  P.r_ge (fun _ h => P.high_mono b.high (by linarith))

lemma Far.rq {A} (b : Far P A p q) {r : ℝ} (hr : q-1/2 ≤ r) : P.r r A = 0 :=
  P.r_low (P.low_mono b.low hr)

-- Abstract predicate trick. Bare application of VanishingErrors.map
-- causes kernel timeout due to defeq deep inside VanishingErrors.
lemma undo {A : TriCat.{0}} {x y : ℕ → A} {a : ∀ i, x i ⟶ y i}
    (p : ∀ {u v : ℕ → A}, (∀ i, u i ⟶ v i) → Prop)
    (h : p (fun i => (𝟭 A).map (a i))) : p a :=
  h

lemma shiftErrors {A : TriCat.{0}} {P R : Price A} {l : Filter ℕ}
    {x y : ℕ → A} {a : ∀ i, x i ⟶ y i}
    (m : P.MapBounded R (𝟭 A)) (h : P.VanishingErrors l a) : R.VanishingErrors l a :=
  undo (fun f => R.VanishingErrors l f) (h.map A.exact_id m)

lemma move (s : P.SRC f) {R} (m : P.MapBounded R (𝟭 C.triCat)) : R.SRC f :=
  ⟨s.isConst, shiftErrors m s.error⟩

lemma recover [Deformation] (pc : P.Complete) (h : P.Capped W k)
    (s : P.SRC f) (pq : ∃ n : ℕ, q = p + 2 * n) (b : Far P (U.ob 0) p q)
    (ht : ‖t‖ * k ≤ 1/4) :
    Tendsto (fun i : ℕ =>
      turnIm p (t * P.postage W p (X.ob i)) - turnIm q (t * P.postage W q (X.ob i)))
      atTop (𝓝 (turnIm p (t * W (U.ob 0)))) := by
  obtain ⟨R,m,a⟩ := post_tilt pc h ht
  have s' := move s m
  let e r A := (R.D r A - P.D r A) - turnIm r (t * P.postage W r A)
  have ep := error s (b.rp (by linarith)) (e p) (a p)
  have eq := error s (b.rq le_rfl) (e q) (a q)
  have l := ((dd s' pq).sub (dd s pq)).sub (ep.sub eq)
  have id (A) :
      ((R.D p A - R.D q A) - (P.D p A - P.D q A)) - (e p A - e q A) =
        turnIm p (t * P.postage W p A) - turnIm q (t * P.postage W q A) := by
    unfold e; ring
  simp only [id] at l
  rw [postage_high h.charge (P.high_mono b.high (by linarith)),
    postage_low h.charge (P.low_mono b.low (by linarith)), mul_zero, turnIm_zero, sub_zero] at l
  exact l

lemma matchEndpoint (s : Q.SRC g)
    (z : Q.r p (T.ob 0) = 0) (z' : Q.r (p-1/2) (T.ob 0) = 0)
    (h : ∀ i : ℕ, ‖P.postage W p (X.ob i) - Q.postage V p (Y.ob i)‖ ≤
      Q.allowance k p (Y.ob i)) (t : ℂ) :
    Tendsto (fun i : ℕ =>
      turnIm p (t * P.postage W p (X.ob i)) - turnIm p (t * Q.postage V p (Y.ob i)))
      atTop (𝓝 0) := by
  apply squeeze_zero_norm (a := fun i => ‖t‖ * Q.allowance k p (Y.ob i))
  · intro i
    rw [← turnIm_sub, ← mul_sub]
    refine (abs_turnIm_le _ _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)
  · simpa only [allowance, z, z', add_zero, mul_zero] using
      (((s.r p 0).add (s.r (p-1/2) 0)).const_mul (256*(k+1))).const_mul ‖t‖

lemma ends (P : Price C.triCat) (Q : Price E.triCat) (A B) :
    ∃ p q : ℝ, (∃ n : ℕ, q = p + 2 * n) ∧ Far P A p q ∧ Far Q B p q := by
  obtain ⟨a,b,h,l⟩ := P.bounded A
  obtain ⟨a',b',h',l'⟩ := Q.bounded B
  let p := min a a' - 1
  obtain ⟨n,hn⟩ := exists_nat_gt ((max b b' - p + 1/2)/2)
  refine ⟨p, _, ⟨n, rfl⟩, ⟨P.high_mono h ?_, P.low_mono l ?_⟩,
    ⟨Q.high_mono h' ?_, Q.low_mono l' ?_⟩⟩
  · simpa only [p, sub_add_cancel] using min_le_left a a'
  · linarith [le_max_left b b']
  · simpa only [p, sub_add_cancel] using min_le_right a a'
  · linarith [le_max_right b b']

lemma transfer [Deformation] (pc : P.Complete) (qc : Q.Complete)
    (w : P.Capped W k) (v : Q.Capped V k) (s : P.SRC f) (s' : Q.SRC g)
    (h : ∀ p (i : ℕ), ‖P.postage W p (X.ob i) - Q.postage V p (Y.ob i)‖ ≤
      Q.allowance k p (Y.ob i)) :
    W (U.ob 0) = V (T.ob 0) := by
  obtain ⟨p,q,pq,b,c⟩ := ends P Q (U.ob 0) (T.ob 0)
  obtain ⟨t, ht, test⟩ := post_test k p w.nn (W (U.ob 0) - V (T.ob 0))
  have u := matchEndpoint s' (c.rp le_rfl) (c.rp (by linarith)) (h p) t
  have v' := matchEndpoint s' (c.rq (by linarith)) (c.rq le_rfl) (h q) t
  have z := (recover pc w s pq b ht).sub (recover qc v s' pq c ht)
  have z' := u.sub v'
  rw [sub_zero] at z'
  have e : turnIm p (t * W (U.ob 0)) - turnIm p (t * V (T.ob 0)) = 0 :=
    tendsto_nhds_unique z (z'.congr fun _ => sub_sub_sub_comm ..)
  apply sub_eq_zero.mp
  rw [← norm_eq_zero, test, mul_sub, turnIm_sub, e, mul_zero]

end PostTransfer

public theorem postage_assembly [Deformation] : PostageLaw where
  path := post_path
  transfer := PostTransfer.transfer

end OAI.NumberTheory.Langlands.Price
