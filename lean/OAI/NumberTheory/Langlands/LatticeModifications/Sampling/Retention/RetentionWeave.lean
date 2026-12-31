module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Retention.RetentionCount
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.VG

/-! Retention: weaving in generic auxiliary values -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Retention
open Bulb Wall AG Space _root_.CategoryTheory Filter Topology
open scoped Ultra

variable {G : Ground} {F : FieldOver G} {ι : Type} {d : ℕ}
    {D : Raw G ι (Fin d)} {P : Relay D} {α : Type} {U : UFrame α}


lemma power_bijective (P : Relay D) : Function.Bijective (fun s : unitBall F.K => s ^ P.q) := by
  simp_rw [Relay.q, ← iterateFrobeniusEquiv_def]
  exact (iterateFrobeniusEquiv _ _ _).bijective

lemma small_pow (P : Relay D) (s : unitBall F.K) : ‖s ^ P.q‖ < 1 ↔ ‖s‖ < 1 := by
  have : P.q ≠ 0 := pow_ne_zero _ G.prime.out.ne_zero
  rw [norm_pow,pow_lt_one_iff_of_nonneg (norm_nonneg _) this]

def slot (r : ℝ) (n : ℕ) := Set.Ioo (r ^ (n+1)) (2 * r ^ (n+1))

structure Weave (F : FieldOver G) (ι : Type) (d : ℕ) where
  L : Width F ι d
  index (i) : L.n (.inr i) = i.val
  w : ℝ → ι → unitBall F.K
  slot {r} : 0 < r → ∀ i, -Real.log ‖w r i‖ ∈ slot r (L.n (.inl i))

lemma index_exists (ι : Type) [Finite ι] (d : ℕ) :
    ∃ n : Bulb.J ι (Fin d) ↪ ℕ, ∀ i, n (.inr i) = i.val := by
  obtain ⟨f,h⟩ := Countable.exists_injective_nat ι
  refine ⟨⟨Sum.elim (fun i => d + f i) (↑),?_⟩,fun _ => rfl⟩
  rintro (a|a) (b|b) e <;> simp at e ⊢
  · exact h e
  all_goals omega

lemma slot_exists (F : FieldOver G) (r : ℝ) (n : ℕ) :
    ∃ x : unitBall F.K, 0 < r → -Real.log ‖x‖ ∈ slot r n := by
  by_cases h : 0 < r
  · have hp := pow_pos h (n+1)
    obtain ⟨z,⟨x,e⟩,l,u⟩ := VG.between F.K (lt_two_mul_self hp)
    have e' : -Real.log ‖x‖ = z := by rw [e,Real.log_exp,neg_neg]
    have hx := small_of_depth (e'.symm ▸ (hp.trans l) : 0 < -Real.log ‖x‖)
    exact ⟨⟨x,hx.2.le⟩,fun _ => show -Real.log ‖x‖ ∈ _ from e'.symm ▸ ⟨l,u⟩⟩
  · exact ⟨0, fun hr => (h hr).elim⟩

lemma weave_exists [Finite ι] (P : Relay D) {t : unitBall F.K} (ht : 0 < -Real.log ‖t‖) :
    ∃ W : Weave F ι d, W.L.s ^ P.q = t := by
  obtain ⟨s,rfl⟩ := (power_bijective P).2 t
  obtain ⟨ne,sm⟩ := small_of_depth ht
  have ns : s ≠ 0 := by
    rintro rfl
    exact ne (zero_pow (pow_ne_zero _ G.prime.out.ne_zero))
  obtain ⟨n,hn⟩ := index_exists ι d
  choose w hw using fun r i => slot_exists F r (n (.inl i))
  exact ⟨⟨⟨s,ns,(small_pow ..).mp sm,n⟩,hn,w,fun h i => hw _ _ h⟩,rfl⟩

def window (d : ℕ) (r : ℝ) := band (ι:=Fin d) ⟨(↑),Fin.val_injective⟩ r

namespace Weave
open MvPolynomial
variable {W : Weave F ι d} {r : ℝ} {v : Val F ι d} {y : Vec d F.K}

structure At (W : Weave F ι d) (r : ℝ) (y : Vec d F.K) (v : Val F ι d) : Prop where
  none : v (X none) = W.L.s
  left (i) : v (X (some (.inl i))) = W.w r i
  right (i) : (v (X (some (.inr i))) : F.K) = y i

lemma At.fit (h : W.At r y v) (hr : 0 < r) (hy : InShell (window d r) y) :
    W.L.Fit r v := by
  refine ⟨hr,h.none,?_⟩
  rintro (i|i) - <;> dsimp only
  · rw [h.left]; exact W.slot hr i
  · rw [W.index]
    change -Real.log ‖(v _ : F.K)‖ ∈ _
    rw [h.right]; exact hy.2 i trivial

lemma val_exists (W : Weave F ι d) (hr : 0 < r) (hy : InShell (window d r) y) :
    ∃ v, W.At r y v := by
  have sm (i) : ‖y i‖ ≤ 1 :=
    (small_of_depth ((pow_pos hr _).trans (hy.2 i trivial).1)).2.le
  exact ⟨aeval (Bulb.join W.L.s (W.w r) fun i => ⟨y i,sm i⟩),aeval_X _ _,
    fun i => aeval_X _ _,fun i => congrArg Subtype.val (aeval_X _ _)⟩

abbrev inc : unitBall F.K →ₐ[G.k] F.K := IsScalarTower.toAlgHom _ _ _

def bend (W : Weave F ι d) (r : ℝ) :
    Base G ι (Fin d) →+* MvPolynomial (Fin d) F.K :=
  eval₂Hom (C.comp (algebraMap G.k F.K))
    (Bulb.join (C W.L.s.val) (fun i => C (W.w r i).val) X)

lemma At.bend (h : W.At r y v) :
    (eval y).comp (W.bend r) = (inc.comp v).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,Weave.bend,eval₂Hom_C, RingHom.comp_apply,eval_C]
    exact ((inc.comp v).commutes a).symm
  · intro i
    change (eval y) (eval₂ _ _ (X i)) = (v (X i) : F.K)
    rw [eval₂_X]
    rcases i with _| (i|i)
    · rw [h.none]; exact eval_C _
    · rw [h.left]; exact eval_C _
    · rw [h.right]; exact eval_X _

open scoped Polynomial

def draw (W : Weave F ι d) (r : ℝ) (f : (Base G ι (Fin d))[X]) : InRoot d F.K :=
  f.map (W.bend r)

lemma At.fiber (h : W.At r y v) (f : (Base G ι (Fin d))[X]) :
    (W.draw r f).fiber y = f.map (inc.comp v).toRingHom := by
  rw [draw, InRoot.fiber, Polynomial.map_map, h.bend]

lemma At.val (h : W.At r y v) (f : (Base G ι (Fin d))[X]) (t : unitBall F.K) :
    (W.draw r f).val ⟨y,t⟩ = inc ((f.map v.toRingHom).eval t) := by
  change ((W.draw r f).fiber y).eval (inc.toRingHom t) = _
  rw [h.fiber]
  change (f.map (inc.toRingHom.comp v.toRingHom)).eval _ = _
  rw [← Polynomial.map_map, Polynomial.eval_map_apply]
  rfl

end Weave
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Retention
