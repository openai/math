module

public import OAI.NumberTheory.Vojta.Geometry.WittTransition.ImplicitCriterion
import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.NilpotentLifting
import OAI.NumberTheory.Vojta.Geometry.JetCounting.MonomialCosts
import OAI.NumberTheory.Vojta.Geometry.WittTransition.ElementaryMatrices
import OAI.NumberTheory.ABC.Witt.Basic

/-!
Using `ImplicitWittTransition` for simple equations on the target. Input is
spread over a finitely generated ring (coefficients in Λ; functions in T).
We produce a path satisfying a specialization statement.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TwistCertificate

open OAI.NumberTheory.ABC.Witt Jacobian Jacobian.Count MvPolynomial

variable {Λ T I : Type} [CommRing Λ] [CommRing T] [Fintype I] [DecidableEq I]


/-- Data to apply the implicit lemma at one frame.
`P i` relates `y i` to pilot coordinates `t`; `L i` is inverse
derivative in `y i`; `B` is the resulting Jacobian matrix. `M`
rescales its rows by `g`, to be the reciprocals of `y` in the
application. Factors and coefficients are controlled by `s`. -/
structure Wire (c : Λ →+* T) (s : Set T) (t y g : I → T) (j : T) where
  P : I → MvPolynomial (Option I) Λ
  eq_zero (i) : eval₂Hom c (Option.elim' (y i) t) (P i) = 0
  L : I → T
  d_none (i) : L i * eval₂Hom c (Option.elim' (y i) t) (pderiv none (P i)) = 1
  B : I → I → T
  d_some (i r) : L i * eval₂Hom c (Option.elim' (y i) t) (pderiv (some r) (P i)) = - B i r
  M : Matrix I I T
  entry (i r) : M i r = g i * B i r
  det : M.det = j
  N : Matrix I I T
  right_inv : M * N = 1
  ls : List (Matrix I I T)
  prod : ls.prod = M
  small : ∀ G ∈ ls, Elementary s G
  contains (i) : t i ∈ s ∧ y i ∈ s ∧ g i ∈ s ∧ L i ∈ s
  mat_mem (i r) : B i r ∈ s ∧ N i r ∈ s

variable {c : Λ →+* T} {s : Set T} {t y g : I → T} {j : T}
variable {p m : ℕ} [Fact p.Prime]


variable {R K : Type} [CommRing R] [Field K]

namespace Wire

variable (w : Wire c s t y g j)

private def Solves (φ : T →+* R) (k : Λ →+* W p (m+1) R) (u v : I → W p (m+1) R) : Prop :=
  (∀ i, W.base (v i) = φ (y i)) ∧
  (∀ i, eval₂Hom k (Option.elim' (v i) u) (w.P i) = 0)


private lemma unique [CharP R p] (φ : T →+* R) (k : Λ →+* W p (m+1) R)
    (hk : W.base.comp k = φ.comp c) (u : I → W p (m+1) R)
    (hu : W.base ∘ u = φ ∘ t) :
    ∃! v, w.Solves φ k u v := by
  have H (i : I) : ∃! z, W.base z = φ (y i) ∧
      eval₂Hom k (Option.elim' z u) (w.P i) = 0 := by
    apply Simple.lift_unique W.base (fun x => ⟨_, W.base_teich x⟩)
      (fun x hx => ⟨_, W.pow_s_eq_zero hx⟩)
    · rw [hk, hu, ← Simple.map_elim, w.eq_zero, map_zero]
    · rw [hk, hu, ← Simple.map_elim]
      exact (isUnit_iff_exists_inv'.mpr ⟨_, w.d_none i⟩).map φ
  choose v hv using H
  exact ⟨v, ⟨fun i => (hv i).1.1, fun i => (hv i).1.2⟩,
    fun z hz => funext fun i => (hv i).2 _ ⟨hz.1 i, hz.2 i⟩⟩


private lemma specialize {φ : T →+* R} {k : Λ →+* W p (m+1) R}
    {u v : I → W p (m+1) R} (hv : w.Solves φ k u v)
    {A : Type} [CommRing A] [CharP A p]
    (h : R →+* A) (r : T →+* W p (m+1) A)
    (hφ : h.comp φ = W.base.comp r)
    (hk : (W.map h).comp k = r.comp c)
    (hu : W.map h ∘ u = r ∘ t) :
    W.map h ∘ v = r ∘ y := by
  apply (w.unique (W.base.comp r) (r.comp c) rfl (r ∘ t) rfl).unique
  · constructor
    · intro i
      rw [← hφ, RingHom.comp_apply, ← hv.1, Function.comp_apply, W.base_apply, W.slot_map,
        W.base_apply]
    · intro i
      rw [← hk, ← hu, Function.comp_apply, ← Simple.map_elim, hv.2, map_zero]
  · refine ⟨fun _ => rfl, fun i => ?_⟩
    rw [Function.comp_apply, ← Simple.map_elim, w.eq_zero, map_zero]

/-! Padding for the implicit lemma. -/

private def inc (i : I) : Option I → I ⊕ I :=
  Option.elim' (.inr i) Sum.inl


omit [Fintype I] [DecidableEq I] in
private lemma inc_eval {U : Type} (a b : I → U) (i : I) :
    Sum.elim a b ∘ inc i = Option.elim' (b i) a := by
  funext r; cases r <;> rfl

private def P' (i : I) := rename (inc i) (w.P i)
private def B' : I ⊕ I → I → T := Sum.elim (fun i r => if r = i then 1 else 0) w.B
private def L' : I ⊕ I → I → T := Sum.elim 0 (fun i r => if r = i then w.L i else 0)

private lemma padded (a b : I ⊕ I) :
    ∑ i, w.L' a i * eval₂Hom c (Sum.elim t y) (pderiv b (w.P' i)) =
      (if b = a then 1 else 0) - ∑ i, if b = Sum.inl i then w.B' a i else 0 := by
  rcases a with i | i
  · cases b <;> simp [L', B']
  simp only [L', B', Sum.elim_inr, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, P']
  have inj : Function.Injective (inc i) := by
    rintro (_|_) (_|_) <;> simp [inc]
  rcases b with r | r
  · erw [pderiv_rename inj (some r), eval₂Hom_rename, inc_eval, w.d_some]
    simp
  · by_cases h : r = i
    · subst r
      erw [pderiv_rename inj none, eval₂Hom_rename, inc_eval, w.d_none]
      simp
    rw [pderiv_eq_zero_of_notMem_vars]
    · simp [h]
    intro hm
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
    cases x <;> simp [inc, Ne.symm h] at hx

variable [Algebra K R]

private lemma eval_map {J U : Type} [CommRing U] (k : Λ →+* U) (d : U →+* R)
    (x : J → R) (P : MvPolynomial J Λ) :
    eval₂Hom d x (map k P) = eval₂Hom (d.comp k) x P := eval₂_map ..

private lemma gate (lemma_imp : ImplicitWittTransition) [CharP R p]
    (φ : T →+* R) (k : Λ →+* W p (m+1) K)
    (hk : ((algebraMap K R).comp W.base).comp k = φ.comp c)
    (u v : I → W p (m+1) (PosPoly I m R))
    (hu : ∀ i, W.base (u i) = C (φ (t i)))
    (hx : ∀ i n, (u i).slot n.succ = X (i, n))
    (hv : w.Solves (C.comp φ) ((W.map (C.comp (algebraMap K R))).comp k) u v)
    (b : ℝ) (hb : 1 ≤ b) (hdeg : ∀ i, ((w.P i).totalDegree : ℝ) ≤ b)
    (s' : Finset R) (h : ∀ x ∈ s, φ x ∈ cost K s' b) (D : ℕ) :
    AdmitsPath K s' p D (moveCost b) (w.ls.length + 1)
      (fun (i, n) => C (φ (g i) ^ (p ^ (n.val + 1))) * (v i).slot n.succ)
      (φ.mapMatrix w.M) := by
  rw [← List.length_map (f := ⇑φ.mapMatrix)]
  refine lemma_imp s' b hb (fun i => map k (w.P' i)) ?_ (φ ∘ Sum.elim t y) ?_
    Sum.inl Sum.inr (Sum.elim u v) ?_ ?_ hx
    (fun a i => φ (w.B' a i)) ?_ (fun a i => φ (w.L' a i)) ?_ ?_
    (φ ∘ g) ?_ (φ.mapMatrix w.M) ?_ (φ.mapMatrix w.N) ?_ ?_
    (w.ls.map φ.mapMatrix) ?_ ?_ D
  · intro i
    refine le_trans (Nat.cast_le.mpr ?_) (hdeg i)
    refine le_trans ?_ (totalDegree_rename_le (inc i) _)
    exact Finset.sup_mono (support_map_subset k (w.P' i))
  · rintro (i|i)
    · exact h _ (w.contains i).1
    · exact h _ (w.contains i).2.1
  · intro i
    rw [eval_map, P', eval₂Hom_rename, inc_eval, hv.2]
  · rintro (i|i)
    · exact hu i
    · exact hv.1 i
  · rintro (a|a) i
    · simp only [B', Sum.elim_inl]
      split
      · rw [map_one]
        exact one_mem_cost (zero_le_one.trans hb)
      · simp
    · exact h _ (w.mat_mem a i).1
  · rintro (a|a) i
    · simp [L']
    · simp only [L', Sum.elim_inr]
      split
      · exact h _ (w.contains a).2.2.2
      · simp
  · intro a t'
    simp only [pderiv_map, eval_map, hk]
    have := congrArg φ (w.padded a t')
    simp only [map_sum, map_mul, map_eval₂Hom, map_sub, apply_ite φ, map_one, map_zero] at this
    exact this
  · exact fun i => h _ (w.contains i).2.2.1
  · exact fun i r => (congrArg φ (w.entry i r)).trans (map_mul ..)
  · rw [← map_mul, w.right_inv, map_one]
  · exact fun i r => h _ (w.mat_mem i r).2
  · rw [← map_list_prod, w.prod]
  · intro G hG
    obtain ⟨H, hH, rfl⟩ := List.mem_map.mp hG
    exact (w.small H hH).map _ _ h


/-- The path certified by one log frame. -/
lemma path (lemma_imp : ImplicitWittTransition) [CharP K p] [Nontrivial R]
    (φ : T →+* R) (k : Λ →+* W p (m+1) K)
    (hk : ((algebraMap K R).comp W.base).comp k = φ.comp c)
    (b : ℝ) (hb : 1 ≤ b) (hdeg : ∀ i, ((w.P i).totalDegree : ℝ) ≤ b)
    (s' : Finset R) (h : ∀ x ∈ s, φ x ∈ s') (D : ℕ) :
    ∃ ls : List (Module.End R (PosPoly I m R)),
      ls.length ≤ w.ls.length + 1 ∧
      (∀ l ∈ ls, Move K s' p D (moveCost b) l) ∧
      ∀ (f) {A : Type} [CommRing A] [Algebra K A] (H : R →ₐ[K] A)
        (r : T →+* W p (m+1) A),
        (∀ x, H (φ x) = W.base (r x)) →
        (∀ a, W.map (algebraMap K A) (k a) = r (c a)) →
        W.base (r j) ^ D *
            eval₂Hom H.toRingHom (fun (i, n) => (r (t i)).slot n.succ) (ls.prod f) =
          eval₂Hom H.toRingHom (fun (i, n) =>
            (W.teich (W.base (r (g i))) * r (y i)).slot n.succ) f := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have := CharP.of_ringHom_of_ne_zero (algebraMap K R) p hp
  let u : I → W p (m+1) (PosPoly I m R) :=
    fun i => ⟨Fin.cases (C (φ (t i))) (fun n => X (i, n))⟩
  have uz (i : I) : W.base (u i) = C (φ (t i)) := by simp [u, W.base_apply]
  have us (i : I) (n : Fin m) : (u i).slot n.succ = X (i, n) := by simp [u]
  have : CharP (PosPoly I m R) p := CharP.of_ringHom_of_ne_zero (C.comp (algebraMap K R)) p hp
  obtain ⟨v, hv⟩ := (w.unique (C.comp φ) ((W.map (C.comp (algebraMap K R))).comp k) (by
    apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply, W.base_apply, W.slot_map]
    exact congrArg C (DFunLike.congr_fun hk a)) u (funext uz)).exists
  obtain ⟨ls, hl, hm, he⟩ := w.gate lemma_imp φ k hk u v uz us hv b hb hdeg s'
    (fun x hx => cost_mono hb (gen_mem_cost (h x hx))) D
  refine ⟨ls, hl, hm, ?_⟩
  intro f A _ _ H r hr hc
  rcases subsingleton_or_nontrivial A with hs|hnt
  · exact Subsingleton.elim _ _
  have := CharP.of_ringHom_of_ne_zero (algebraMap K A) p hp
  let sp : PosPoly I m R →+* A :=
    eval₂Hom H.toRingHom (fun (i, n) => (r (t i)).slot n.succ)
  have spC (x : R) : sp (C x) = H x := eval₂Hom_C ..

  have sv (i) : W.map sp (v i) = r (y i) := by
    refine congrFun (w.specialize hv sp r ?_ ?_ ?_) i
    · apply RingHom.ext
      intro x
      simp only [RingHom.comp_apply, spC, hr]
    · apply RingHom.ext
      intro a
      apply W.ext; intro n
      simp only [RingHom.comp_apply, ← hc, W.slot_map, spC, AlgHom.commutes]
    · funext i
      apply W.ext; intro n
      rw [Function.comp_apply, Function.comp_apply, W.slot_map]
      cases n using Fin.cases with
      | zero => rw [← W.base_apply, uz, spC, hr, W.base_apply]
      | succ n => rw [us]; exact eval₂Hom_X' ..
  change _ * sp _ = _
  rw [← hr j, ← map_pow, ← spC, ← map_mul]
  specialize he f
  rw [← RingHom.map_det, w.det] at he
  rw [← he]
  rw [aeval_def, eval₂_comp_left, show sp.comp (algebraMap R _) = H.toRingHom from
    RingHom.ext spC]
  apply congrArg (fun z => eval₂ H.toRingHom z f)
  funext ⟨i, n⟩
  dsimp only [Function.comp_apply]
  rw [map_mul, spC, map_pow, hr, W.slot_teich_mul, ← W.slot_map, sv, Fin.val_succ]

end Wire
end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TwistCertificate
