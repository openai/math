module

public import OAI.NumberTheory.Transcendence.Exponential.Displacement.Amp
public import OAI.NumberTheory.Transcendence.Exponential.Displacement.Schedule
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Spec
public import OAI.NumberTheory.Transcendence.Drive.RSys
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Span
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Light seeds at a comparison

Construct the seed's complex identities at scale. Small parameters in the argument,
along with coefficients from the lens and an extra interpolation parameter, are small
over **one** number field independent of schedule. The amplified monomial row, transported
to de Rham and globally scaled, lies there too, by testing it on monomials at rational
points. Likewise for its witness derivative by linear equivariance and interpolation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness

open Matrix MvPolynomial PolyAction Lens Arith Drive Groups Filter

variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
variable (H : Witness G x y) {J N : ℕ}

section

variable (D : Derivation ℚ ℂ ℂ)

-- P has the 1-jet of z.
private def Jet (P : MvPolynomial Unit ℂ) (z : ℂ) : Prop :=
  constantCoeff P = z ∧ constantCoeff (pderiv () P) = D z

private lemma jet_mul {P Q : MvPolynomial Unit ℂ} {z w : ℂ} (hP : Jet D P z)
    (hQ : Jet D Q w) : Jet D (P * Q) (z * w) := by
  simp [Jet, hP.1, hP.2, hQ.1, hQ.2, Derivation.leibniz]

private lemma jet_monoEval {τ : Type} {p : τ → MvPolynomial Unit ℂ} {z : τ → ℂ}
    (hp : ∀ i, Jet D (p i) (z i)) (m : τ →₀ ℕ) :
    Jet D (monoEval m p) (monoEval m z) := by
  induction m using Finsupp.induction_linear with
  | zero => simp [Jet]
  | add _ _ i j => rw [monoEval_add, monoEval_add]; exact jet_mul D i j
  | single a b =>
    rw [monoEval_single, monoEval_single]
    induction b with
    | zero => simp [Jet]
    | succ b i => rw [pow_succ, pow_succ]; exact jet_mul D i (hp _)

private lemma derivative_mem {τ : Type} [Fintype τ] {F : IntermediateField ℚ ℂ}
    (z : τ → ℂ) (v : Mon τ J → ℂ)
    (h : ∀ t ∈ F, evalVec J (z + t • (D ∘ z)) ⬝ᵥ v ∈ F) :
    (D ∘ evalVec J z) ⬝ᵥ v ∈ F := by
  let p : τ → MvPolynomial Unit ℂ := fun i => C (z i) + X () * C (D (z i))
  have hp (i) : Jet D (p i) (z i) := by simp [Jet, p]
  let P := ∑ m, C (v m) * evalVec J p m
  rw [dotProduct_comm]
  have : v ⬝ᵥ (D ∘ evalVec J z) = coeff (Finsupp.single () 1) P := by
    refine (Finset.sum_congr rfl ?_).trans (coeff_sum ..).symm
    intro m _
    have := (jet_monoEval D hp m.val).2
    rw [constantCoeff_eq, coeff_pderiv] at this
    rw [coeff_C_mul]
    congr 1
    simpa [evalVec_eq] using this.symm
  rw [this]
  apply coeff_mem_of_eval_mem F.toSubmodule
  intro x
  let r := algebraMap ℚ ℂ ∘ x
  have e : (fun i => eval r (p i)) = z + r () • (D ∘ z) := by funext; simp [p]
  specialize h (r ()) (F.algebraMap_mem _)
  change eval r P ∈ F
  simp only [P, _root_.map_sum, _root_.map_mul, eval_C, map_evalVec, e]
  rwa [dotProduct_comm] at h

end

private lemma segment {F : IntermediateField ℚ ℂ} {a b t : ℂ}
    (hy : y = a * b) (ha : a ∈ F) (ht : t ∈ F)
    (i : H.Island) (p : H.Lane i) {l : ℕ} (hl : l ≤ N) :
    ∃ v : H.Key J → ℂ,
      (fun m => (H.ev t ᵥ* (H.mat J N l i).map (Int.castRingHom ℂ)) (p, m)) =
        b ^ l • v ∧
      ∀ u, evalVec J x ⬝ᵥ u ∈ F → (H.D ∘ evalVec J x) ⬝ᵥ u ∈ F → v ⬝ᵥ u ∈ F := by
  have hyp : y ^ l = b ^ l * a ^ l := by rw [hy, mul_pow, mul_comm]
  have h := F.mul_mem (pow_mem ha l) (pow_mem ht p.val)
  cases i with
  | none =>
    refine ⟨(a ^ l * t ^ p.val) • evalVec J x, ?_, ?_⟩
    · funext m
      refine (H.ev_matA hl t p m).trans ?_
      rw [hyp]
      simp [mul_assoc]
    · intro u hu _
      rw [smul_dotProduct]
      exact F.mul_mem h hu
  | some i =>
    refine ⟨(a ^ l * t ^ p.val) • ((t^(H.e+1) - (l:ℂ)*t) • evalVec J x -
      H.D ∘ evalVec J x), ?_, ?_⟩
    · funext m
      refine (H.ev_matB hl t p m).trans ?_
      rw [hyp]
      simp [mul_assoc]
    · intro u hu hu'
      rw [smul_dotProduct, sub_dotProduct, smul_dotProduct]
      exact F.mul_mem h (F.sub_mem (F.mul_mem (F.sub_mem (pow_mem ht _)
        (F.mul_mem (F.natCast_mem _) ht)) hu) hu')

private lemma derivative_translate {F : IntermediateField ℚ ℂ}
    (P : Matrix ι ι ℂ) (z : Coord ι ν → ℂ) (hz : ∀ i, z i ∈ F) (hx : x = translate z P)
    (v : Mon (Coord ι ν) J → ℂ)
    (h : ∀ w, (∀ i, w i ∈ F) → evalVec J (translate w P) ⬝ᵥ v ∈ F) :
    (H.D ∘ evalVec J x) ⬝ᵥ v ∈ F := by
  apply derivative_mem
  intro t ht
  let u := H.L.map (Int.castRingHom ℂ) *ᵥ z
  have : x + t • (H.D ∘ x) = translate (z + t • u) P := by
    have e : H.D ∘ x = translate u P :=
      H.D_x.trans ((congrArg ((H.L.map (Int.castRingHom ℂ)).mulVec) hx).trans (H.equivariance _ _))
    refine (congrArg₂ (fun v w => v + t • w) hx e).trans (coord_ext ?_ (fun _ => rfl))
    change block z * P + t • (block u * P) = (block z + t • block u) * P
    rw [Matrix.add_mul, Matrix.smul_mul]
  rw [this]
  exact h _ (fun _ => F.add_mem (hz _) (F.mul_mem ht (F.sum_mem (fun _ _ =>
    F.mul_mem (F.intCast_mem _) (hz _)))))

open Amp

variable [DecidableEq ν] {κ : Type} [Fintype κ] [DecidableEq κ]
variable {F K : IntermediateField ℚ ℂ} {σ : Scale}

private def SmallPair (F : IntermediateField ℚ ℂ) (Q : Pair ι ℂ) :=
  Q.d ∈ F ∧ ∀ i j, Q.N i j ∈ F

private def Samples (F : IntermediateField ℚ ℂ) (P : GL ι ℂ) (M : GL κ ℂ) (c : ℂ)
    (B : Pair ι (MvPolynomial κ ℤ)) : Prop :=
  ∀ r : κ → ℚ, ∃ Q, SmallPair F Q ∧ Along P c
    (B.map (beval ((M⁻¹).val *ᵥ (algebraMap ℚ ℂ ∘ r)))) Q

variable {P : GL ι ℂ} {M : GL κ ℂ} {c : ℂ} {B : Pair ι (MvPolynomial κ ℤ)}

omit [DecidableEq ι] [DecidableEq ν] in
private lemma signature_mem {Q : Pair ι ℂ} (h : SmallPair F Q)
    (z : Coord ι ν → ℂ) (hz : ∀ i, z i ∈ F) (m : Mon (Coord ι ν) J) :
    signature Q z m ∈ F := by
  have hi : ∀ i, input Q z i ∈ F := by
    rintro (⟨i,j⟩|i)
    · exact F.sum_mem (fun _ _ => F.mul_mem (hz _) (h.2 _ _))
    · exact F.mul_mem h.1 (hz _)
  rw [signature, evalVec_prod]
  exact F.mul_mem (pow_mem h.1 _) (prod_mem (fun _ _ => pow_mem (hi _) _))

private def response (B : Pair ι (MvPolynomial κ ℤ)) (M : GL κ ℂ) (c : ℂ)
    (m : Mon (Coord ι ν) J) :
    Matrix (Mon (Coord ι ν) J) (Mon κ (order ν B J)) ℂ :=
  c ^ J • ((carrier B m).map (Int.castRingHom ℂ) *
    affMat (order ν B J) (M⁻¹).val 0)

private lemma response_small (h : Samples F P M c B) (m : Mon (Coord ι ν) J)
    (z : Coord ι ν → ℂ) (hz : ∀ i, z i ∈ F) (n) :
    (evalVec J (translate z P.val) ᵥ* response B M c m) n ∈ F := by
  apply mem_of_sum_evalVec_mem F.toSubmodule
  intro r
  simp only [Algebra.smul_def, map_evalVec]
  change evalVec _ (algebraMap ℚ ℂ ∘ r) ⬝ᵥ (evalVec J _ ᵥ* response B M c m) ∈ F
  obtain ⟨Q, hs, ha⟩ := h r
  rw [dotProduct_comm, response, vecMul_smul, smul_dotProduct, smul_eq_mul,
    ← vecMul_vecMul, ← dotProduct_mulVec, affMat_mulVec_evalVec_linear, carrier_signature,
    ← signature_along ha]
  exact signature_mem hs z hz m

private lemma response_mul (m : Mon (Coord ι ν) J) :
    response B M c m * affMat (order ν B J) M.val 0 =
      c ^ J • (carrier B m).map (Int.castRingHom ℂ) := by
  rw [response, Matrix.smul_mul, Matrix.mul_assoc, ← affMat_mul_linear, Units.inv_mul,
    affMat_one, Matrix.mul_one]

private lemma response_law (h : Samples F P M c B)
    {a b t : ℂ} (z : Coord ι ν → ℂ) (hz : ∀ i, z i ∈ F)
    (hx : x = translate z P.val) (hy : y = a * b) (ha : a ∈ F) (ht : t ∈ F)
    (i : H.Island) {l : ℕ} (hl : l ≤ N) (j : H.Arg J i) :
    ∃ u, (∀ n, u n ∈ F) ∧ b ^ l • (u ᵥ* affMat (order ν B J) M.val 0) =
      ((c ^ J • H.ev t) ᵥ* (H.mat J N l i).map (Int.castRingHom ℂ)) ᵥ*
        (Amp.lift B j).map (Int.castRingHom ℂ) := by
  obtain ⟨v, hv, hv'⟩ := H.segment (J := J) hy ha ht i j.1 hl
  refine ⟨v ᵥ* response B M c j.2, fun n => ?_, ?_⟩
  · let u := fun i => response B M c j.2 i n
    have hs (w : Coord ι ν → ℂ) (hw : ∀ i, w i ∈ F) :
        evalVec J (translate w P.val) ⬝ᵥ u ∈ F := response_small h _ w hw n
    have hx' : evalVec J x ⬝ᵥ u ∈ F := (congrArg (evalVec J) hx).symm ▸ hs z hz
    exact hv' u hx' (H.derivative_translate _ z hz hx _ hs)
  · rw [vecMul_vecMul, response_mul, vecMul_smul, smul_vecMul, smul_vecMul, lift_vecMul, hv,
      smul_vecMul, smul_comm]

variable {focus : κ → ℤ}

private lemma samples_of_lens {I : Type*} {Y : RSys qbar I κ} {A : RSys qbar I ι}
    (σ : Scale) (L : LensAt Y A focus) :
    ∃ T : Set ℂ, T.Finite ∧ (∀ t ∈ T, t ∈ σ.S) ∧
      ∀ F : IntermediateField ℚ ℂ, (∀ t ∈ T, t ∈ F) → ∃ c : ℂ, c ≠ 0 ∧
        Samples F (GeneralLinearGroup.map σ.ι.toRingHom A.P)
          (GeneralLinearGroup.map σ.ι.toRingHom Y.P) c L.B := by
  let g := algebraMap qbar ℂ
  let p : Option (ι × ι) → MvPolynomial κ qbar :=
    fun i => i.elim L.R.d (fun ij => L.R.N ij.1 ij.2)
  refine ⟨g '' (⋃ i, ((p i).coeffs : Set qbar)), (Set.finite_iUnion
    (fun _ => Finset.finite_toSet _)).image _, ?_, ?_⟩
  · rintro _ ⟨_, _, rfl⟩
    exact σ.S.algebraMap_mem _
  intro F hF
  obtain ⟨c, hc, h⟩ := L.alongP
  refine ⟨σ.ι c, (map_ne_zero _).mpr hc, ?_⟩
  intro r
  let f := σ.ι.toRingHom
  let r' := algebraMap ℚ ℂ ∘ r
  have hr : f ∘ r' = r' := by ext; simp [r']
  specialize h ((Y.P⁻¹).val *ᵥ r')
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at h
  have ha := h.map f
  have e : f ∘ ((Y.P⁻¹).val *ᵥ r') =
      (GeneralLinearGroup.map f Y.P)⁻¹.val *ᵥ r' := by
    refine (funext (f.map_mulVec _ _)).trans ?_
    rw [hr]
    rfl
  rw [Pair.map_beval, e] at ha
  refine ⟨_, ?_, ha⟩
  have hm (i) : f (eval₂ g r' (p i)) ∈ F := by
    rw [eval₂_eq, _root_.map_sum]
    refine F.sum_mem (fun m hm => ?_)
    rw [_root_.map_mul, _root_.map_prod]
    refine F.mul_mem ?_ (prod_mem (fun j _ => ?_))
    · change σ.ι (algebraMap qbar ℂ _) ∈ _
      rw [σ.ι.commutes]
      exact hF _ ⟨_, Set.mem_iUnion.mpr ⟨i, coeff_mem_coeffs m (mem_support_iff.mp hm)⟩, rfl⟩
    · rw [_root_.map_pow, show f (r' j) = r' j from congrFun hr j]
      exact pow_mem (F.algebraMap_mem _) _
  exact ⟨hm none, fun i j => hm (some (i,j))⟩

/-- Field coordination fact about light representatives, isolated for assembly. -/
def LightCoordination : Prop :=
  ∀ (σ : Scale) (β : qbar) (T : Set ℂ), T.Finite → (∀ t ∈ T, t ∈ σ.S) →
    ∃ K F : IntermediateField ℚ ℂ, NumberField K ∧ (β : ℂ) ∈ K ∧ ¬ (F : Set ℂ).Countable ∧
      (∀ t ∈ T, t ∈ F) ∧
      ∀ z ∈ F, ∃ v, σ.Light v ∧ σ.Rep v z ∧ ∀ᶠ r in σ.ultra, v r ∈ K

variable {H} {base : IntermediateField ℚ ℂ}

/-- The remaining ingredients of the seed. -/
structure Kit (V : Vertex base κ) (focus : κ → ℤ)
    (B : Pair ι (MvPolynomial κ ℤ)) (K : IntermediateField ℚ ℂ) (S : H.Schedule) where
  σ : Scale
  β : qbar
  mem : (β : ℂ) ∈ K
  decks : ∃ c ≤ S.b, V.HasDecks False 1 c
  card : Nat.card κ ≤ S.b
  cardMon : Nat.card (Mon κ (order ν B S.J)) ≤ S.b
  bound : order ν B S.J ≤ S.b
  focus_le (r) : (focus r).natAbs ≤ S.b
  bound_lift (i : H.Island) (j a : H.Arg S.J i) (n) :
    |(Amp.lift B j a n : ℝ)| ≤ Real.exp S.b
  ev : H.Space S.J S.N → ℂ
  u : (i : H.Island) → Fin S.L → H.Arg S.J i → Mon κ (order ν B S.J) → ℂ
  indep : LinearIndependent ℚ ev
  light (i k j n) : ∃ v, σ.Light v ∧ σ.Rep v (u i k j n) ∧ ∀ᶠ r in σ.ultra, v r ∈ K
  law (i k j) :
    σ.ι (Complex.exp β) ^ S.time i k •
        (u i k j ᵥ* affMat (order ν B S.J) (V.P.val.map σ.ι) 0) =
      (ev ᵥ* (H.mat S.J S.N (S.time i k) i).map (Int.castRingHom ℂ)) ᵥ*
        (Amp.lift B j).map (Int.castRingHom ℂ)

variable {V : Vertex base κ}

@[implicit_reducible]
def Kit.make [NumberField base] [NumberField K] {S : H.Schedule}
    (W : Kit V focus B K S) : Lift.Seed S.board where
  F := base
  K := K
  α := W.σ
  β := W.β
  ι := κ
  V := V
  d := order ν B S.J
  x := focus
  M _ := Amp.lift B
  ev := W.ev
  u := W.u
  β_mem := W.mem
  decks := W.decks
  card_ι := W.card
  card_Mon := W.cardMon
  d_le := W.bound
  x_le := W.focus_le
  M_le := W.bound_lift
  ev_indep := W.indep
  u_light := W.light
  law := W.law

lemma kit_exists (H : Witness G x y) (lc : LightCoordination) (hv : V.Ready False)
    {pr : Set Nat.Primes} {A : RSys qbar (↥pr × ↥(GK base)) ι}
    (L : LensAt (V.sys pr) A focus)
    (σ : Scale) (β : qbar) (z : Coord ι ν → ℂ) (hz : ∀ i, z i ∈ σ.S)
    (hx : x = translate z (A.P.val.map σ.ι))
    (a : ℂ) (ha : a ∈ σ.S) (hy : y = a * σ.ι (Complex.exp β)) :
    ∃ (K : IntermediateField ℚ ℂ) (r : ℕ → ℕ), NumberField K ∧
      (∀ f, Grows f → Grows (fun s => r (f s))) ∧
      ∀ S : H.Schedule, r S.J ≤ S.b → Nonempty (Kit V focus L.B K S) := by
  obtain ⟨T, hT, hTs, h⟩ := samples_of_lens σ L
  obtain ⟨K, F, hK, hm, hunc, hF, hl⟩ := lc σ β (insert a (T ∪ Set.range z))
    ((hT.union (Set.finite_range _)).insert _) (by
      rintro _ (rfl|ht|⟨_, rfl⟩)
      exacts [ha, hTs _ ht, hz _])
  obtain ⟨c, hc, hs⟩ := h F (fun _ ht => hF _ (.inr (.inl ht)))
  have hz' (i) : z i ∈ F := hF _ (.inr (.inr ⟨i, rfl⟩))
  have ha' : a ∈ F := hF _ (.inl rfl)
  obtain ⟨d, _, hd⟩ := hv 1
  obtain ⟨C, hC⟩ := lift_bound ν L.B
  obtain ⟨D, hD⟩ := (Set.finite_range (fun i => (focus i).natAbs)).bddAbove
  let o := order ν L.B
  refine ⟨K, fun J => max (max (max d (Nat.card κ)) (Fintype.card (Mon κ (o J))))
    (max (o J) (max D (J*C))), hK, ?_, ?_⟩
  · intro f hf
    have ho : Grows (fun s => o (f s)) := hf.mul (.const _)
    exact .max' (.max' (.const _) (ho.cardMon κ)) (ho.max' (.max' (.const _) (hf.mul (.const _))))
  intro S hb
  simp only [sup_le_iff] at hb
  obtain ⟨⟨⟨hd', hk'⟩, hn⟩, ho', hD', hC'⟩ := hb
  obtain ⟨t, ht, he⟩ := H.exists_ev S.J S.N hunc
  choose u hu hu' using fun i k => H.response_law (J := S.J) hs z hz' hx hy ha' ht i (S.time_le i k)
  refine ⟨⟨σ, β, hm, ⟨d, hd', hd⟩, hk', ?_, ho', ?_, ?_, _, u,
    linearIndependent_scale he (pow_ne_zero S.J hc),
    fun i k j n => hl _ (hu i k j n), hu'⟩⟩
  · rwa [Nat.card_eq_fintype_card]
  · exact fun _ => (hD (Set.mem_range_self _)).trans hD'
  · intro i j a n
    exact (hC j a n).trans (Real.exp_le_exp.mpr (by exact_mod_cast hC'))

end OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
