module

public import OAI.NumberTheory.Transcendence.Modularity.Def.SieveUpgrade
public import OAI.NumberTheory.Transcendence.Modularity.Def.SieveLinearGroup

/-!
# Signed permutation interpolation; p=2,3

To prove vanishing of an additive invariant d on a representation, we can
exhibit a signed permutation basis (with controlled stabilizers). We check
stabilizers in PGL₂(𝔽ₚ) by verifying a particular unipotent moves every index.
* p = 2: A pair of copies of adjoint has an honest permutation basis.
* p = 3: traceless adjoint has signed permutation basis from a quaternion
  subgroup.
* The method is also used at p = 5 in the next file.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def.Sieving

open Matrix MatrixGroups Representation Module Function

attribute [local instance] factInterp

variable {G : Type} [Group G] [Finite G]

section General

variable {p : Nat.Primes}
local notation "k" => ZMod p
local notation "P" => PGL(2, k)
local notation "U" => ProjGenLinGroup.mk (G2.n k 1)

variable {d : ValuationOnReps p G} (hd : IsValuationOnReps p G d)
  (hv : VanishesOnPerm p G d) {f : G →* PGL(2, ZMod p)} (hf : Injective f)
  {M : Type} [AddCommGroup M] [Module (ZMod p) M] [Finite M]
  {ι : Type} [Fintype ι]

include hd hv hf

lemma perm_zero [MulAction P ι] (move : p.val ≠ 5 → ∀ i : ι, U • i ≠ i) :
    d ((perm k P ι).comp f) = 0 := by
  let := MulAction.compHom ι f
  have h : (perm k P ι).comp f = perm k G ι := MonoidHom.ext fun g =>
    LinearMap.ext fun x => funext fun i => by
      change x ((f g)⁻¹ • i) = x (f g⁻¹ • i)
      rw [map_inv]
  rw [h]
  refine hd.perm_zero _ fun i => hv _ ?_
  by_cases hp : p.val = 5
  · exact .inl hp
  refine .inr fun dvd => ?_
  rw [← Subgroup.card_map_of_injective hf] at dvd
  obtain ⟨g,z,hz,e⟩ := contains_n_aux ProjGenLinGroup.mk ProjGenLinGroup.mk_surjective _ dvd
  refine move hp (g • i) (smul_left_cancel g⁻¹ ?_)
  rw [inv_smul_smul, ← mul_smul, ← mul_smul, ← e]
  exact hz

lemma unsigned (μ : Representation k P M) (b : Basis ι k M)
    (stable : ∀ g i, ∃ j, μ g (b i) = b j)
    (move : p.val ≠ 5 → ∀ i, μ U (b i) ≠ b i) :
    d (μ.comp f) = 0 := by
  choose σ hσ using stable
  let : MulAction P ι :=
    { smul := σ
      one_smul := fun i => b.injective ((hσ 1 i).symm.trans (by simp))
      mul_smul := fun g h i => b.injective (by
        change b (σ _ _) = b (σ g (σ h i))
        rw [← hσ, map_mul, Module.End.mul_apply, hσ, hσ]) }
  let L : IntertwiningMap ((perm k P ι).comp f) (μ.comp f) :=
    ⟨Fintype.linearCombination k b,
      fun g => (perm.lift μ b fun _ _ => (hσ _ _).symm).isIntertwining' (f g)⟩
  have h : Bijective L := by
    rw [show ⇑L = b.equivFun.symm by funext x; rw [b.equivFun_symm_apply]; rfl]
    exact b.equivFun.symm.bijective
  rw [← hd.iso (L.ofBijective h)]
  exact perm_zero hd hv hf (fun hp i hi => move hp i ((hσ U i).trans (congrArg b hi)))

omit hd hv hf

section
variable {A : Type*} [AddCommGroup A] {x y z : A}

/-- Equal up to sign. -/
def PM (x y : A) := x = y ∨ x = -y

lemma PM.symm : PM x y → PM y x :=
  Or.imp Eq.symm (fun h => by rw [h, neg_neg])

lemma PM.trans : PM x y → PM y z → PM x z := by
  rintro (rfl|rfl) h
  · exact h
  rcases h with rfl|rfl
  · exact .inr rfl
  · exact .inl (neg_neg _)

lemma PM.map {F B : Type*} [AddCommGroup B] [FunLike F A B] [AddMonoidHomClass F A B]
    (h : PM x y) (t : F) : PM (t x) (t y) := by
  rcases h with rfl|rfl
  · exact .inl rfl
  · exact .inr (map_neg _ _)
end

omit [Finite M] [Fintype ι] in
lemma signedAction (μ : Representation k P M) (b : Basis ι k M)
    (stable : ∀ g i, ∃ j, PM (μ g (b i)) (b j)) :
    ∃ _ : MulAction P ι, ∀ (g : P) i, PM (μ g (b i)) (b (g • i)) := by
  have unique {i j} (h : PM (b i) (b j)) : i = j := by
    classical
    by_contra hn
    have e := h.map (b.coord i)
    simp [PM, Ne.symm hn] at e
  choose σ hσ using stable
  refine ⟨{ smul := σ, one_smul := ?_, mul_smul := ?_ }, hσ⟩
  · intro g h i; apply unique
    refine (hσ (g*h) i).symm.trans ?_
    rw [map_mul]
    exact ((hσ h i).map (μ g)).trans (hσ g _)
  · intro i; apply unique
    change PM (b (σ 1 i)) (b i)
    simpa using (hσ 1 i).symm

include hd hv hf

lemma signed (μ : Representation k P M) (b : Basis ι k M) (h2 : (2 : k) ≠ 0)
    (stable : ∀ g i, ∃ j, PM (μ g (b i)) (b j))
    (move : p.val ≠ 5 → ∀ i, ¬ PM (μ U (b i)) (b i)) :
    d (μ.comp f) = 0 := by
  classical
  obtain ⟨_,act⟩ := signedAction μ b stable
  -- A basis indexed by signed labels.
  let T : M × M →ₗ[k] M × M :=
    ((LinearMap.fst k M M) - LinearMap.snd k M M).prod
      ((LinearMap.fst k M M) + LinearMap.snd k M M)
  have inj : Injective T := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x,y⟩ h
    obtain rfl : x = y := sub_eq_zero.mp (congrArg Prod.fst h)
    have hx : (2 : k) • x = 0 := by rw [two_smul]; exact congrArg Prod.snd h
    rw [smul_eq_zero.mp hx |>.resolve_left h2]
    rfl
  let B := ((b.prod b).map (.ofInjectiveEndo T inj)).map
    ((LinearEquiv.refl k M).prodCongr b.equivFun)
  have l (i) : B (.inl i) = (b i, Pi.single i 1) := by simp [B, T, Finsupp.single_eq_pi_single]
  have r (i) : B (.inr i) = (-b i, Pi.single i 1) := by simp [B, T, Finsupp.single_eq_pi_single]
  have s (g : P) (i : ι) : perm k P ι g (Pi.single i 1) = Pi.single (g • i) 1 :=
    funext fun _ => by simp [perm_apply, Pi.single_apply, inv_smul_eq_iff]
  have h0 := perm_zero hd hv hf (ι := ι) fun hp i e =>
    move hp i (by simpa only [e] using act U i)
  suffices h : d ((μ.prod (perm k P ι)).comp f) = 0 by
    simpa only [h0, add_zero] using
      ((hd.prod (μ.comp f) ((perm k P ι).comp f)).symm.trans h)
  refine unsigned hd hv hf _ B ?_ ?_
  · rintro g (i|i) <;> rcases act g i with e|e
    case' inl.inl => use Sum.inl (g • i)
    case' inl.inr => use Sum.inr (g • i)
    case' inr.inl => use Sum.inr (g • i)
    case' inr.inr => use Sum.inl (g • i)
    all_goals simp [l, r, e, s]
  · rintro hp (i|i) h
    · apply move hp i; left; simpa [l] using congrArg Prod.fst h
    · apply move hp i; left; simpa [r] using congrArg Prod.fst h

end General

open G2 ProjGenLinGroup

namespace MixedTate

abbrev prime : Nat.Primes := ⟨2, Nat.prime_two⟩
local notation "k" => ZMod prime

private def v : Fin 8 → Mat prime × Mat prime :=
  ![(!![0,0;0,1], !![0,0;1,1]),
    (!![0,1;0,1], !![1,0;1,0]),
    (!![1,0;0,0], !![1,1;0,0]),
    (!![1,0;1,0], !![0,1;0,1]),
    (!![1,1;0,0], !![1,0;0,0]),
    (!![0,0;1,1], !![0,0;0,1]),
    (!![1,1;1,0], !![0,0;0,0]),
    (!![0,1;1,1], !![0,0;0,0])]

private lemma independent : LinearIndependent k v := by
  rw [Fintype.linearIndependent_iff]
  intro c h
  rw [Fin.sum_univ_eight, Prod.ext_iff, ← Matrix.ext_iff, ← Matrix.ext_iff] at h
  simp [v, Fin.forall_fin_two] at h
  dsimp [prime] at *
  simp [Fin.forall_fin_succ]
  grind

private abbrev R := (Ad prime).prod (Ad prime)

private lemma R_apply (g) (x) : R g x = (Ad prime g x.1, Ad prime g x.2) := rfl

set_option backward.isDefEq.respectTransparency false in
private lemma unipotent :
    (∀ i, ∃ j, R (mk (n k 1)) (v i) = v j) ∧
    (∀ i, R (mk (n k 1)) (v i) ≠ v i) := by
  simp -index only [R_apply, Ad_mk, ← AddChar.map_neg_eq_inv,
    val_n, Prod.ext_iff, ne_eq, ← Matrix.ext_iff, mul_apply, Fin.sum_univ_two]
  decide +kernel

set_option backward.isDefEq.respectTransparency false in
private lemma stable (g) : ∀ i, ∃ j, R g (v i) = v j := by
  induction g using pgl_induction with
  | hn => exact unipotent.1
  | ha x =>
    have e : x = 1 := by
      suffices h : ∀ t : k, t ≠ 0 → t = 1 from Units.ext (h x x.ne_zero)
      decide
    rw [e, map_one, map_one, map_one]
    exact fun i => ⟨i,rfl⟩
  | hw =>
    simp -index only [R_apply, Ad_mk, val_w, val_w_inv, Prod.ext_iff,
      ← Matrix.ext_iff, mul_apply, Fin.sum_univ_two]
    decide +kernel
  | hm g h hg hh =>
    intro i
    obtain ⟨j,e⟩ := hh i
    rw [map_mul, Module.End.mul_apply, e]
    exact hg j

lemma vanishes {d : ValuationOnReps prime G} (hd : IsValuationOnReps prime G d)
    (hv : VanishesOnPerm prime G d) {f : G →* PGL(2, k)} (hf : Injective f) :
    d ((Ad prime).comp f) = 0 := by
  let b := basisOfLinearIndependentOfCardEqFinrank independent (by
    simp [finrank_prod, Mat, finrank_matrix])
  have h := unsigned hd hv hf R b
  rw [show ⇑b = v from coe_basisOfLinearIndependentOfCardEqFinrank ..] at h
  replace h := (hd.prod ((Ad prime).comp f) ((Ad prime).comp f)).symm.trans
    (h stable fun _ => unipotent.2)
  omega

end MixedTate

-- As in Def.Selmer.Ad dim_ad0 (that file is mathematically downstream
-- and we don't import it for this short calculation).
lemma dim_matZero (p : Nat.Primes) : finrank (ZMod p) (MatZero p) = 3 := by
  have h := (traceLinearMap (Fin 2) (ZMod p) (ZMod p)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr trace_surjective, finrank_top, finrank_matrix,
    finrank_self, Fintype.card_fin] at h
  exact Nat.add_left_cancel h

namespace Three

abbrev prime : Nat.Primes := ⟨3, by decide⟩
local notation "k" => ZMod prime

private def v : Fin 3 → MatZero prime :=
  ![⟨!![0,-1;1,0], by simp [matZero]⟩,
    ⟨!![1,1;1,-1], by simp [matZero]⟩,
    ⟨!![-1,1;1,1], by simp [matZero]⟩]

private lemma independent : LinearIndependent k v := by
  rw [Fintype.linearIndependent_iff]
  intro c h
  rw [Fin.sum_univ_three, Subtype.ext_iff, ← Matrix.ext_iff] at h
  simp [v, Fin.forall_fin_two] at h
  dsimp [prime] at *
  simp [Fin.forall_fin_succ]
  grind

set_option backward.isDefEq.respectTransparency false in
private lemma unipotent :
    (∀ i, ∃ j, PM (AdZero prime (mk (n k 1)) (v i)) (v j)) ∧
    (∀ i, ¬ PM (AdZero prime (mk (n k 1)) (v i)) (v i)) := by
  simp -index only [PM, Subtype.ext_iff, val_AdZero, Ad_mk,
    ← AddChar.map_neg_eq_inv, val_n, ← Matrix.ext_iff, mul_apply, Fin.sum_univ_two]
  decide +kernel

set_option backward.isDefEq.respectTransparency false in
private lemma stable (g) : ∀ i, ∃ j, PM (AdZero prime g (v i)) (v j) := by
  induction g using pgl_induction with
  | hn => exact unipotent.1
  | ha x =>
    have e : x = 1 ∨ x = -1 := by
      have h : ∀ t : k, t ≠ 0 → t = 1 ∨ t = -1 := by decide
      exact Or.imp Units.ext Units.ext (h x x.ne_zero)
    rcases e with rfl|rfl
    · rw [map_one, map_one, map_one]
      exact fun i => ⟨i,.inl rfl⟩
    · simp -index only [PM, Subtype.ext_iff, val_AdZero, Ad_mk,
        ← map_inv, inv_neg_one, val_a, ← Matrix.ext_iff, mul_apply, Fin.sum_univ_two]
      decide +kernel
  | hw =>
    simp -index only [PM, Subtype.ext_iff, val_AdZero, Ad_mk,
      val_w, val_w_inv, ← Matrix.ext_iff, mul_apply, Fin.sum_univ_two]
    decide +kernel
  | hm g h hg hh =>
    intro i
    obtain ⟨j,e⟩ := hh i
    obtain ⟨l,e'⟩ := hg j
    rw [map_mul, Module.End.mul_apply]
    exact ⟨l, (e.map _).trans e'⟩

lemma vanishes {d : ValuationOnReps prime G} (hd : IsValuationOnReps prime G d)
    (hv : VanishesOnPerm prime G d) {f : G →* PGL(2, k)} (hf : Injective f) :
    d ((AdZero prime).comp f) = 0 := by
  let b := basisOfLinearIndependentOfCardEqFinrank independent (by
    rw [Fintype.card_fin, dim_matZero])
  have h := signed hd hv hf (AdZero prime) b (by decide)
  rw [show ⇑b = v from coe_basisOfLinearIndependentOfCardEqFinrank ..] at h
  exact h stable fun _ => unipotent.2

end Three

end OAI.NumberTheory.Transcendence.Modularity.Def.Sieving
