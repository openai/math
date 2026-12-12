module

public import OAI.NumberTheory.Transcendence.Modularity.Def.SieveInterpolate
import OAI.NumberTheory.Transcendence.Modularity.Def.SieveSigned
import OAI.NumberTheory.Transcendence.Modularity.Def.LocalShapiro

/-!
# An 𝔽₅ heart and conclusion of interpolation

An action of PGL₂(𝔽₅) on a set of five points can be seen concretely from
the moment curve

    v(t) = !![t², t³;
             2t, -t²]

in the traceless matrices. Its directed differences transform under the
signed adjoint representation. This gives adjoint as middle subquotient
of a signed permutation representation (with outer terms signed as
well). Applying `SESUpgrade` and vanishing on signed permutation
representations does the job.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def

open Matrix MatrixGroups Representation Function

local instance factFiveHeart : Fact (Nat.Prime 5) := ⟨by decide⟩

namespace Sieving.PadicLogarithms

open G2 ProjGenLinGroup

abbrev p : Nat.Primes := ⟨5, by decide⟩
local notation "k" => ZMod p
local notation "P" => PGL(2, k)

lemma unit_pow (x : kˣ) : (x.val ^ 2)^2 = 1 :=
  (by decide : ∀ t : k, t ≠ 0 → (t^2)^2 = 1) _ x.ne_zero

def sign : P →* k :=
  lift ((powMonoidHom 2).comp ((Units.coeHom k).comp GeneralLinearGroup.det))
    (MonoidHom.ext fun x => by
      change (GeneralLinearGroup.det (.scalar _ x)).val ^ 2 = 1
      rw [GeneralLinearGroup.det_scalar, Fintype.card_fin, Units.val_pow_eq_pow_val,
        unit_pow])

lemma sign_mk (g) : sign (mk g) = g.det.val ^ 2 := rfl

lemma sign_pm (g) : PM (sign g) 1 := by
  cases g
  exact sq_eq_one_iff.mp (unit_pow _)

/-- The five points. -/
def v (t : k) : MatZero p :=
  ⟨!![t^2,t^3; 2*t,-t^2], by simp [matZero]⟩

def Rel (g : P) (f : k → k) : Prop :=
  ∀ x y, AdZero p g (v x - v y) = sign g • (v (f x) - v (f y))

lemma Rel.one : Rel 1 id := by intro x y; simp

lemma Rel.mul {g h} {f F} (e : Rel g f) (E : Rel h F) : Rel (g*h) (f ∘ F) := by
  intro x y
  rw [map_mul, Module.End.mul_apply, E, map_smul, e, map_mul, mul_comm, mul_smul]
  rfl

lemma Rel.exists (g) : ∃ f, Rel g f := by
  induction g using pgl_induction with
  | hn =>
    use (· + 1)
    simp -index only [Rel, sign_mk, det_n, Units.val_one, one_pow, one_smul,
      Subtype.ext_iff, val_AdZero, Ad_mk, ← AddChar.map_neg_eq_inv, val_n, ← Matrix.ext_iff,
      mul_apply, Fin.sum_univ_two]
    simp only [Fin.forall_fin_two]
    decide +kernel
  | ha s =>
    use (s.val * ·)
    simp -index only [Rel, sign_mk, det_a, Subtype.ext_iff, val_AdZero, Ad_mk, ← map_inv,
      val_a, Units.val_inv_eq_inv_val, ← Matrix.ext_iff, mul_apply, Fin.sum_univ_two]
    have hs := s.ne_zero
    generalize s.val = t at *
    revert t
    simp only [Fin.forall_fin_two]
    decide +kernel
  | hw =>
    use fun t => 2*t^3
    simp -index only [Rel, sign_mk, det_w, Units.val_one, one_pow, one_smul,
      Subtype.ext_iff, val_AdZero, Ad_mk, val_w, val_w_inv, ← Matrix.ext_iff, mul_apply,
      Fin.sum_univ_two]
    simp only [Fin.forall_fin_two]
    decide +kernel
  | hm g h hg hh =>
    obtain ⟨_,e⟩ := hg
    obtain ⟨_,E⟩ := hh
    exact ⟨_,e.mul E⟩

lemma Rel.eq_id {f} (e : Rel 1 f) : f = id := by
  funext x
  have h := e (x+1) x
  simp only [map_one, Module.End.one_apply, one_smul] at h
  change f x = x
  generalize f x = a at *
  generalize f (x+1) = b at *
  revert x a b
  simp only [Subtype.ext_iff, ← Matrix.ext_iff]
  simp only [Fin.forall_fin_two]
  decide +kernel

lemma Rel.unique {g f F} (e : Rel g f) (E : Rel g F) : f = F := by
  obtain ⟨h,H⟩ := Rel.exists g⁻¹
  have eh : f ∘ h = id := Rel.eq_id (by simpa only [mul_inv_cancel] using e.mul H)
  have hE : h ∘ F = id := Rel.eq_id (by simpa only [inv_mul_cancel] using H.mul E)
  calc
    f = f ∘ (h ∘ F) := by rw [hE]; rfl
    _ = F := by rw [← comp_assoc, eh]; rfl

local instance pointsAction : MulAction P k where
  smul g := (Rel.exists g).choose
  one_smul := congrFun ((Rel.exists 1).choose_spec.unique Rel.one)
  mul_smul g h := congrFun ((Rel.exists _).choose_spec.unique
    ((Rel.exists g).choose_spec.mul (Rel.exists h).choose_spec))

lemma v_zero : v 0 = 0 := by
  simp only [Subtype.ext_iff, ← Matrix.ext_iff]
  simp only [Fin.forall_fin_two]
  decide +kernel

lemma act_v (g : P) (x : k) :
    AdZero p g (v x) = sign g • (v (g • x) - v (g • 0)) := by
  rw [← sub_zero (v x), ← v_zero]
  exact (Rel.exists g).choose_spec x 0

open LocalEP

def line : Representation k P k :=
  (algebraMap k (Module.End k k)).toMonoidHom.comp sign

lemma line_apply (g) (x) : line g x = sign g * x := rfl

abbrev five := permute line k
abbrev four := kerR (aug line k)

abbrev Space := (aug line k).toLinearMap.ker

lemma sum_zero (c : Space) : ∑ x, c.val x = 0 := c.prop

def heart : four.IntertwiningMap (AdZero p) where
  toLinearMap := (Fintype.linearCombination k v).comp Space.subtype
  isIntertwining' g := LinearMap.ext fun c => by
    change (Fintype.linearCombination k v) (five g c.val) =
      AdZero p g ((Fintype.linearCombination k v) c.val)
    simp -index only [Fintype.linearCombination_apply, map_sum, map_smul, act_v]
    simp_rw [smul_sub, Finset.sum_sub_distrib]
    have hc : ∑ x : k, c.val x = 0 := sum_zero c
    rw [← Finset.sum_smul, hc, zero_smul, sub_zero]
    exact (Fintype.sum_equiv (MulAction.toPerm g) _ _ fun x => by
      rw [MulAction.toPerm_apply, permute_apply, inv_smul_smul, line_apply, mul_comm,
        mul_smul]).symm

def const : line.IntertwiningMap four where
  toLinearMap := (diag line k).toLinearMap.codRestrict Space fun y => by
    change (∑ _ : k, y) = 0
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  isIntertwining' g := LinearMap.ext fun _ => rfl

lemma const_injective : Injective const :=
  fun _ _ h => congrFun (congrArg Subtype.val h) 0

lemma sum_five {M : Type} [AddCommMonoid M] (c : k → M) :
    ∑ x, c x = c 0 + c 1 + c 2 + c 3 + c 4 :=
  Fin.sum_univ_five c

lemma exactHeart : Exact const heart := by
  intro c
  change (∑ x, c.val x • v x) = 0 ↔ _
  constructor
  · intro h
    refine ⟨c.val 0, Subtype.ext (funext fun x => ?_)⟩
    change c.val 0 = c.val x
    have hz := sum_zero c
    rw [sum_five] at h hz
    rw [Subtype.ext_iff, ← Matrix.ext_iff] at h
    simp [v, Fin.forall_fin_two] at h
    suffices he : ∀ y : k, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 by
      specialize he x
      generalize c.val = f at *; clear c
      revert f; dsimp [p] at *; intros
      grind
    decide
  · rintro ⟨y,rfl⟩
    change (∑ x, y • v x) = 0
    rw [← Finset.smul_sum, sum_five]
    apply smul_eq_zero_of_right
    rw [Subtype.ext_iff, ← Matrix.ext_iff]
    simp only [Fin.forall_fin_two]
    decide +kernel

lemma aug_surjective : Surjective (aug line k) :=
  fun y => ⟨Pi.single 0 y, by change ∑ x : k, Pi.single 0 y x = y; simp [Pi.single_apply]⟩

open Module in
lemma heart_surjective : Surjective heart := by
  have h := (aug line k).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr aug_surjective, finrank_top, finrank_self, finrank_fintype_fun_eq_card,
    ZMod.card] at h
  apply (LinearMap.range_eq_top (f := heart.toLinearMap)).mp
  apply Submodule.eq_top_of_finrank_eq
  have e := rank_exact (f := const.toLinearMap) (g := heart.toLinearMap) exactHeart
  rw [LinearMap.finrank_range_of_inj const_injective, finrank_self] at e
  rw [dim_matZero]
  exact Nat.add_left_cancel (e.trans (Nat.add_left_cancel h))

variable {G : Type} [Group G] [Finite G]

def restrict
    {L M : Type} [AddCommGroup L] [Module k L] [AddCommGroup M] [Module k M]
    {μ : Representation k P L} {ν : Representation k P M}
    (f : G →* P) (i : μ.IntertwiningMap ν) :
    IntertwiningMap (μ.comp f) (ν.comp f) :=
  ⟨i.toLinearMap, fun g => i.isIntertwining' (f g)⟩

lemma vanishes (up : SESUpgrade)
    {d : ValuationOnReps p G} (hd : IsValuationOnReps p G d)
    (hs : SESLaw p G d (· ≤ ·)) (hv : VanishesOnPerm p G d)
    {f : G →* P} (hf : Injective f) :
    d ((AdZero p).comp f) = 0 := by
  have hl : d (line.comp f) = 0 := by
    refine signed hd hv hf line (Module.Basis.singleton Unit k)
      (by decide) (fun g i => ⟨i,?_⟩) (fun h => (h rfl).elim)
    rw [line_apply]
    simpa using sign_pm g
  have hp : d (five.comp f) = 0 := by
    refine signed hd hv hf five (Pi.basisFun k k)
      (by decide) (fun g i => ⟨g • i,?_⟩) (fun h => (h rfl).elim)
    rw [Pi.basisFun_apply, Pi.basisFun_apply]
    rcases sign_pm g with h | h
    · left
      funext t
      rw [five, permute_apply, line_apply, h]
      simp [Pi.single_apply, inv_smul_eq_iff]
    · right
      funext t
      rw [five, permute_apply, line_apply, h]
      simp [Pi.single_apply, inv_smul_eq_iff]
      split <;> simp
  have hs' : SESLaw p G d (· = ·) := up p G d hd hs (fun H => hv H (.inl rfl))
  have h₁ := hs' (restrict f (kerIn (aug line k))) (restrict f (aug line k))
    Subtype.val_injective (LinearMap.exact_subtype_ker_map _) aug_surjective
  have h₂ := hs' (restrict f const) (restrict f heart) const_injective exactHeart heart_surjective
  change d (five.comp f) = d (four.comp f) + d (line.comp f) at h₁
  change d (four.comp f) = d (line.comp f) + d ((AdZero p).comp f) at h₂
  omega

end Sieving.PadicLogarithms

open Sieving

public theorem Interpolate.assemblyStep (up : SESUpgrade) : Interpolate := by
  intro p hp G _ _ d hd hs hv f hf
  constructor
  · intro h
    obtain rfl : p = MixedTate.prime := Subtype.ext h
    exact MixedTate.vanishes hd hv hf
  · intro h
    have casesOdd : p.val = 3 ∨ p.val = 5 := by
      have l := p.prop.two_le
      have n : p.val ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ p.prop)
      omega
    rcases casesOdd with h' | h'
    · obtain rfl : p = Three.prime := Subtype.ext h'
      exact Three.vanishes hd hv hf
    · obtain rfl : p = PadicLogarithms.p := Subtype.ext h'
      exact PadicLogarithms.vanishes up hd (hs h') hv hf

end OAI.NumberTheory.Transcendence.Modularity.Def
