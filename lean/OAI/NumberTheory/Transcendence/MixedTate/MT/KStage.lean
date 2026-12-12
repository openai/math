module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.Stage
public import OAI.NumberTheory.Transcendence.MixedTate.MT.Rise
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Continuity
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Cancellation

/-!
# Numerical bounds, cancellation and continuity for Tate motives
-/

@[expose] public section
noncomputable section

open CategoryTheory Pretriangulated Triangulated Limits MonoidalCategory AlgebraicGeometry NumberField

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open DAgm DAK

variable (k : Type) [Field k]

abbrev daStage : Scene where
  C := DAgm k
  T := Qpos k
  tw := twistFunctor k

namespace KStage

def standard (a : ℕ) :
    (Q k).obj (Tpow k a) ≅ (Qpos k a)⟦2*(a : ℤ)⟧ :=
  (Q k).mapIso (TpowIso k a)

lemma rank (a : ℕ) (i : ℤ) :
    (daStage k).rk a i = Module.rank ℚ (TGroup k i a) :=
  dim_iso (Iso.refl _) (standard k a).symm

def tStandard : (Q k).obj (T k) ≅ (Qpos k 1)⟦(2:ℤ)⟧ :=
  (Q k).mapIso (TpowOneIso k).symm ≪≫ standard k 1

open BraidedCategory

def twistIso :
    tensorLeft ((Q k).obj (T k)) ≅ twistFunctor k ⋙ shiftFunctor _ (2:ℤ) :=
  tensorLeftIsoTensorRight _ ≪≫
    (curriedTensor _).flip.mapIso (tStandard k) ≪≫
    NatIso.ofComponents (fun X => DAgm.tensorShiftRight X (Qpos k 1) 2)
      (fun f => by simpa using! DAgm.tensorShiftRight_naturality 2 f (𝟙 _))

lemma twist_pole (a : ℕ) (i : ℤ) :
    (daStage k).Pole ((twistFunctor k).obj ((Qpos k a)⟦i⟧)) (a+1) i :=
  ⟨((twistFunctor k).commShiftIso i).app _ ≪≫
    (shiftFunctor _ i).mapIso (stepping k a).some⟩

section

variable [CharZero k] [TwistCancel]

lemma ff (a b : ℕ) (i j : ℤ) :
    FFAt (twistFunctor k) ((Qpos k a)⟦i⟧) ((Qpos k b)⟦j⟧) := by
  let n := 2*(b:ℤ)-j
  have h : FFAt (tensorLeft ((Q k).obj (T k))) (((Qpos k a)⟦i⟧)⟦n⟧) ((Q k).obj (Tpow k b)) :=
    TwistCancel.cancel (((allAffine_tate k a).shift i).shift n) b
  have h' := (FFAt.of_ff _ _ _).comp_iff_left.mp (h.natIso (twistIso k))
  exact FFAt.of_shift n ((twistFunctor k).commShiftIso n)
    (h'.iso (Iso.refl _) (standard k b ≪≫ (shiftFunctorAdd' _ j n _ (by dsimp [n];omega)).app _))

lemma negative (a : ℕ) (i : ℤ) : Vanish ((Qpos k (a+1))⟦i⟧) (Qpos k 0) := by
  have p := (twist_pole k a (i-2)).shift 2 (sub_add_cancel i 2)
  let e := (twistIso k).app _ ≪≫ p.some
  intro f
  have h := TwistCancel.negative ((allAffine_tate k a).shift (i-2))
  rw [← cancel_epi e.hom]
  exact h.elim _ _

end

section

variable [FieldFacts]

lemma low [CharZero k] (a : ℕ) (i : ℤ) (h : i < 0 ∨ i = 1 ∧ a ≠ 1) :
    (daStage k).rk a i = 0 := by
  rw [rank, Module.rank_zero_iff_of_free]
  rcases h with h|⟨rfl, h⟩
  · exact FieldFacts.negative k h a
  · exact FieldFacts.one_ne k h

lemma basic [TwistCancel] [CharZero k] : (daStage k).Basic where
  pairs := triangulated_pairs (twistFunctor k)
  tw_pole := twist_pole k
  ff_pole := ff k
  neg_weight := negative k
  k0 := by
    have h : dim (Qpos k 0) (Qpos k 0) ≤ 1 :=
      rank_le_one_iff.mpr ⟨𝟙 _, (FieldFacts.unit k).2⟩
    rw [dim_shift 0] at h
    exact h
  neg_one := low k _ _ (.inl (by decide))

variable [NumberField k] [IsTotallyComplex k]

lemma pair_bound (a b j : ℕ) (hj : 2 ≤ j) (hne : a ≠ b) :
    (daStage k).rk a j + (daStage k).rk b j ≤
      if Even j then 0 else (Fintype.card (InfinitePlace k) : Cardinal) := by
  rw [rank, rank, ← rank_prod']
  obtain ⟨h, le⟩ := FieldFacts.bound k hj
  have h' := (Nat.cast_le (α:=Cardinal)).mpr le
  rw [Module.finrank_eq_rank, apply_ite ((↑) : ℕ → Cardinal), Nat.cast_zero] at h'
  refine le_trans (LinearMap.rank_le_of_surjective
    ((DirectSum.component ℚ _ (TGroup k j) a).prod (DirectSum.component ℚ _ _ b)) ?_) h'
  rintro ⟨x, y⟩
  refine ⟨DirectSum.lof ℚ _ _ a x + DirectSum.lof ℚ _ _ b y, ?_⟩
  rw [LinearMap.prod_apply]
  simp only [Function.prod, map_add, DirectSum.component.of, dite_eq_left True.intro, dite_eq_right hne, dite_eq_right hne.symm, add_zero, zero_add]

lemma upper [TwistCancel] : (daStage k).Upper (Fintype.card (InfinitePlace k)) where
  toBasic := basic k
  low := low k
  even a m h := by
    rcases lt_trichotomy m 0 with hm|rfl|hm
    · exact low k _ _ (.inl (by omega))
    · rw [mul_zero, rank, Module.rank_zero_iff_of_free]
      exact FieldFacts.zero_ne k (by omega)
    · have h := pair_bound k a (a+1) (m.toNat+m.toNat) (by omega) (by omega)
      rw [ite_eq_left ⟨_, rfl⟩, show ((m.toNat+m.toNat : ℕ) : ℤ) = 2*m by omega] at h
      exact le_bot_iff.mp (le_self_add.trans h)
  high m d hm hne := by
    rw [show 2*(m:ℤ)-1 = ((2*m-1:ℕ):ℤ) by omega]
    refine (pair_bound k m d _ (by omega) hne.symm).trans ?_
    split
    · exact zero_le
    · exact le_rfl

end

/-! ## Base change -/

variable {k} {l : Type} [Field l]

lemma carries (u : Sp l ⟶ Sp k) :
    Scene.Carries (daStage k) (daStage l) (baseChange u) where
  pairs := triangulated_pairs _
  pole _ a i p :=
    ⟨(baseChange u).mapIso p.some ≪≫ ((baseChange u).commShiftIso i).app (Qpos k a) ≪≫
      (shiftFunctor _ i).mapIso (baseChanged u (bcTate u a))⟩

def twistBase (u : Sp l ⟶ Sp k) :
    twistFunctor k ⋙ baseChange u ≅ baseChange u ⋙ twistFunctor l :=
  (Functor.Monoidal.commTensorRight _ (Qpos k 1)).symm ≪≫
    Functor.isoWhiskerLeft _ ((curriedTensor _).flip.mapIso (baseChanged u (bcTate u 1)))

lemma base_isMT (u : Sp l ⟶ Sp k) {M} (h : DAgm.IsMT M) :
    DAgm.IsMT ((baseChange u).obj M) :=
  isMT_iff.mpr ((carries u).heart (isMT_iff.mp h))

/-! ## Spreading from finite stages -/

open InfinitePlace

lemma complex_of_sq (a : k) (h : a^2 = -1) : IsTotallyComplex k where
  isComplex v := not_isReal_iff_isComplex.mp fun hv => by
    have t := congrArg (v.embedding_of_isReal hv) h
    rw [map_pow, map_neg, map_one] at t
    exact (not_le_of_gt (by norm_num : (-1:ℝ)<0)) (t ▸ sq_nonneg _)

variable [CharZero k]

structure Little (k : Type) [Field k] [CharZero k] where
  K : IntermediateField ℚ k
  [num : NumberField K]
  [imag : IsTotallyComplex K]

attribute [instance] Little.num Little.imag

abbrev emb (j : Little k) : j.K →+* k := j.K.val.toRingHom

abbrev finiteSupply (k : Type) [Field k] [CharZero k] : Scene.Family (daStage k) (Little k) where
  src j := daStage j.K
  F j := baseChange (Sp.map (emb j))

def bridge {i j : Little k} (h : i.K ≤ j.K) : (finiteSupply k).Bridge i j where
  G := baseChange (Sp.map (IntermediateField.inclusion h).toRingHom)
  carries := carries _
  e := (baseChangeCompIso _ _ _ (by rw [← Sp.map_comp]; rfl)).symm

lemma cover [Algebra.IsAlgebraic ℚ k] (r : ∃ a : k, a^2 = -1) (x : k) :
    ∃ j : Little k, x ∈ Set.range (emb j) := by
  obtain ⟨a, h⟩ := r
  let K := IntermediateField.adjoin ℚ ({x, a} : Set k)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
  have : NumberField K := {}
  have : IsTotallyComplex K := complex_of_sq
    (⟨a, IntermediateField.subset_adjoin _ _ (by simp)⟩ : K) (Subtype.ext h)
  exact ⟨⟨K⟩, ⟨x, IntermediateField.subset_adjoin _ _ (by simp)⟩, rfl⟩

lemma directed (i j : Little k) : ∃ t : Little k, i.K ≤ t.K ∧ j.K ≤ t.K := by
  let K := i.K ⊔ j.K
  have : NumberField K := {}
  let : Algebra i.K K := (IntermediateField.inclusion le_sup_left).toRingHom.toAlgebra
  have := isTotallyComplex_of_algebra i.K K
  exact ⟨⟨K⟩, le_sup_left, le_sup_right⟩

lemma directed_emb : Directed (· ⊆ ·) (fun i : Little k => Set.range (emb i)) := by
  have m {i j : Little k} (h : i.K ≤ j.K) : Set.range (emb i) ⊆ Set.range (emb j) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨IntermediateField.inclusion h x, rfl⟩
  intro i j
  obtain ⟨t, a, b⟩ := directed i j
  exact ⟨t, m a, m b⟩

lemma complete [TwistCancel] [FieldFacts] [Continuity]
    [Algebra.IsAlgebraic ℚ k] (r : ∃ a : k, a^2 = -1)
    (h : ∀ j : Little k, Range j.K) :
    (finiteSupply k).Complete := by
  have : Nonempty (Little k) := ⟨(cover r 0).choose⟩
  refine ⟨this, ?_, basic k, fun j => basic j.K, h, fun j => carries (Sp.map (emb j)),
    fun j i => ⟨(baseChange (Sp.map (emb j))).commShiftIso i⟩,
    fun j => ⟨twistBase (Sp.map (emb j))⟩, ?_⟩
  · intro i j
    obtain ⟨t, a, b⟩ := directed i j
    exact ⟨t, ⟨bridge a⟩, ⟨bridge b⟩⟩
  · intro i b
    refine ⟨_, _, (daStage k).pole 0 i, ⟨standard k b⟩, fun f => ?_⟩
    obtain ⟨j, q⟩ := Continuity.lift (fun j : Little k => j.K) emb directed_emb (cover r) i b f
    let u := Sp.map (emb j)
    let src : (baseChange u).obj ((Qpos j.K 0)⟦i⟧) ≅ (Qpos k 0)⟦i⟧ :=
      ((baseChange u).commShiftIso i).app _ ≪≫ (shiftFunctor _ i).mapIso (baseChanged u (bcTate u 0))
    let tgt := baseChanged u (bcTpow u b)
    obtain ⟨g, hg⟩ := q src tgt
    exact ⟨j, _, _, (daStage j.K).pole 0 i, ⟨standard j.K b⟩, g, by rw [hg]; exact Copy.iso _ src tgt⟩

end KStage
end OAI.NumberTheory.Transcendence.MixedTate.MT
