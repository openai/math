module

public import OAI.NumberTheory.Transcendence.MumfordTate.Residual.Spec
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ConclusionDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.E.GeoDefs
import OAI.NumberTheory.Transcendence.MumfordTate.Residual.Transfer
import OAI.NumberTheory.Transcendence.Groups.Affine.Basic
import OAI.NumberTheory.Transcendence.Torsion.Lattice

/-!
# Residual orbits from comparison and residual interpolation

Assembly step from the comparison and theorem E.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.Residual

open Groups Matrix MvPolynomial Filter

/-! ## Counting with separation witnesses -/

variable {α : Type}

private def Many (d : ℕ) (s : Set α) : Prop :=
  ∃ f : Fin d → α, Function.Injective f ∧ ∀ i, f i ∈ s

private lemma many_iff {d : ℕ} {s : Set α} (hs : s.Finite) :
    Many d s ↔ d ≤ s.ncard := by
  let := hs.fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [show (d ≤ _) = (Fintype.card (Fin d) ≤ Fintype.card s) by rw [Fintype.card_fin],
    ← Function.Embedding.nonempty_iff_card_le]
  constructor
  · rintro ⟨f,hi,h⟩
    exact ⟨⟨fun i => ⟨_, h i⟩, fun _ _ e => hi (congrArg Subtype.val e)⟩⟩
  · rintro ⟨f⟩
    exact ⟨_, Subtype.val_injective.comp f.injective, fun i => (f i).property⟩

private lemma finite_iff (s : Set α) : s.Finite ↔ ∃ d, ¬ Many d s := by
  refine ⟨fun hs => ⟨s.ncard + 1, by rw [many_iff hs]; exact Nat.not_succ_le_self _⟩, ?_⟩
  rintro ⟨d, hd⟩; by_contra h
  let f := Set.Infinite.natEmbedding s h
  exact hd ⟨_, Subtype.val_injective.comp (f.injective.comp Fin.val_injective),
    fun i => (f i.val).property⟩

private lemma law_of_many {h : Prop} {s : Set α} {sizes : Nat.Primes → ℕ}
    (hh : h ↔ s.Finite)
    (hsize : ∀ d, ∀ᶠ p in cofinite, Many d s ↔ d ≤ sizes p) :
    Law h s sizes where
  finite := hh.mp
  exact h' := by
    filter_upwards [hsize s.ncard, hsize (s.ncard+1)] with p h₁ h₂
    rw [many_iff (hh.mp h')] at h₁ h₂
    exact le_antisymm (le_of_not_gt (fun he => Nat.not_succ_le_self _ (h₂.mpr he))) (h₁.mp le_rfl)
  growth hn := by
    rw [hh, finite_iff] at hn; push Not at hn
    refine tendsto_atTop.2 fun d => ?_
    filter_upwards [hsize d] with p hp
    exact hp.mp (hn d)

/-! ## The test family -/

variable {n : Type} [DecidableEq n] [Fintype n] {k : Type} [Field k]

/-- A family of polynomials, indexed by a witness type, detecting difference
of labels of two elements of GL. -/
private abbrev Probe (ι n : Type) :=
  (d : ℕ) → Fin d → Fin d → ι → Test (Fin d) n

variable {ι : Type}

private def Detects (q : Probe ι n) (label : GL n k → α) : Prop :=
  ∀ (d : ℕ) (g : Fin d → GL n k) (i j : Fin d),
    label (g i) ≠ label (g j) ↔ ∃ a, (q d i j a).val g ≠ 0

private abbrev Edges (d : ℕ) := { e : Fin d × Fin d // e.1 ≠ e.2 }

private def separate (q : Probe ι n) (d : ℕ) (a : Edges d → ι) : Test (Fin d) n :=
  ∏ e, q d e.val.1 e.val.2 (a e)

private theorem separate_ne {q : Probe ι n} {d : ℕ} {a : Edges d → ι}
    {g : Fin d → GL n k} :
    (separate q d a).val g ≠ 0 ↔ ∀ e, (q d e.val.1 e.val.2 (a e)).val g ≠ 0 := by
  unfold Test.val
  rw [separate, map_prod, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, forall_true_left]

private theorem Detects.count {q : Probe ι n} {label : GL n k → α}
    (hq : Detects q label) (d : ℕ) (s : Set (GL n k)) :
    Many d (label '' s) ↔ ∃ a, (separate q d a).Hit s := by
  constructor
  · rintro ⟨f, hin, hf⟩
    choose g hg he using hf
    choose a ha using fun e : Edges d =>
      (hq d g e.val.1 e.val.2).mp (by rw [he, he]; exact hin.ne e.property)
    exact ⟨a, g, hg, separate_ne.mpr ha⟩
  · rintro ⟨a, g, hg, h⟩
    refine ⟨fun i => label (g i), fun i j he => ?_, fun i => ⟨_, hg i, rfl⟩⟩
    by_contra hn
    exact (hq d g i j).mpr ⟨_, separate_ne.mp h ⟨(i,j), hn⟩⟩ he

private theorem Detects.finite_closure {q : Probe ι n} {label : GL n ℂ → α}
    (hq : Detects q label) (s : Set (GL n ℂ)) :
    (label '' zClosure s).Finite ↔ (label '' s).Finite := by
  simp only [finite_iff, hq.count, hit_closure]

variable {K : IntermediateField ℚ ℂ} [NumberField K] {X : Sys K n}
    {ρ : GK K →* GL n ZHat}

private theorem pi_eq (hc : X.ComparisonResults)
    (hex : ∀ p g, X.rho p g = realize ρ p g) :
    E.piGroup ρ = X.group := by
  apply le_antisymm
  · refine zSubgroupClosureOver_minimal ?_ X.zClosed_group X.definedOver_group
    refine Set.iUnion_subset fun p _ hg => ?_
    obtain ⟨g,rfl⟩ := hg
    rw [← hex]
    exact X.rho_mem_group _ _
  · let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    rw [← hc.etGroup_eq p]
    exact zSubgroupClosure_minimal (Set.range_subset_iff.mpr fun g =>
      hex p g ▸ E.realize_mem_piGroup ρ p g) (E.piGroup_closed ρ)

private theorem law {β : Nat.Primes → Type} {h : Prop}
    (hc : X.ComparisonResults) (he : E.Conclusion ρ)
    (hex : ∀ p g, X.rho p g = realize ρ p g)
    (label : GL n ℂ → α)
    (res : (p : Nat.Primes) → GL n (ZMod p.val) → β p)
    (q : Probe ι n)
    (hq : Detects q label)
    (hm : ∀ᶠ p in cofinite, Detects q (res p))
    (hh : ∀ p, h ↔ (Set.range fun g => label (X.rho p g)).Finite) :
    Law h (Set.range fun g : X.group => label g.val)
      (fun p => (Set.range fun g => res p (E.residualRep ρ p _ g)).ncard) := by
  have orbit :
      (Set.range fun g : X.group => label g.val) = label '' (X.group : Set _) :=
    Set.ext fun _ => ⟨by rintro ⟨g,rfl⟩; exact ⟨_,g.property,rfl⟩,
      by rintro ⟨g,hg,rfl⟩; exact ⟨⟨g,hg⟩, rfl⟩⟩
  rw [orbit]
  refine law_of_many ?_ ?_
  · let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    rw [hh p, ← hc.components.monodromy_closure p, hq.finite_closure,
      ← Set.range_comp]
    rfl
  · intro d
    rw [← pi_eq hc hex]
    have hs (p : Nat.Primes) :
        d ≤ (Set.range fun g => res p (E.residualRep ρ p _ g)).ncard ↔
        Many d (res p '' Set.range (E.residualRep ρ p _)) := by
      rw [many_iff ((Set.toFinite _).image (res p)), ← Set.range_comp]
      rfl
    by_cases hy : ∃ a, (separate q d a).Hit (E.piGroup ρ : Set (GL n ℂ))
    · obtain ⟨a,ha⟩ := hy
      filter_upwards [hm, eventually_hit_residual he ha] with p hp ha'
      rw [hs p, hp.count, hq.count]
      exact iff_of_true ⟨_,ha⟩ ⟨_,ha'⟩
    · filter_upwards [hm] with p hp
      rw [hs p, hp.count, hq.count]
      exact iff_of_false hy (fun ⟨a,h⟩ => hy ⟨a, hit_of_residual h⟩)

/-! ## Vector orbit -/

variable {d : ℕ}

private def posMat (i : Fin d) : Matrix n n (Test (Fin d) n) :=
  Matrix.of fun a b => MvPolynomial.X (i,false,a,b)

private def negMat (i : Fin d) : Matrix n n (Test (Fin d) n) :=
  Matrix.of fun a b => MvPolynomial.X (i,true,a,b)

private def plug (g : Fin d → GL n k) : Test (Fin d) n →+* k :=
  eval₂Hom (Int.castRingHom _) fun a => glEntries (g a.1) a.2

private lemma posPlug (g : Fin d → GL n k) (i) :
    (posMat i).map (plug g) = (g i).val := by
  ext; simp [posMat, plug]

private lemma negPlug (g : Fin d → GL n k) (i) :
    (negMat i).map (plug g) = ((g i)⁻¹).val := by
  ext; simp [negMat, plug]

private def vecProbe (x : n → ℤ) : Probe n n :=
  fun _ i j a => (posMat i *ᵥ (Int.cast ∘ x)) a - (posMat j *ᵥ (Int.cast ∘ x)) a

private theorem detects_vec {v : n → ℚ} {b : ℕ} (hb : 0 < b)
    {x : n → ℤ} (hx : Int.cast ∘ x = b • v) (hk : (b : k) ≠ 0) :
    Detects (vecProbe x) (fun g : GL n k => g.val *ᵥ (Rat.cast ∘ v)) := by
  intro d g i j
  have hcast : plug g ∘ (Int.cast ∘ x) = (b : k) • (Rat.cast ∘ v) := by
    funext a
    have hv : v a = Rat.divInt (x a) b := by
      rw [Rat.divInt_eq_div, Int.cast_natCast]
      refine (eq_div_iff (Nat.cast_ne_zero.mpr hb.ne')).mpr ?_
      simpa [nsmul_eq_mul, mul_comm] using congrFun hx.symm a
    change plug g (x a) = b * (v a : k)
    rw [_root_.map_intCast, hv, Rat.cast_divInt_of_ne_zero _ (by rwa [Int.cast_natCast]),
      Int.cast_natCast, mul_div_cancel₀ _ hk]
  rw [← not_forall, Ne, funext_iff]
  refine not_congr (forall_congr' fun a => ?_)
  rw [show (vecProbe x d i j a).val g = plug g ((posMat i *ᵥ (Int.cast ∘ x)) a -
       (posMat j *ᵥ (Int.cast ∘ x)) a) from rfl,
    map_sub, sub_eq_zero, RingHom.map_mulVec, RingHom.map_mulVec, hcast, posPlug, posPlug,
    mulVec_smul, mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_right_inj hk]

/-! ## Subspace orbit -/

private def constMat (W : Summand n) (k : Type) [CommRing k] :=
  W.proj.map (Int.castRingHom k)

private def edgeMat (W : Summand n) (i j : Fin d) : Matrix n n (Test (Fin d) n) :=
  (1 - constMat W _) * (negMat i * (posMat j * constMat W _))

private def subProbe (W : Summand n) : Probe (Bool × n × n) n :=
  fun _ i j e => match e with
  | (false,a,b) => edgeMat W i j a b
  | (true,a,b) => edgeMat W j i a b

private def subLabel (W : Summand n) (g : GL n k) :=
  (W.over k).map g.val.mulVecLin

private lemma label_eqn (W : Summand n) (g : GL n k) (x : n → k) :
    x ∈ subLabel W g ↔
      (1 - constMat W k) *ᵥ ((g⁻¹).val *ᵥ x) = 0 := by
  rw [sub_mulVec, one_mulVec, sub_eq_zero, eq_comm]
  rw [constMat, ← W.mem_over_proj]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [mulVecLin_apply, mulVec_mulVec, Units.inv_mul, one_mulVec]
  · intro h
    exact ⟨_, h, by rw [mulVecLin_apply, mulVec_mulVec, Units.mul_inv, one_mulVec]⟩

private lemma label_gen (W : Summand n) (g : GL n k) (x : n → k) :
    x ∈ subLabel W g ↔ ∃ y, g.val *ᵥ (constMat W k *ᵥ y) = x := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [SetLike.mem_coe, W.mem_over_proj] at hy
    exact ⟨y, by rw [constMat, hy]; rfl⟩
  · rintro ⟨y,rfl⟩
    refine ⟨constMat W k *ᵥ y, ?_, rfl⟩
    rw [SetLike.mem_coe, W.mem_over_proj, constMat, mulVec_mulVec, ← Matrix.map_mul, W.proj_proj]

private lemma label_le (W : Summand n) (g : Fin d → GL n k) (i j) :
    subLabel W (g j) ≤ subLabel W (g i) ↔
      ∀ a b, (edgeMat W i j a b).val g = 0 := by
  change _ ↔ ∀ a b, ((edgeMat W i j).map (plug g)) a b = (0 : Matrix n n k) a b
  have c : (constMat W _).map (plug g) = constMat W k := by ext; simp [constMat]
  rw [Matrix.ext_iff, edgeMat, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
    negPlug, posPlug, Matrix.map_sub, Matrix.map_one _ (map_zero _) (_root_.map_one _),
    c, Matrix.ext_iff_mulVec]
  · simp only [zero_mulVec, ← mulVec_mulVec, ← label_eqn]
    refine ⟨fun h x => h ((label_gen ..).mpr ⟨x,rfl⟩), fun h x hx => ?_⟩
    obtain ⟨y,rfl⟩ := (label_gen ..).mp hx
    exact h y
  · exact map_sub _

private theorem detects_sub (W : Summand n) :
    Detects (subProbe W) (subLabel W (k := k)) := by
  intro d g i j
  rw [← not_forall, Ne, le_antisymm_iff, label_le, label_le]
  apply not_congr
  constructor
  · rintro ⟨hji,hij⟩ (⟨_|_,a,b⟩)
    · exact hij a b
    · exact hji a b
  · exact fun h => ⟨fun a b => h (true,a,b), fun a b => h (false,a,b)⟩

private lemma extend_eq (W : Summand n) :
    extension (W.over ℚ) = W.over ℂ :=
  (W.over_eq_span_map (algebraMap ℚ ℂ)).symm

private lemma reduce_eq (W : Summand n) :
    reduce (W.over ℚ) = (fun p : Nat.Primes => W.over (ZMod p.val)) := by
  have H : {v : n → ℤ | Int.cast ∘ v ∈ W.over ℚ} = (W.over ℤ : Set _) :=
    Set.ext (W.map_mem_over_iff (Int.castRingHom ℚ) Int.cast_injective)
  funext p; rw [reduce, H]
  exact (W.over_eq_span_map (Int.castRingHom (ZMod p.val))).symm

private lemma definedOver (W : Summand n) :
    DefinedOver ℚ (W.over ℂ : Set (n → ℂ)) := fun σ _ _ hx => W.map_mem_over σ.toRingHom hx

/-! ## Conclusion -/

private theorem dichotomy {M : MHS n} (hM : X.HasMHS RI.hod M)
    (hc : X.ComparisonResults) (he : E.Conclusion ρ)
    (hex : ∀ p g, X.rho p g = realize ρ p g) :
    Dichotomy X M ρ where
  subspace V := by
    obtain ⟨W,rfl⟩ := Summand.exists_over V
    rw [extend_eq, reduce_eq]
    exact law hc he hex (subLabel W) (fun _ => subLabel W)
      (subProbe W) (detects_sub W) (Eventually.of_forall fun _ => detects_sub W)
      ((hc.subspaces hM _).finite_orbit (definedOver W))
  vector v := by
    obtain ⟨b,hb,x,hx⟩ := rat_vec_multiple v
    have hr : IsRationalPoint ℚ (Rat.cast ∘ v : n → ℂ) :=
      fun σ _ => funext fun _ => map_ratCast σ _
    refine law hc he hex (fun g => g.val *ᵥ (Rat.cast ∘ v))
      (fun _ g => g.val *ᵥ (Rat.cast ∘ v))
      (vecProbe x) (detects_vec hb hx (Nat.cast_ne_zero.mpr hb.ne')) ?_
      ((hc.vectors hM _).finite_orbit hr)
    filter_upwards [primes_gt b] with p hp
    apply detects_vec hb hx
    rw [Ne, CharP.cast_eq_zero_iff _ p.val]
    exact fun h => hp.not_ge (Nat.le_of_dvd hb h)

/-- Residual orbits theorem in a full geometric class. -/
public theorem ofComparison {geo : GeoPred}
    (hc : AllSys geo (fun _ _ _ _ _ X => X.ComparisonResults))
    (he : E.GeometricTheorem geo) :
    Result geo := by
  intro K hK n _ _ X hX M hM ρ hex
  exact dichotomy hM (hc X hX)
    (he.conclusion (E.et X) (E.etGeo_et hX) ρ hex) hex

end OAI.NumberTheory.Transcendence.MumfordTate.Residual
