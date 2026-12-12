module

import Mathlib.Algebra.Algebra.Hom.Rat
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Etale
public import OAI.NumberTheory.Transcendence.Groups.BotTwist
public import OAI.NumberTheory.Transcendence.Groups.RSys.Rep
public import OAI.NumberTheory.Transcendence.MumfordTate.Companions.Defs
public import OAI.NumberTheory.Transcendence.MumfordTate.G.EtStable
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification
import OAI.NumberTheory.Transcendence.Fields.Automorphism
public import OAI.NumberTheory.Transcendence.Groups.Affine.Descent

/-!
# Stage tags and density

With arithmetic comparison we verify `ProAdequacy`, `RationalAdequacy`,
and give lemmas for presentations and realization. For pro-group
projections we show our `Projection` condition via tags equivalent
to `GeneratedBy`, giving the same maps as `RSys.GeneratedBy.proj`.

We use G with local algebraic closures identified with ℂ, allowing
all such identifications. Though one cannot expect the resulting
geometric points to agree with points obtained using other embeddings
(such as the fixed ones used in the original systems), they agree up
to field automorphism for any finite amount of data. This suffices for
all Zariski closed conditions, as well as for Zariski density here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Companions

open Matrix Groups
open Function (Injective Surjective Bijective)

variable {K k : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

open Arith.Local

private lemma extend_std (p : Nat.Primes) :
    ∃ s : PadicAlgCl p →+* ℂ, ∀ x : ℚ_[p], s (algebraMap _ _ x) = stdEmb p x := by
  let := (stdEmb p).toAlgebra
  let s : PadicAlgCl p →ₐ[ℚ_[p]] ℂ := IsAlgClosed.lift
  exact ⟨s.toRingHom, s.commutes⟩

section Supply

open Cardinal

lemma idn_nonempty (p : Nat.Primes) : Nonempty (Idn p) := by
  obtain ⟨s, -⟩ := extend_std p
  have e : #(PadicAlgCl p) = #ℂ :=
    le_antisymm (mk_le_of_injective s.injective)
      ((mk_complex.le.trans (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p])).trans
        (mk_le_of_injective (algebraMap _ _).injective))
  apply IsAlgClosed.ringEquiv_of_equiv_of_charZero
  · rw [e, mk_complex]; exact aleph0_lt_continuum
  · exact Cardinal.eq.mp e

lemma idnSupply : IdnSupply := by
  intro p k hk l
  have : Algebra.IsAlgebraic ℚ k := by
    exact ⟨fun x => IntermediateField.isAlgebraic_iff.mpr (mem_algebraicClosure_iff.mp (hk x.property))⟩
  obtain ⟨j⟩ := idn_nonempty p
  obtain ⟨σ, e⟩ := Fields.exists_extend (j.toRingHom.comp l).toRatAlgHom
    (.inl ((trdeg_eq_zero_iff.mpr this).trans_lt aleph0_pos))
  refine ⟨j.trans σ.symm.toRingEquiv, ?_⟩
  ext x
  change j.symm (σ (x : ℂ)) = l x
  rw [e]
  exact j.symm_apply_apply _

end Supply

open Filter

variable {p : Nat.Primes} {X : Sys K n}

lemma exists_filter (j : Idn p) :
    ∃ l : Filter GalC, l.NeBot ∧
      (∀ x, ∃ y, ∀ᶠ σ in l, σ x = y) ∧
      ∀ x, ∀ᶠ σ in l, σ (j.emb x) = stdEmb p x := by
  obtain ⟨s, hs⟩ := extend_std p
  let f := (s.comp j.symm.toRingHom).toRatAlgHom
  choose σ hσ using fun t : Finset ℂ => Fields.exists_auto_eqOn f t.finite_toSet
  classical
  let l : Filter GalC := atTop.map (fun t => (σ t).toRingEquiv)
  have h (x : ℂ) : ∀ᶠ τ in l, τ x = f x :=
    eventually_map.mpr <| (eventually_ge_atTop {x}).mono
      (fun t ht => hσ t (ht (Finset.mem_singleton_self x)))
  refine ⟨l, map_neBot, fun x => ⟨_, h x⟩, fun x => (h _).mono fun τ hτ => hτ.trans ?_⟩
  change s (j.symm (j _)) = _
  rw [j.symm_apply_apply, hs]

/-- Filter of automorphisms matching a change in coefficient
embedding on more and more elements. -/
def Idn.toStd (j : Idn p) : Filter GalC := (exists_filter j).choose

instance (j : Idn p) : j.toStd.NeBot := (exists_filter j).choose_spec.1

lemma Idn.toStd_converges (j : Idn p) (x : ℂ) :
    ∃ y, ∀ᶠ σ in j.toStd, σ x = y := (exists_filter j).choose_spec.2.1 x

lemma Idn.toStd_emb (j : Idn p) (x) :
    ∀ᶠ σ in j.toStd, σ (j.emb x) = stdEmb p x :=
  (exists_filter j).choose_spec.2.2 x

lemma Idn.toStd_realize (j : Idn p) (h : X.Etale) (g) :
    ∀ᶠ σ in j.toStd, twist σ ((tags X).realize j g) = X.rho p g := by
  rw [← h.map_rhoAdic]
  have : ∀ᶠ σ in j.toStd, ∀ i k,
      σ (j.emb ((X.rhoAdic p g).val i k)) = stdEmb p ((X.rhoAdic p g).val i k) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => j.toStd_emb _
  filter_upwards [this] with σ hσ
  ext
  exact hσ _ _

lemma realize_mem (h : X.Etale) (j : Idn p) (g) : (tags X).realize j g ∈ X.group := by
  obtain ⟨σ, hσ⟩ := (j.toStd_realize h g).exists
  refine (X.definedOver_group.twist_mem_iff (.rat σ)).mp ?_
  rw [hσ]
  exact X.rho_mem_group _ _

lemma tagPt_eq (h : X.Etale) (i) : (tagPt X i).val = tags X i := by
  have hi : tags X i ∈ X.group := by
    cases i with
    | hod z => exact X.T_mem_group _
    | gal j g => exact realize_mem h j g
  rw [tagPt, dite_eq_left hi]

lemma group_subset (hx : X.ArithmeticComparison) (j : Idn p)
    {s : Set (GL n ℂ)} (hs : ZClosed s) (h : ∀ g, (tags X).realize j g ∈ s) :
    (X.group : Set (GL n ℂ)) ⊆ s := by
  obtain ⟨a, ha⟩ := hs.exists_finite_params (definedOver_complex s)
  choose y hy using j.toStd_converges
  have key : ∀ᶠ σ in j.toStd, ∀ x : (a : Set ℂ), σ (x : ℂ) = y x :=
    eventually_all.mpr fun _ => hy _
  obtain ⟨σ, hσ⟩ := key.exists
  have ht : (X.group : Set (GL n ℂ)) ⊆ twist σ '' s := by
    rw [← hx.etGroup_eq p]
    refine hx.etale.etGroup_subset (hs.image_twist _) (fun g => ?_)
    obtain ⟨τ, hτ, e⟩ := (key.and (j.toStd_realize hx.etale g)).exists
    refine ⟨_, ha (τ.trans σ.symm) ?_ (h g), ?_⟩
    · intro x hx
      have ex : τ x = σ x := (hτ ⟨x, hx⟩).trans (hσ ⟨x, hx⟩).symm
      change σ.symm (τ x) = x
      rw [ex, σ.symm_apply_apply]
    rw [twist_trans, e, twist_twist_symm]
  intro x hx
  obtain ⟨z, hz, ez⟩ := ht ((X.definedOver_group.twist_mem_iff (.rat σ)).mpr hx)
  exact (twist_injective σ ez) ▸ hz

lemma zClosure_realize (hx : X.ArithmeticComparison) (j : Idn p) :
    zClosure (Set.range ((tags X).realize j)) = X.group :=
  Set.Subset.antisymm
    (zClosure_minimal (Set.range_subset_iff.mpr (realize_mem hx.etale j)) X.zClosed_group)
    (group_subset hx j zClosed_zClosure (fun g => subset_zClosure (Set.mem_range_self g)))

lemma tagPt_gal_eq (h : X.Etale) (j : Idn p) (g) :
    (tagPt X (.gal j g)).val = (tags X).realize j g := tagPt_eq h _

lemma dense_gal (hx : X.ArithmeticComparison) (j : Idn p)
    {P : X.group → Prop} (hc : ZClosed {x | P x})
    (h : ∀ g, P (tagPt X (.gal j g))) (x) : P x := by
  let s := Set.range (fun g => tagPt X (.gal j g))
  have e : Subtype.val '' s = Set.range ((tags X).realize j) := by
    simp [s, ← Set.range_comp, Function.comp_def, tagPt_gal_eq hx.etale]
  have hx' : x ∈ zClosure s := by
    erw [zClosure_subtype, e, zClosure_realize hx]
    exact x.property
  exact zClosure_minimal (Set.range_subset_iff.mpr h) hc hx'

lemma dense (hx : X.ArithmeticComparison)
    {P : X.group → Prop} (hc : ZClosed {x | P x})
    (h : ∀ i, P (tagPt X i)) (x) : P x := by
  obtain ⟨j⟩ := idn_nonempty ⟨2, Nat.prime_two⟩
  exact dense_gal hx j hc (fun _ => h _) x

section Sys

variable {Y : Sys K m}

lemma tags_unit : tags (RSys.unit K (RI K)) = (fun _ => 1) := by
  funext i
  cases i with
  | hod => rfl
  | gal => rw [tags, RSys.unit_rhoAdic, map_one]

lemma tags_sum (hx : X.Etale) (hy : Y.Etale) :
    tags (X.sum Y) = (tags X).sum (tags Y) := by
  funext i
  cases i with
  | hod => rfl
  | gal => rw [Fam.sum, tags, tags, tags, hx.sum_rhoAdic hy, map_glSum]

lemma tags_tens (hx : X.Etale) (hy : Y.Etale) :
    tags (X.tens Y) = (tags X).tens (tags Y) := by
  funext i
  cases i with
  | hod => rfl
  | gal => rw [Fam.tens, tags, tags, tags, hx.tens_rhoAdic hy, map_glTens]

lemma tags_dual (hx : X.Etale) :
    tags X.dual = (tags X).dual := by
  funext i
  cases i with
  | hod => rfl
  | gal => rw [Fam.dual, tags, tags, hx.dual_rhoAdic, map_glDual]

private lemma realize_comm (hx : X.Etale) (hy : Y.Etale)
    {f : Matrix m n ℂ} (hf : IsRationalPoint ℚ f) (j : Idn p) (g) :
    f * ((tags X).realize j g).val = ((tags Y).realize j g).val * f ↔
    f * (X.rho p g).val = (Y.rho p g).val * f := by
  obtain ⟨σ, e, e'⟩ := ((j.toStd_realize hx g).and (j.toStd_realize hy g)).exists
  rw [← twist_inj σ, twist_matrix_mul, twist_matrix_mul, hf σ (.rat σ), ← e, ← e']
  rfl

lemma tags_isHom (hx : X.Etale) (hy : Y.Etale)
    {f : Matrix m n ℂ} (hf : X.IsHom Y f) : (tags X).IsHom ⊥ (tags Y) f := by
  refine ⟨isRationalPoint_bot.mpr hf.rat, ?_⟩
  intro i
  cases i
  · exact hf.comm _
  · exact (realize_comm hx hy hf.rat _ _).mpr (hf.comm _)

lemma tags_isHom_iff (hx : X.Etale) (hy : Y.Etale) (h : (X.sum Y).ArithmeticComparison)
    (f : Matrix m n ℂ) : (tags X).IsHom ⊥ (tags Y) f ↔ X.IsHom Y f := by
  refine ⟨fun hf => ?_, tags_isHom hx hy⟩
  obtain ⟨j⟩ := idn_nonempty ⟨2, Nat.prime_two⟩
  have hr := isRationalPoint_bot.mp hf.rat
  exact (h.isHom_iff_et _).mpr
    ⟨hr, fun g => (realize_comm hx hy hr j g).mp (hf.inter _)⟩

lemma projection_proj (hx : X.Etale) (hy : Y.Etale)
    (h : Y.GeneratedBy X) : Projection X Y h.proj := by
  refine ⟨h.regular_proj, h.rationalOn_proj, ?_⟩
  intro i
  cases i with
  | hod z =>
    have e : tagPt X (.hod z) = ⟨X.T (.hod z), X.T_mem_group _⟩ :=
      Subtype.ext (tagPt_eq hx _)
    rw [e, h.proj_T]
    exact Subtype.ext (tagPt_eq hy (.hod z)).symm
  | @gal p j g =>
    obtain ⟨σ, e, e'⟩ := ((j.toStd_realize hx g).and (j.toStd_realize hy g)).exists
    rw [← tagPt_gal_eq hx] at e
    rw [← tagPt_gal_eq hy] at e'
    refine Subtype.ext (twist_injective σ (((h.rationalOn_proj.twist_eq (.rat σ)
      (x' := ⟨X.T (.et p g), X.T_mem_group _⟩) e).trans ?_).trans e'.symm))
    exact congrArg Subtype.val (h.proj_T _)

lemma code_rep (hx : X.Etale) (hy : Y.Etale) (h : Y.GeneratedBy X) :
    code X h.rep = tags Y := by
  funext i
  change (h.proj _).val = _
  rw [(projection_proj hx hy h).map, tagPt_eq hy]

lemma presents_tags (hx : X.Etale) (k : IntermediateField ℚ ℂ) :
    Presents k X (tags X) X.group.subtype :=
  ⟨regular_subgroup_subtype _, fun _ _ _ _ _ => rfl, funext (tagPt_eq hx)⟩

variable {l : Type} [DecidableEq l] [Fintype l]

lemma Projection.id (X : Sys K n) : Projection X X (.id _) :=
  ⟨regular_id, fun _ _ _ _ _ => rfl, fun _ => rfl⟩

lemma Projection.comp {Z : Sys K l} {f : X.group →* Y.group} {g : Y.group →* Z.group}
    (hg : Projection Y Z g) (hf : Projection X Y f) :
    Projection X Z (g.comp f) :=
  ⟨hg.reg.monoidHom_comp hf.reg, hg.rat.comp (f := f) hf.rat, fun i => by
    rw [MonoidHom.comp_apply, hf.map, hg.map]⟩

lemma Presents.pull {U : Fam (Tag K) l} {f : Y.group →* GL l ℂ} {q}
    (hf : Presents k Y U f) (hq : Projection X Y q) :
    Presents k X U (f.comp q) :=
  ⟨hf.reg.monoidHom_comp hq.reg, hf.rat.comp (f := q) (hq.rat.of_rat k), by
    rw [← hf.eq]
    funext i; rw [code, MonoidHom.comp_apply, hq.map]; rfl⟩

lemma Projection.unique (hx : X.ArithmeticComparison)
    {f g : X.group →* Y.group} (hf : Projection X Y f) (hg : Projection X Y g) :
    f = g :=
  MonoidHom.ext (dense hx (hf.reg.zClosed_eq hg.reg)
    (fun i => (hf.map i).trans (hg.map i).symm))

lemma code_inj (hx : X.ArithmeticComparison)
    {f g : X.group →* GL m ℂ} (hf : Regular f) (hg : Regular g) :
    code X f = code X g → f = g :=
  fun h => MonoidHom.ext (dense hx (hf.zClosed_eq hg) (congrFun h))

end Sys

/-! ## Context -/

/-- Input from G, independent of generators. -/
structure Context (geo : Pred K) : Prop where
  closed : geo.TensorClosed
  arith {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}
    (hx : geo X) : X.ArithmeticComparison

variable {geo : Pred K} {Y : Sys K m}

lemma Context.et (ctx : Context geo) (hx : geo X) : X.Etale := (ctx.arith hx).etale

lemma Context.morphism (ctx : Context geo) (hx : geo X) (hy : geo Y)
    (f : Matrix m n ℂ) :
    (tags X).IsHom ⊥ (tags Y) f ↔ X.IsHom Y f :=
  tags_isHom_iff (ctx.et hx) (ctx.et hy) (ctx.arith (ctx.closed.sum hx hy)) _

lemma Presents.exists_tags (ctx : Context geo) (hx : geo X)
    {U : Fam (Tag K) m} {f} (hf : Presents ⊥ X U f) :
    ∃ Y : Sys K m, geo Y ∧ Y.GeneratedBy X ∧ tags Y = U := by
  obtain ⟨Y, h, rfl⟩ := X.exists_rep hf.reg (rationalOn_bot_field.mp hf.rat)
  have hy := ctx.closed.generatedBy hx h
  exact ⟨Y, hy, h, (code_rep (ctx.et hx) (ctx.et hy) h).symm.trans hf.eq⟩

lemma Presents.obj {U : Fam (Tag K) m} {f} (hf : Presents k X U f) (hx : geo X) :
    Obj geo k U := ⟨.of n, X, hx, f, hf⟩

lemma Context.obj (ctx : Context geo) (hx : geo X) (k : IntermediateField ℚ ℂ) :
    Obj geo k (tags X) :=
  (presents_tags (ctx.et hx) k).obj hx

lemma Obj.exists_tags (ctx : Context geo) {U : Fam (Tag K) n} (hu : Obj geo ⊥ U) :
    ∃ X : Sys K n, geo X ∧ tags X = U := by
  obtain ⟨_, _, hx, _, hf⟩ := hu
  obtain ⟨Y, hy, -, h⟩ := hf.exists_tags ctx hx
  exact ⟨Y, hy, h⟩

lemma Context.rational (ctx : Context geo) : RationalAdequacy geo where
  objs _ := ⟨Obj.exists_tags ctx, by rintro ⟨_, hx, rfl⟩; exact ctx.obj hx _⟩
  morphism := ctx.morphism
  unit := tags_unit
  sum hx hy := tags_sum (ctx.et hx) (ctx.et hy)
  tens hx hy := tags_tens (ctx.et hx) (ctx.et hy)
  dual hx := tags_dual (ctx.et hx)
  closed := ctx.closed

lemma Fam.IsHom.one {I : Type} (U : Fam I n) (k : IntermediateField ℚ ℂ) :
    U.IsHom k U 1 :=
  ⟨isRationalPoint_one, fun _ => by rw [one_mul, mul_one]⟩

lemma Projection.generated (ctx : Context geo) (hx : geo X) (hy : geo Y)
    {q} (hq : Projection X Y q) : Y.GeneratedBy X := by
  obtain ⟨Z, hz, h, e⟩ := ((presents_tags (ctx.et hy) ⊥).pull hq).exists_tags ctx hx
  have hi : Y.IsHom Z 1 := (ctx.morphism hy hz _).mp (by rw [e]; exact .one _ _)
  refine (RSys.Subquotient.of_mono hi ?_).generatedBy.trans h
  intro v w e; simpa only [one_mulVec] using e

lemma Context.projection (ctx : Context geo) (hx : geo X) (hy : geo Y)
    (h : Y.GeneratedBy X) : Projection X Y h.proj :=
  projection_proj (ctx.et hx) (ctx.et hy) h

lemma Projection.surj (ctx : Context geo) (hx : geo X) (hy : geo Y) {q}
    (hq : Projection X Y q) : Surjective q := by
  have h := hq.generated ctx hx hy
  rw [hq.unique (ctx.arith hx) (ctx.projection hx hy h)]
  exact h.surjective_proj

section Detect

variable {G : Type} [Preaffine G] [Group G]
variable [ZFiniteType G] [ZSeparated G] [RegularMul G] [RegularInv G]

lemma zClosure_range_gal (hx : X.ArithmeticComparison) {f : X.group →* G} (hf : Regular f)
    (j : Idn p) :
    zClosure (Set.range (fun g => f (tagPt X (.gal j g)))) = Set.range f := by
  refine Set.Subset.antisymm
    (zClosure_minimal (Set.range_subset_iff.mpr fun _ => Set.mem_range_self _)
      (hf.zClosed_range_subgroup X.zClosed_group))
    (Set.range_subset_iff.mpr ?_)
  exact dense_gal hx j (zClosed_zClosure.preimage hf)
    (fun _ => subset_zClosure (Set.mem_range_self _))

variable {f : X.group →* GL m ℂ}

lemma zClosure_range_code (hx : X.ArithmeticComparison) (hf : Regular f) :
    zClosure (Set.range (code X f)) = Set.range f := by
  refine Set.Subset.antisymm
    (zClosure_minimal (Set.range_subset_iff.mpr fun _ => Set.mem_range_self _)
      (hf.zClosed_range_subgroup X.zClosed_group))
    (Set.range_subset_iff.mpr ?_)
  exact dense hx (zClosed_zClosure.preimage hf)
    (fun _ => subset_zClosure (Set.mem_range_self _))

lemma hull_code (hx : X.ArithmeticComparison) (hf : Regular f) :
    (code X f).hull = f.range := by
  rw [Fam.hull, ← zSubgroupClosure_zClosure, zClosure_range_code hx hf]
  exact (hf.zClosed_range_subgroup X.zClosed_group).zSubgroupClosure_eq

lemma hull_realize_code (hx : X.ArithmeticComparison) (hf : Regular f) (j : Idn p) :
    ((code X f).realize j).hull = f.range := by
  rw [Fam.hull, ← zSubgroupClosure_zClosure,
    show (code X f).realize j = fun g => f (tagPt X (.gal j g)) from rfl,
    zClosure_range_gal hx hf]
  exact (hf.zClosed_range_subgroup X.zClosed_group).zSubgroupClosure_eq

lemma Obj.hull_realize (ctx : Context geo) {U : Fam (Tag K) n} (hu : Obj geo k U)
    (j : Idn p) : (U.realize j).hull = U.hull := by
  obtain ⟨_, _, hx, _, hf⟩ := hu
  rw [← hf.eq, hull_realize_code (ctx.arith hx) hf.reg, hull_code (ctx.arith hx) hf.reg]

lemma Fam.stable_iff_hull {I : Type} (U : Fam I n) (S : Submodule ℂ (n → ℂ)) :
    U.Stable S ↔ ∀ x ∈ U.hull, MatStable x.val S := by
  simp only [Stable, ← mem_glSubStabilizer]
  change _ ↔ U.hull ≤ _
  rw [hull, zSubgroupClosure_le_iff (zClosed_glSubStabilizer _)]
  exact Set.range_subset_iff.symm

lemma stable_code (hx : X.ArithmeticComparison) (hf : Regular f) (S) :
    (code X f).Stable S ↔ ∀ x, MatStable (f x).val S :=
  ⟨dense hx ((zClosed_matStable S).preimage hf.units_val), fun h i => h (tagPt X i)⟩

variable {l : Type} [DecidableEq l] [Fintype l]

lemma inter_code (hx : X.ArithmeticComparison) {g : X.group →* GL l ℂ}
    (hf : Regular f) (hg : Regular g) (a : Matrix l m ℂ) :
    (code X f).Inter (code X g) a ↔ ∀ x, a * (f x).val = (g x).val * a :=
  ⟨dense hx ((regular_const.matrix_mul hf.units_val).zClosed_eq
    (hg.units_val.matrix_mul regular_const)), fun h i => h (tagPt X i)⟩

lemma inter_realize_code (hx : X.ArithmeticComparison) {g : X.group →* GL l ℂ}
    (hf : Regular f) (hg : Regular g) (a : Matrix l m ℂ) (j : Idn p) :
    ((code X f).realize j).Inter ((code X g).realize j) a ↔
    ∀ x, a * (f x).val = (g x).val * a :=
  ⟨dense_gal hx j ((regular_const.matrix_mul hf.units_val).zClosed_eq
    (hg.units_val.matrix_mul regular_const)), fun h g => h (tagPt X (.gal j g))⟩

end Detect

lemma sum_upper (X : Sys K n) (Y : Sys K m) :
    X.GeneratedBy (X.sum Y) ∧ Y.GeneratedBy (X.sum Y) :=
  (RSys.sum_generatedBy_iff ..).mp (.refl _)

lemma Context.stage (ctx : Context geo) (hx : geo X) : StageAdequacy geo X where
  tagPt_eq := tagPt_eq (ctx.et hx)
  dense := zClosure_realize (ctx.arith hx)
  reorder hy :=
    ⟨fun h => ⟨_, ctx.projection hx hy h⟩, fun ⟨_, h⟩ => h.generated ctx hx hy⟩
  identity := .id _
  compose h h' := h'.comp h
  unique := Projection.unique (ctx.arith hx)
  surjective hy h := h.surj ctx hx hy
  inj := code_inj (ctx.arith hx)
  pull h hf := hf.pull h
  range_closed := zClosure_range_code (ctx.arith hx)
  stable := stable_code (ctx.arith hx)
  morphism := inter_code (ctx.arith hx)

lemma Context.pro (ctx : Context geo) : ProAdequacy geo where
  nonempty := ⟨.of Unit, _, ctx.closed.unit⟩
  stage hx := ctx.stage hx
  upper hx hy := ⟨ctx.closed.sum hx hy, sum_upper ..⟩

lemma Obj.joint (ctx : Context geo) {U : Fam (Tag K) n} {V : Fam (Tag K) m}
    {k' : IntermediateField ℚ ℂ} (hu : Obj geo k U) (hv : Obj geo k' V) :
    ∃ (l : FI) (Z : Sys K l), geo Z ∧
      (∃ f, Presents k Z U f) ∧ ∃ g, Presents k' Z V g := by
  obtain ⟨_, X, hx, _, hf⟩ := hu
  obtain ⟨_, Y, hy, _, hg⟩ := hv
  have hz := ctx.closed.sum hx hy
  obtain ⟨hxz, hyz⟩ := sum_upper X Y
  exact ⟨.of _, _, hz, ⟨_, hf.pull (ctx.projection hz hx hxz)⟩, _, hg.pull (ctx.projection hz hy hyz)⟩

lemma Obj.inter_realize (ctx : Context geo) {U : Fam (Tag K) n} {V : Fam (Tag K) m}
    {k' : IntermediateField ℚ ℂ} (hu : Obj geo k U) (hv : Obj geo k' V) (j : Idn p)
    (a : Matrix m n ℂ) :
    (U.realize j).Inter (V.realize j) a ↔ U.Inter V a := by
  obtain ⟨_, _, hz, ⟨_, hf⟩, _, hg⟩ := hu.joint ctx hv
  rw [← hf.eq, ← hg.eq, inter_realize_code (ctx.arith hz) hf.reg hg.reg,
    inter_code (ctx.arith hz) hf.reg hg.reg]

lemma Fam.inter_one_iff {I : Type} {U V : Fam I n} :
    U.Inter V 1 ↔ U = V := by
  rw [Inter, funext_iff]
  exact forall_congr' fun i => by
    rw [mul_one, one_mul]; exact ⟨Units.ext, congrArg Units.val⟩

lemma Obj.realize_inj (ctx : Context geo) {U V : Fam (Tag K) n}
    {k' : IntermediateField ℚ ℂ} (hu : Obj geo k U) (hv : Obj geo k' V) (j : Idn p) :
    U.realize j = V.realize j ↔ U = V := by
  rw [← Fam.inter_one_iff, hu.inter_realize ctx hv, Fam.inter_one_iff]

lemma twist_realize_tags (σ : GalC) (j : Idn p) (g : GK K) :
    twist σ ((tags X).realize j g) = (tags X).realize (j.trans σ) g :=
  Units.ext (by ext; rfl)

lemma Obj.twist_realize (ctx : Context geo) {U : Fam (Tag K) n} (hu : Obj geo k U)
    {σ : GalC} (hσ : Fixes σ k) (j : Idn p) (g : GK K) :
    twist σ (U.realize j g) = U.realize (j.trans σ) g := by
  obtain ⟨_, _, hx, _, hf⟩ := hu
  rw [← hf.eq, Fam.realize, Fam.realize, code, code]
  apply hf.rat.twist_eq hσ
  rw [tagPt_gal_eq (ctx.et hx), tagPt_gal_eq (ctx.et hx)]
  exact twist_realize_tags ..

lemma Obj.compatible (ctx : Context geo) {U : Fam (Tag K) n} (hu : Obj geo k U)
    {j j' : Idn p} (hj : j.coeff k = j'.coeff k) (g) :
    GeneralLinearGroup.map j.symm.toRingHom (U.realize j g) =
      GeneralLinearGroup.map j'.symm.toRingHom (U.realize j' g) := by
  let σ : GalC := j.symm.trans j'
  have e : j.trans σ = j' := by
    ext x; exact congrArg j' (j.symm_apply_apply x)
  have hσ : Fixes σ k := by
    intro x
    change j' (j.coeff k x) = _
    rw [hj]
    exact j'.apply_symm_apply x
  have ht := hu.twist_realize ctx hσ j g
  rw [e] at ht
  rw [← ht]
  ext a b
  exact (j'.symm_apply_apply _).symm

/-- Every representation embeds into the scalar extension of a rational one. -/
lemma Obj.embedding (ctx : Context geo) {U : Fam (Tag K) n} (hu : Obj geo k U) :
    ∃ (m : FI) (X : Sys K m), geo X ∧
      ∃ f : Matrix m n ℂ, U.IsHom k (tags X) f ∧ Injective f.mulVec := by
  obtain ⟨_, X, hx, _, hf⟩ := hu
  obtain ⟨_, Y, h, i, hr, hi, he⟩ := X.exists_mono_rep_over hf.reg hf.rat
  have hy := ctx.closed.generatedBy hx h
  refine ⟨_, Y, hy, i, ⟨hr, ?_⟩, hi⟩
  rw [← hf.eq, ← code_rep (ctx.et hx) (ctx.et hy) h]
  exact fun _ => he _

lemma Obj.mono_geo {geo' : Pred K} {U : Fam (Tag K) n}
    (h : geo ≤ geo') (hu : Obj geo k U) : Obj geo' k U := by
  obtain ⟨_, _, hx, _, hf⟩ := hu
  exact hf.obj (h _ _ _ _ hx)

lemma Obj.simultaneous (ctx : Context geo) {ι : Type} [Finite ι]
    {d : ι → FI} {U : ∀ i, Fam (Tag K) (d i)}
    (h : ∀ i, Obj geo k (U i)) :
    ∃ (n : FI) (X : Sys K n), geo X ∧ ∀ i, ∃ f, Presents k X (U i) f := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ (n : FI) (X : Sys K n), geo X ∧
      ∀ i ∈ s, ∃ f, Presents k X (U i) f by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using ctx.pro.nonempty
  | @insert i s _ ih =>
    obtain ⟨_, X, hx, _, hf⟩ := h i
    obtain ⟨_, Y, hy, he⟩ := ih
    obtain ⟨gx, gy⟩ := sum_upper X Y
    have hz := ctx.closed.sum hx hy
    refine ⟨.of _, _, hz, fun a ha => ?_⟩
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact ⟨_, hf.pull (ctx.projection hz hx gx)⟩
    · obtain ⟨_, hf'⟩ := he a ha
      exact ⟨_, hf'.pull (ctx.projection hz hy gy)⟩

end OAI.NumberTheory.Transcendence.MumfordTate.Companions
