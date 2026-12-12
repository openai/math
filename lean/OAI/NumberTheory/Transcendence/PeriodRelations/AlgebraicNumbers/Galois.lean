module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Binary
public import OAI.NumberTheory.Transcendence.Shared.ModCyc

public import OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers.CommonField
public import OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers.Encoding
public import OAI.NumberTheory.Transcendence.PeriodRelations.External.Operations
public import OAI.NumberTheory.Transcendence.Fields.TopAuto

/-!
# Finite Galois tables, polynomial time

All `K`, `E`, ... are intermediate fields of ℂ/ℚ; with `Get K` etc.
We really work on GK, not finite extensions. Use `galRep K f` to compute
a function on GK by such a table (extract by `pt_obtain` as needed).

* **`build`**: from stable extension E and oracle algorithm `via E f`.
  To evaluate f at τ : GK K, assume compatible σ : Gal(ℂ/ℚ), and
  oracle giving σ x for x in E. If you can then compute f τ, done.
  No factorization proof needed if EqP available on codomain.
* `useField`: conversely extract stable E and oracle algorithm.
* Operations: `range`, `at_one`, `map`, `pair`, `restrict`.
* External table encoding: `encode`, `decode`.
* Fields from kernel tests: `fixedField`, `kernelField`.
* Re-tabling via smaller extension: `table`, `table_rel`, `minimalTable`.
* `cyclo`: cyclotomic.

Names here in namespace `galRep`. As usual, assume `[Foundation]`.
Like `OAI.NumberTheory.Transcendence.Arith`, may need
`attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom`
for the algebra instance over ℚ on intermediate fields.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers

open Polytime IntermediateField

lemma eqp_unique {A : Type*} [PRep A] {e} (h : (EqP A).solves e)
    {x y : A} {r} (hx : (Get x).solves r) (hy : (Get y).solves r) : x = y := by
  have h₁ := h x r hx x r hx
  have h₂ := h x r hx y r hy
  classical
  change ULift.down _ = PWord.unary (@decide (x = x) (Classical.propDecidable _)).toNat at h₁
  change ULift.down _ = PWord.unary (@decide (x = y) (Classical.propDecidable _)).toNat at h₂
  by_contra hn
  have he := h₁.symm.trans h₂
  simp [hn, PWord.unary] at he

namespace galRep

local notation "NF" => IntermediateField ℚ ℂ
variable {K E F : NF}

/-- Stable under complex automorphisms over K. -/
def Stable (K E : NF) : Prop :=
  ∀ σ : Gal(ℂ/ℚ), galRes σ ∈ GK K → ∀ x ∈ E, σ x ∈ E

lemma Stable.base [NumberField K] : Stable K K :=
  fun _ h _ hx => ((galRes_mem_GK _).mp h _ hx).symm ▸ hx

lemma Stable.sup (h : Stable K E) (h' : Stable K F) : Stable K (E ⊔ F) := by
  intro σ hσ
  change E ⊔ F ≤ (E ⊔ F).comap σ.toAlgHom
  exact sup_le (fun _ hx => (show E ≤ E ⊔ F from le_sup_left) (h _ hσ _ hx))
    (fun _ hx => (show F ≤ E ⊔ F from le_sup_right) (h' _ hσ _ hx))

lemma Stable.restrict (h : Stable K E) (h' : K ≤ F) : Stable F E :=
  fun σ hσ => h σ (GK_antitone h' hσ)

lemma stable_adjoinSimple (K : NF) (x : ℂ)
    (h : ∀ σ : Gal(ℂ/ℚ), galRes σ ∈ GK K → σ x ∈ ℚ⟮x⟯) :
    Stable K ℚ⟮x⟯ := by
  intro σ hσ
  change ℚ⟮x⟯ ≤ ℚ⟮x⟯.comap σ.toAlgHom
  exact adjoin_simple_le_iff.mpr (h _ hσ)

lemma Stable.gk_apply_mem (h : Stable K E) (τ : GK K) (x : qbar) (hx : (x : ℂ) ∈ E) :
    (τ.val x : ℂ) ∈ E := by
  obtain ⟨σ,hσ⟩ := galRes_surjective τ.val
  rw [← hσ, coe_galRes]
  exact h σ (hσ.symm ▸ τ.prop) _ hx

lemma stable_table {A : Type*} {f : GK K → A} {θ rows} (h : GalTable K f θ rows) :
    Stable K ℚ⟮(θ : ℂ)⟯ := by
  refine stable_adjoinSimple _ _ fun σ hσ => ?_
  rw [← coe_galRes]
  exact h.normal ⟨_,hσ⟩

lemma stable_normal [NumberField K] [NumberField E] (h : K ≤ E) [(GKrel K E).Normal] :
    Stable K E := by
  intro σ hσ x hx
  let := incAlg h
  have he := (coe_restrictRel h ⟨_,hσ⟩ ⟨x,hx⟩).trans (coe_galRes σ _)
  exact he ▸ (restrictRel h ⟨_,hσ⟩ ⟨x,hx⟩).property

/-- Oracle for values on E. -/
def action (E : NF) (σ : Gal(ℂ/ℚ)) :=
  INPUTP x : ℂ, ALLP _ : x ∈ E, Get (σ x)

/-- Evaluate f with an action oracle. -/
def via (E : NF) {K : NF} {A : Type*} [PRep A] (f : GK K → A) :=
  ALLP (σ : Gal(ℂ/ℚ)) (τ : GK K) (_ : galRes σ = τ.val), action E σ ⟶ₚ Get (f τ)

variable [Foundation]

private lemma via_eq {A : Type*} [PRep A] {f : GK K → A}
    {e v} (he : (EqP A).solves e) (hv : (via E f).solves v)
    {σ σ' : Gal(ℂ/ℚ)} {τ τ' : GK K} (h : galRes σ = τ.val) (h' : galRes σ' = τ'.val)
    (hag : ∀ x ∈ E, σ x = σ' x) : f τ = f τ' := by
  have sol w : ∃ r, ∀ x : ℂ, (Get x).solves w → (Get (σ x)).solves r := by
    by_cases! hy : ∃ y : ℂ, (Get y).solves w
    · obtain ⟨y,hy⟩ := hy
      obtain ⟨_,_,hc⟩ := show CanPT (EqP ℂ) by pt
      obtain ⟨r,_,hr⟩ := AlgCost.constant _ _ ((alg_of_solves hy).algHom σ.toAlgHom)
      exact ⟨r,fun x hx => (eqp_unique hc hy hx) ▸ hr⟩
    · exact ⟨w,fun x hx => (hy x hx).elim⟩
  choose g hg using sol
  refine eqp_unique he (hv σ τ h g (fun x w hw _ => hg w x hw))
    (hv σ' τ' h' g (fun x w hw hx => ?_))
  change (Get (σ' x)).solves _
  rw [← hag x hx]; exact hg w x hw

@[pt_rule]
theorem hom_comp : CanPT (ALLP_FITS L, ALLP_FITS M, ALLP_FITS N,
    INPUTP (f : M →ₐ[ℚ] N) (g : L →ₐ[ℚ] M), Get (f.comp g)) := by
  pt_intro L _ _ _ _ _ M _ _ _ _ _ N _ _ _ _ _ f (g,h)
  pt_obtain b (hb) := h
  pt_change Get b ⋏ₚ Get (g b.gen) at hb
  pt_use b
  rw [AlgHom.comp_apply]
  pt

@[pt_rule]
theorem hom_val : CanPT (ALLP_FITS L, INPUTP K : IntermediateField ℚ L, Get K.val) := by
  pt_intro L _ _ _ _ _ K
  pt_auto pt_obtain b hb := FieldBasis.basis L K
  pt_use b
  pt_change Get (b, (b.gen : L))
  pt

@[pt_rule]
theorem hom_inclusion : CanPT (ALLP_FITS L, INPUTP K : IntermediateField ℚ L,
    ALLP (E : IntermediateField ℚ L) (h : K ≤ E), Get (inclusion h)) := by
  pt_intro L _ _ _ _ _ K E h
  pt_auto pt_obtain b hb := FieldBasis.basis L K
  pt_use b
  pt_change Get (b, (⟨_,h b.gen.prop⟩ : E))
  pt

/-- Enumerate values via oracle reduction, even if E not stable. -/
theorem via_range : CanPT (INPUTP K E : NF, ALLP (_ : K ≤ E) (A : Type*) [PRep A],
    EqP A ⟶ₚ ALLP f : GK K → A, via E f ⟶ₚ
    FINDP s : Finset A, (s : Set A) = Set.range f) := by
  classical
  pt_intro (K,k) (E,e) h A _ eqp f v
  have := k.numberField
  have := e.numberField
  let Ω := {g : E →ₐ[ℚ] ℂ // g.comp (inclusion h) = K.val}
  have extend (g : Ω) : ∃ σ : Gal(ℂ/ℚ), (∀ x : E, σ x = g.val x) ∧ galRes σ ∈ GK K := by
    obtain ⟨σ,hσ⟩ := Fields.exists_extend g.val (.inl (by
      rw [trdeg_eq_zero]; exact Cardinal.aleph0_pos))
    refine ⟨σ,hσ,(galRes_mem_GK _).mpr (fun x hx => ?_)⟩
    exact (hσ (inclusion h ⟨x,hx⟩)).trans (DFunLike.congr_fun g.prop ⟨x,hx⟩)
  choose σ hσ hσ' using extend
  let τ (g : Ω) : GK K := ⟨_,hσ' g⟩
  let : Fintype Ω := Fintype.ofFinite _
  pt_have : INPUTP g : Ω, Get (f (τ g))
  · pt_intro g
    pt_apply v (σ g) (τ g) rfl
    pt_intro x hx
    rw [show σ g x = _ from hσ g ⟨x,hx⟩]
    pt
  pt_use Finset.univ.image (fun g => f (τ g))
  · pt
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    refine Set.Subset.antisymm (by rintro _ ⟨_,rfl⟩; exact ⟨_,rfl⟩) ?_
    rintro _ ⟨t,rfl⟩
    obtain ⟨s,hs⟩ := galRes_surjective t.val
    have hs' := (galRes_mem_GK K).mp (show galRes s ∈ GK K from hs.symm ▸ t.prop)
    let g : Ω := ⟨s.toAlgHom.comp E.val, AlgHom.ext fun x => hs' _ x.prop⟩
    exact ⟨g,via_eq eqp.1 v.1 rfl hs (fun x hx => hσ g ⟨x,hx⟩)⟩

omit [Foundation] in
lemma agree_on_simple (x : ℂ) (σ σ' : Gal(ℂ/ℚ)) (h : σ x = σ' x) :
    ∀ y ∈ ℚ⟮x⟯, σ y = σ' y := by
  intro y hy
  induction hy using adjoin_induction with
  | mem _ hx => rw [Set.mem_singleton_iff.mp hx, h]
  | algebraMap => simp
  | add _ _ _ _ a b => rw [map_add,map_add,a,b]
  | inv _ _ a => rw [map_inv₀,map_inv₀,a]
  | mul _ _ _ _ a b => rw [map_mul,map_mul,a,b]

omit [Foundation] in
theorem gen : CanPT (INPUTP E : NF, FINDP θ : qbar, E = ℚ⟮(θ : ℂ)⟯) := by
  pt_intro (E,e)
  pt_obtain θ hθ (alg) := e
  pt_use ⟨θ,mem_algebraicClosure_iff.mpr alg.alg⟩
  · pt
  · exact hθ

omit [Foundation] in
theorem gk_apply : CanPT (ALLP (K E : NF) (σ : Gal(ℂ/ℚ)) (τ : GK K)
    (_ : galRes σ = τ.val),
    action E σ ⟶ₚ INPUTP x : qbar, ALLP _ : (x : ℂ) ∈ E,
    Get (τ.val x)) := by
  pt_intro K E σ τ h a x hx
  pt_change Get (τ.val x : ℂ)
  rw [← h, coe_galRes]
  pt

theorem via_table : CanPT (INPUTP K E : NF, ALLP (A : Type*) [PRep A],
    EqP A ⟶ₚ ALLP f : GK K → A, via E f ⟶ₚ
    INPUTP θ : qbar,
    ALLP (_ : K ≤ ℚ⟮(θ : ℂ)⟯) (_ : Stable K ℚ⟮(θ : ℂ)⟯)
      (_ : ∀ σ τ : GK K, σ.val θ = τ.val θ → f σ = f τ),
    FINDP rows, GalTable K f θ rows) := by
  pt_intro K E A _ _ f v θ h h' hfac
  let F := E ⊔ ℚ⟮(θ : ℂ)⟯
  have le : E ≤ F := le_sup_left
  have le' : ℚ⟮(θ : ℂ)⟯ ≤ F := le_sup_right
  have hm := mem_adjoin_simple_self ℚ (θ : ℂ)
  pt_have : via F (fun τ : GK K => (τ.val θ, f τ))
  · pt_intro σ τ hσ a
    pt_change Get (τ.val θ) ⋏ₚ Get (f τ)
    pt_split
    · pt_apply gk_apply K F σ τ hσ θ (le' hm) <;> pt
    · pt_apply v σ τ hσ
      pt_intro x hx
      pt_apply a x (le hx); pt
  pt_auto pt_obtain rows hr := via_range K F (h.trans le') _ (fun τ => (τ.val θ, f τ))
  pt_use rows
  · pt
  · exact ⟨h,fun τ => h'.gk_apply_mem τ θ hm,hr,hfac⟩

/-- Builder: from stable E and ability to evaluate via queries on E.
Automatic factorization. -/
theorem build : CanPT (INPUTP K E : NF, ALLP (_ : Stable K E) (A : Type*) [PRep A],
    EqP A ⟶ₚ ALLP f : GK K → A, via E f ⟶ₚ galRep K f) := by
  pt_intro (K,k) E h A _ eqp f v
  have := k.numberField
  pt_auto pt_obtain θ hθ := gen (K ⊔ E)
  have h₁ : K ≤ ℚ⟮(θ : ℂ)⟯ := hθ ▸ le_sup_left
  have h₂ : E ≤ ℚ⟮(θ : ℂ)⟯ := hθ ▸ le_sup_right
  have h₃ : Stable K ℚ⟮(θ : ℂ)⟯ := hθ ▸ Stable.base.sup h
  have fac (τ τ' : GK K) (he : τ.val θ = τ'.val θ) : f τ = f τ' := by
    obtain ⟨σ,hσ⟩ := galRes_surjective τ.val
    obtain ⟨s,hs⟩ := galRes_surjective τ'.val
    refine via_eq eqp.1 v.1 hσ hs (fun x hx => agree_on_simple _ _ _ ?_ x (h₂ hx))
    rw [← coe_galRes, ← coe_galRes s, hσ,hs,he]
  pt_auto pt_obtain rows hr := via_table K E A f θ h₁ h₃ fac
  pt_use (θ, rows)
  · pt
  · exact hr

theorem eval : CanPT (ALLP (K : NF) (A : Type*) [PRep A] (f : GK K → A)
    (θ : qbar) (rows : _) (_ : GalTable K f θ rows),
    Get rows ⟶ₚ ALLP τ : GK K, Get (τ.val θ) ⟶ₚ Get (f τ)) := by
  pt_intro K A _ f θ rows h _ τ _
  have hex : ∃ r ∈ rows, r.1 = τ.val θ := by
    refine ⟨(τ.val θ, f τ), ?_, rfl⟩
    rw [← Finset.mem_coe,h.table]; exact ⟨τ,rfl⟩
  pt_auto pt_obtain r hr := searchFinset _ rows _ hex
  pt_via r.2
  · pt
  · obtain ⟨hr,hfst⟩ := hr
    rw [← Finset.mem_coe,h.table] at hr
    obtain ⟨τ',rfl⟩ := hr
    exact h.factors _ _ hfst

theorem at_one : CanPT (ALLP (K : NF) (A : Type*) [PRep A] (f : GK K → A),
    galRep K f ⟶ₚ Get (f 1)) := by
  pt_intro K A _ f h
  pt_obtain t ht := h
  pt_apply eval _ _ _ _ _ ht
  · pt
  · pt_change Get t.1
    pt

/-- From a table, extract a stable extension that suffices to evaluate. -/
theorem useField : CanPT (ALLP (K : NF) (A : Type*) [PRep A] (f : GK K → A),
    galRep K f ⟶ₚ
    SOMEP E : NF, Ensure (K ≤ E ∧ Stable K E) (Get E ∧ₚ via E f)) := by
  pt_intro K A _ f h
  pt_obtain t ht := h
  let E := ℚ⟮(t.1 : ℂ)⟯
  pt_use E
  pt_split
  · pt_split
    · pt
    · pt_intro σ τ hσ a
      pt_apply eval _ _ _ _ _ ht
      · pt
      · pt_apply gk_apply K E σ τ hσ t.1 (mem_adjoin_simple_self _ _) <;> pt
  · exact ⟨ht.le,stable_table ht⟩

/-- Re-table using a desired generator of a stable extension
through which f factors. -/
theorem table : CanPT (INPUTP K : NF, ALLP (A : Type*) [PRep A],
    EqP A ⟶ₚ ALLP f : GK K → A, galRep K f ⟶ₚ
    INPUTP θ : qbar,
    ALLP (_ : K ≤ ℚ⟮(θ : ℂ)⟯) (_ : Stable K ℚ⟮(θ : ℂ)⟯)
      (_ : ∀ σ τ : GK K, σ.val θ = τ.val θ → f σ = f τ),
    FINDP rows, GalTable K f θ rows) := by
  pt_intro K A _ _ f h
  pt_auto pt_obtain E hE := useField K A f
  pt_apply via_table K E A f <;> pt

omit [Foundation] in
theorem range : CanPT (ALLP (K : NF) (A : Type*) [PRep A],
    EqP A ⟶ₚ ALLP f : GK K → A, galRep K f ⟶ₚ
    FINDP s : Finset A, (s : Set A) = Set.range f) := by
  classical
  pt_intro K A _ _ f h
  pt_obtain t ht := h
  pt_use t.2.image Prod.snd
  · pt
  · rw [Finset.coe_image, ht.table, ← Set.range_comp]; rfl

theorem const : CanPT (INPUTP K : NF, ALLP (A : Type*) [PRep A],
    EqP A ⟶ₚ INPUTP x : A, galRep K (fun _ => x)) := by
  pt_intro (K,k) A _ _ x
  have := k.numberField
  pt_apply build K K Stable.base <;> pt

/-- Derive table from one for f, if f σ algorithmically determines g σ. -/
theorem map : CanPT (INPUTP K : NF,
    ALLP (A : Type*) [PRep A] (B : Type*) [PRep B],
    EqP B ⟶ₚ ALLP (f : GK K → A) (g : GK K → B),
    galRep K f ⟶ₚ
    (ALLP σ, Get (f σ) ⟶ₚ Get (g σ)) ⟶ₚ
    galRep K g) := by
  pt_intro K A _ B _ _ f g _ hg
  pt_auto pt_obtain E hE (alg) := useField K A f
  pt_apply build K E hE.2
  · pt
  · pt
  · pt
  · pt_intro σ τ hσ a
    pt_apply hg
    pt_apply alg pt_snd σ τ hσ
    pt

theorem restrict : CanPT (INPUTP L : NF,
    ALLP (K : NF) (h : K ≤ L) (A : Type*) [PRep A],
    EqP A ⟶ₚ ALLP f : GK K → A,
    galRep K f ⟶ₚ galRep L (fun τ => f (Subgroup.inclusion (GK_antitone h) τ))) := by
  pt_intro L K h A _ _ f _
  pt_auto pt_obtain E hE (alg) := useField K A f
  pt_apply build L E (hE.2.restrict h)
  · pt
  · pt
  · pt
  · pt_intro σ τ hσ a
    pt_apply alg pt_snd σ (Subgroup.inclusion (GK_antitone h) τ) hσ
    pt

theorem pair : CanPT (INPUTP K : NF,
    ALLP (A : Type*) [PRep A] (B : Type*) [PRep B],
    EqP A ⟶ₚ EqP B ⟶ₚ ALLP (f : GK K → A) (g : GK K → B),
    galRep K f ⟶ₚ galRep K g ⟶ₚ galRep K (fun σ => (f σ,g σ))) := by
  pt_intro K A _ B _ _ _ f g _ _
  pt_auto pt_obtain E hE (af) := useField K A f
  pt_auto pt_obtain F hF (ag) := useField K B g
  pt_apply build K (E ⊔ F) (hE.2.sup hF.2)
  · pt
  · pt
  · pt
  · pt_intro σ τ hσ a
    pt_split
    · pt_apply af pt_snd σ τ hσ
      pt_intro x hx
      pt_apply a x ((show E ≤ E ⊔ F from le_sup_left) hx)
      pt
    · pt_apply ag pt_snd σ τ hσ
      pt_intro x hx
      pt_apply a x ((show F ≤ E ⊔ F from le_sup_right) hx)
      pt

open External

theorem encode : CanPT (ALLP (K : NF) (A : Type*) [PRep A]
    (enc : A → Token) (f : GK K → A),
    galRep K f ⟶ₚ
    (ALLP σ, Get (f σ) ⟶ₚ enc (f σ)) ⟶ₚ
    gal K enc f) := by
  pt_intro K A _ enc f h encodes
  pt_obtain t ht := h
  pt_use t.1
  pt_use t.2
  pt_split
  · pt_split
    · pt
    · pt_apply bag_encode
      · pt
      · pt_intro r hr
        pt_split
        · pt_apply FieldBasis.encodeCoord _ _ (ht.row_mem hr) <;> pt
        · rw [← Finset.mem_coe, ht.table] at hr
          obtain ⟨σ,he⟩ := hr
          pt_have : Get (f σ)
          · rw [show f σ = r.2 from congrArg Prod.snd he]
            pt
          rw [← he]
          pt_apply encodes σ
          pt
  · exact ht

theorem decode : CanPT (ALLP (K : NF) (A : Type*) [PRep A]
    (enc : A → Token) (f : GK K → A),
    gal K enc f ⟶ₚ
    (ALLP σ, enc (f σ) ⟶ₚ Get (f σ)) ⟶ₚ
    galRep K f) := by
  pt_intro K A _ enc f h decodes
  pt_obtain θ rows ht (alg) := h
  pt_auto pt_have := RootFinder.decodeRoot (θ : ℂ)
  pt_use (θ, rows)
  · pt_split
    · pt_change Get (θ : ℂ)
      pt
    · pt_apply bag_decode _ (fun r : qbar × A => coord θ r.1 ⊞ₜ enc r.2)
      · pt_apply alg pt_snd
      · pt_intro r hr row
        pt_split
        · pt_change Get (r.1 : ℂ)
          pt_apply FieldBasis.decodeCoord (θ : ℂ)
          · pt
          · pt_apply row pt_fst
        · rw [← Finset.mem_coe, ht.table] at hr
          obtain ⟨σ,rfl⟩ := hr
          pt_apply decodes σ
          pt_apply row pt_snd
  · exact ht

/-! ## Fields -/

open Polynomial

omit [Foundation] in
@[pt_rule]
theorem field_map : CanPT (ALLP_FITS L, ALLP_FITS M, INPUTP K : IntermediateField ℚ L,
    ALLP g : L →ₐ[ℚ] M, (INPUTP x : L, ALLP _ : x ∈ K, Get (g x)) ⟶ₚ
    Get (K.map g)) := by
  pt_intro L _ _ _ _ _ M _ _ _ _ _ (K,k) g h
  pt_obtain θ hθ := k
  subst K
  rw [adjoin_map, Set.image_singleton]
  pt_auto pt_have := h θ (mem_adjoin_simple_self _ _)
  pt

section
omit [Foundation]

private def orbitValue (s : Finset qbar) (i : Fin (s.card+1)) : qbar :=
  ∏ y ∈ s, ((i.val : qbar) - y)

private lemma fixes_orbit {s : Finset qbar} (g : GQ) :
    (∀ i, g (orbitValue s i) = orbitValue s i) ↔ ∀ x ∈ s, g x ∈ s := by
  constructor
  · intro h
    let p (σ : GQ) := ∏ y ∈ s, (X - C (σ y))
    have deg σ : (p σ).natDegree ≤ s.card :=
      (natDegree_prod_le _ _).trans (by simp)
    have pe : p g = p 1 := by
      refine eq_of_natDegree_lt_card_of_eval_eq _ _
        (f := fun i : Fin (s.card+1) => (i.val : qbar))
        (fun _ _ he => Fin.ext (Nat.cast_injective he)) (fun i => ?_)
        (by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le (max_le (deg _) (deg _)))
      simpa [p, eval_prod, orbitValue] using h i
    intro x hx
    have he : (p 1).eval (g x) = 0 := by
      rw [← pe]
      simp [p,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero,hx]
    simpa [p,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero] using he
  · intro h i
    classical
    have ss : s.image g = s := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr h) (Finset.card_image_of_injective _ g.injective).ge
    simpa [orbitValue,ss] using (Finset.prod_image (s := s)
      (f := fun y => (i.val : qbar) - y) g.injective.injOn).symm

private def orbitField (s : Finset qbar) : NF :=
  (adjoin ℚ (Set.range (orbitValue s))).map qbar.val

private lemma mem_GK_orbitField (s : Finset qbar) (g : GQ) :
    g ∈ GK (orbitField s) ↔ ∀ x ∈ s, g x ∈ s := by
  rw [orbitField, GK_map, IntermediateField.mem_fixingSubgroup_iff, ← fixes_orbit]
  refine ⟨fun h i => h _ (subset_adjoin _ _ ⟨i,rfl⟩), fun h x hx => ?_⟩
  induction hx using adjoin_induction with
  | mem _ hm => obtain ⟨i,rfl⟩ := hm; exact h i
  | algebraMap => simp
  | add _ _ _ _ a b => rw [map_add,a,b]
  | inv _ _ a => rw [map_inv₀,a]
  | mul _ _ _ _ a b => rw [map_mul,a,b]

end

theorem adjoin_range : CanPT (ALLP_FITS L,
    ALLP (ι : Type*) [PRep ι], EnumP ι ⟶ₚ ALLP f : ι → L,
    (INPUTP i, Get (f i)) ⟶ₚ
    SmallField (adjoin ℚ (Set.range f)) ⟶ₚ
    Get (adjoin ℚ (Set.range f))) := by
  classical
  pt_intro L _ _ _ _ _ ι _ e f _ h
  pt_auto pt_obtain hf := enumFinite ι
  let := Fintype.ofFinite ι
  rw [show Set.range f = (Finset.univ.image f : Set L) by simp] at h ⊢
  pt_apply Foundation.adjoin <;> pt

private theorem orbitFieldPT : CanPT (ALLP E : NF,
    SmallField E ⟶ₚ INPUTP s : Finset qbar,
    ALLP _ : ∀ x ∈ s, (x : ℂ) ∈ E,
    Get (orbitField s)) := by
  pt_intro E _ s h
  have hm i x (hx : x ∈ s) : (i : ℕ) - x ∈ qPart E :=
    (qPart E).sub_mem ((qPart E).natCast_mem i) ((mem_qPart _).mpr (h x hx))
  pt_apply field_map qbar ℂ (adjoin ℚ (Set.range (orbitValue s))) qbar.val
  · pt_apply adjoin_range
    · pt
    · pt_intro i
      unfold orbitValue
      pt_apply prodIn qbar (qPart E) qbar s _ (hm i.val) <;> pt
    · pt_apply smallMono qbar _ (qPart E)
      · rw [adjoin_le_iff]
        rintro _ ⟨i,rfl⟩
        exact prod_mem (hm i.val)
      · pt
  · pt_intro x _
    pt_change Get (x : ℂ)
    pt

/-- Compute field fixed by a subgroup given table of its indicator.
Use `map` if starting with a richer table. -/
theorem fixedField : CanPT (INPUTP K : NF, ALLP H : Subgroup (GK K),
    galRep K (fun σ => σ ∈ H) ⟶ₚ
    FINDP E : NF, K ≤ E ∧ GKrel K E = H) := by
  classical
  pt_intro (K,k) H h
  have := k.numberField
  pt_obtain t ht := h
  let s := (t.2.filter Prod.snd).image Prod.fst
  have hs (x) : x ∈ s ↔ ∃ σ : GK K, σ ∈ H ∧ σ.val t.1 = x := by
    simp_rw [s, Finset.mem_image, Finset.mem_filter, ← Finset.mem_coe (s := t.2), ht.table]
    constructor
    · rintro ⟨_,⟨⟨σ,rfl⟩,hσ⟩,rfl⟩
      exact ⟨σ,hσ,rfl⟩
    · rintro ⟨σ,hσ,rfl⟩
      exact ⟨_,⟨⟨σ,rfl⟩,hσ⟩,rfl⟩
  have hei x (hx : x ∈ s) : (x : ℂ) ∈ ℚ⟮(t.1 : ℂ)⟯ := by
    obtain ⟨σ,_,rfl⟩ := (hs x).mp hx
    exact ht.normal σ
  pt_auto pt_have a := orbitFieldPT _ s hei
  have := a.numberField
  pt_use (K ⊔ orbitField s)
  · pt
  refine ⟨le_sup_left, ?_⟩
  ext σ
  rw [mem_GKrel, GK_sup, Subgroup.mem_inf, and_iff_right σ.prop, mem_GK_orbitField]
  constructor
  · intro hfix
    obtain ⟨τ,hτ,he⟩ := (hs _).mp (hfix _ ((hs t.1).mpr ⟨1,H.one_mem,rfl⟩))
    exact Eq.mp (ht.factors _ _ he) hτ
  · intro hσ x hx
    obtain ⟨τ,hτ,rfl⟩ := (hs _).mp hx
    exact (hs _).mpr ⟨σ * τ,H.mul_mem hσ hτ,rfl⟩

/-- Field of kernel. No normality needed. -/
theorem kernelField : CanPT (INPUTP K : NF, ALLP (A : Type*) [PRep A],
    EqP A ⟶ₚ ALLP (f : GK K → A) (H : Subgroup (GK K))
      (_ : ∀ σ, σ ∈ H ↔ f σ = f 1),
    galRep K f ⟶ₚ
    FINDP E : NF, K ≤ E ∧ GKrel K E = H) := by
  pt_intro K A _ _ f H h _
  pt_apply fixedField
  · pt
  pt_apply map K A Prop f
  · pt
  · pt
  · pt
  pt_auto pt_have := at_one K A f
  pt_intro σ _
  rw [h]
  pt

theorem table_rel : CanPT (INPUTP K : NF, ALLP (A : Type*) [PRep A],
    EqP A ⟶ₚ ALLP f : GK K → A, galRep K f ⟶ₚ
    INPUTP θ : qbar, ALLP (_ : K ≤ ℚ⟮(θ : ℂ)⟯)
      [(GKrel K ℚ⟮(θ : ℂ)⟯).Normal]
      (_ : ∀ σ τ, σ⁻¹ * τ ∈ GKrel K ℚ⟮(θ : ℂ)⟯ → f σ = f τ),
    FINDP rows, GalTable K f θ rows) := by
  pt_intro (K,k) A _ _ f _ θ h _ hf
  have := k.numberField
  have := nf_theta θ
  pt_apply table K A f θ h (stable_normal h)
  · intro σ τ he
    apply hf
    rw [mem_GKrel, mem_theta_iff]
    change σ.val.symm (τ.val θ) = θ
    rw [← he, AlgEquiv.symm_apply_apply]
  all_goals pt

/-- Table via exact kernel quotient, given multiplication law for fibers. -/
theorem minimalTable : CanPT (INPUTP K : NF, ALLP (A : Type*) [PRep A],
    EqP A ⟶ₚ ALLP (f : GK K → A) (H : Subgroup (GK K)) [H.Normal]
      (_ : ∀ σ τ, σ⁻¹ * τ ∈ H ↔ f σ = f τ),
    galRep K f ⟶ₚ
    FINDP t : qbar × Finset (qbar × A),
      GalTable K f t.1 t.2 ∧ GKrel K ℚ⟮(t.1 : ℂ)⟯ = H) := by
  pt_intro K A _ _ f H _ h _
  pt_auto pt_obtain E he := kernelField K A f H
    (fun σ => by simpa using (h 1 σ).trans eq_comm)
  pt_auto pt_obtain θ hθ := gen E
  subst E
  have e := he.2
  subst H
  pt_auto pt_obtain rows ht := table_rel K A f θ he.1 (fun σ τ => (h σ τ).mp)
  pt_use (θ, rows)
  · pt
  · exact ⟨ht,rfl⟩

/-! ## Cyclotomic character -/

open scoped Real

/- tateRoot has largest real part among upper-half nontrivial roots. -/
omit [Foundation] in
private lemma largest (n : ℕ) (hn : 1 < n) :
    let z : ℂ := tateRoot n
    (z ^ n = 1 ∧ z ≠ 1 ∧ 0 ≤ z.im) ∧
      ∀ w : ℂ, w ^ n = 1 ∧ w ≠ 1 ∧ 0 ≤ w.im → w ≠ z → w.re < z.re := by
  intro z
  have : NeZero n := ⟨by omega⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hz : IsPrimitiveRoot z n :=
    (isPrimitiveRoot_tateRoot n).map_of_injective qbar.val.injective
  let t := 2 * π / n
  have tpos : 0 < t := by unfold t; positivity
  have tn : n * t = 2 * π := mul_div_cancel₀ _ (by positivity)
  have tpi : t ≤ π := by
    linarith [mul_le_mul_of_nonneg_right hn' tpos.le]
  have ze : z = Complex.exp (t * Complex.I) := by
    unfold z t
    rw [coe_tateRoot]
    push_cast
    congr 1
    ring
  refine ⟨⟨hz.pow_eq_one, hz.ne_one hn, ?_⟩, ?_⟩
  · rw [ze, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_nonneg_of_le_pi tpos.le tpi
  rintro w ⟨hw,hn1,hm⟩ hne
  obtain ⟨i,hi,rfl⟩ := hz.eq_pow_of_pow_eq_one hw
  have hi1 : 1 < i := by
    by_contra! h
    interval_cases i <;> simp_all only [pow_zero,pow_one,ne_eq,not_true_eq_false]
  have he : z ^ i = Complex.exp ((↑(i * t : ℝ) : ℂ) * Complex.I) := by
    rw [ze, ← Complex.exp_nat_mul]
    push_cast
    rw [mul_assoc]
  rw [he,Complex.exp_ofReal_mul_I_im] at hm
  have lb : t < i * t := lt_mul_of_one_lt_left tpos (by exact_mod_cast hi1)
  have ub : i * t < 2 * π := tn ▸ mul_lt_mul_of_pos_right (by exact_mod_cast hi) tpos
  have hpi : i * t ≤ π := by
    by_contra! h
    rw [← Real.sin_sub_two_pi] at hm
    exact hm.not_gt (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
  rw [he,ze,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_re]
  exact Real.strictAntiOn_cos ⟨tpos.le,tpi⟩ ⟨by positivity,hpi⟩ lb

open scoped Classical in
theorem nth_roots : CanPT (INPUTP (n : ℕ) (x : ℂ), Get (nthRoots n x).toFinset) := by
  pt_intro n x
  pt_apply RootFinder.rootsC ℚ⟮x⟯ (X ^ n - C x)
  · intro i
    rw [coeff_sub, coeff_X_pow, coeff_C]
    apply sub_mem
    · split <;> simp
    · split
      · exact mem_adjoin_simple_self _ _
      · simp
  · pt
  · rw [natDegree_X_pow_sub_C]; pt
  · pt_intro i
    rw [coeff_sub, coeff_X_pow, coeff_C]
    pt

@[pt_rule]
theorem tateRootPT : CanPT (INPUTP n : ℕ, Get (tateRoot n)) := by
  classical
  pt_intro n
  pt_cases hn : n ≤ 1
  · pt
  · have h : tateRoot n = 1 := by
      interval_cases n
      · apply Subtype.ext
        simp [coe_tateRoot]
      · simpa only [pow_one] using tateRoot_pow 1
    rw [h]; pt
  let z : ℂ := tateRoot n
  pt_change Get z
  let s := (nthRoots n (1 : ℂ)).toFinset.filter (fun w => w ≠ 1 ∧ 0 ≤ w.im)
  pt_auto pt_have := nth_roots n 1
  have mem w : w ∈ s ↔ w ^ n = 1 ∧ w ≠ 1 ∧ 0 ≤ w.im := by
    simp [s,mem_nthRoots (show 0 < n by omega)]
  obtain ⟨hz,hm⟩ := largest n (by omega)
  have hex : ∃ w ∈ s, ∀ u ∈ s, u ≠ w → u.re < w.re :=
    ⟨z,(mem z).mpr hz,fun u hu => hm _ ((mem u).mp hu)⟩
  pt_auto pt_obtain w hw := searchFinset _ s _ hex
  pt_via w
  · pt
  · by_contra h
    exact (hm _ ((mem w).mp hw.1) h).not_gt (hw.2 z ((mem z).mpr hz) (Ne.symm h))

omit [Foundation] in
lemma stable_tateRoot (K : NF) (n : ℕ) [NeZero n] :
    Stable K ℚ⟮(tateRoot n : ℂ)⟯ := by
  refine stable_adjoinSimple _ _ fun σ _ => ?_
  rw [← coe_galRes, modCyc_spec _ (tateRoot_pow n)]
  change ((tateRoot n : ℂ) ^ _) ∈ _
  exact pow_mem (mem_adjoin_simple_self _ _) _

/-- Cyclotomic character (value, not unit-typed). -/
theorem cyclo : CanPT (INPUTP (K : NF) (n : ℕ), ALLP [NeZero n],
    galRep K (fun σ => (modCyc n σ.val).val)) := by
  pt_intro K n _
  let E := ℚ⟮(tateRoot n : ℂ)⟯
  pt_apply build K E (stable_tateRoot _ _)
  · pt
  · pt
  · pt
  pt_intro σ τ hσ a
  pt_auto pt_have := gk_apply K E σ τ hσ (tateRoot n) (mem_adjoin_simple_self _ _)
  have iff' (j : ℕ) :
      τ.val (tateRoot n) = tateRoot n ^ j ↔ (modCyc n τ.val).val = j := by
    rw [gal_tateRoot, ← tateChar_natCast, (injective_tateChar n).eq_iff]
  have hex : ∃ j : Fin n, τ.val (tateRoot n) = tateRoot n ^ j.val :=
    ⟨⟨_,ZMod.val_lt _⟩,(iff' _).mpr (ZMod.natCast_zmod_val _).symm⟩
  pt_auto pt_obtain j hj := enumSearch (Fin n) _ hex
  rw [(iff' _).mp hj]; pt

end galRep
end OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers
