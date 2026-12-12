module

public import OAI.NumberTheory.Transcendence.MumfordTate.Companions.Origin
public import OAI.NumberTheory.Transcendence.MumfordTate.Companions.Spec
import OAI.NumberTheory.Transcendence.Groups.RSys.Kernel
import OAI.NumberTheory.Transcendence.Groups.Group.Descent
import OAI.NumberTheory.Transcendence.Groups.RSys.MTProj
public import OAI.NumberTheory.Transcendence.Groups.Structure.Theory
public import OAI.NumberTheory.Transcendence.Groups.Representation.Basic

/-!
# Maximal pro-reductive quotient and descent

Reductive stages supply all parameters with reductive algebraic
image. Semisimple representations descend up to conjugacy; we use
specializations over qbar also to handle steps in composition series
and conjugacy conditions. We deduce `SimpleCorrespondence`.

Ends with more on conjugacies and geometric origin under representations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Companions

open Matrix Groups
open Function (Injective Surjective Bijective)

variable {K k : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

variable {geo gen : Pred K} {U : Fam (Tag K) n} {V : Fam (Tag K) m}

lemma Obj.of_red (hu : Obj (red geo) k U) : Obj geo k U := by
  obtain ⟨_, _, hx, _, hf⟩ := hu
  exact hf.obj hx.1

lemma Obj.reductive (ctx : Context geo) (hu : Obj (red geo) k U) :
    Reductive U.hull := by
  obtain ⟨_, _, hx, f, hf⟩ := hu
  rw [← hf.eq, hull_code (ctx.arith hx.1) hf.reg]
  exact hx.2.range f hf.reg

section Red
variable {X : Sys K n} {Y : Sys K m}

lemma red_generated (ctx : Context geo) (hx : red geo X) (h : Y.GeneratedBy X) :
    red geo Y :=
  ⟨ctx.closed.generatedBy hx.1 h,
    hx.2.of_surjective _ h.regular_proj h.surjective_proj⟩

variable [StructureTheory]

lemma reductive_range {f : X.group →* GL m ℂ} (hf : Regular f) :
    Reductive f.range ↔ ∀ g : X.group, g.val ∈ unipotentRadical X.group → f g = 1 :=
  X.zClosed_group.theory.reductive_range_iff f hf (hf.zClosed_range_subgroup X.zClosed_group)

lemma reductive_gen (h : Y.GeneratedBy X) :
    Reductive Y.group ↔
      ∀ g : X.group, g.val ∈ unipotentRadical X.group → (h.proj g).val = 1 := by
  have he := reductive_range h.regular_rep
  rw [h.range_rep] at he
  exact he

lemma reductive_sum (hx : Reductive X.group) (hy : Reductive Y.group) :
    Reductive (X.sum Y).group := by
  rw [(X.sum Y).zClosed_group.theory.reductive_iff, ← le_bot_iff]
  intro g hg
  let g' : (X.sum Y).group := ⟨g, unipotentRadical_le _ hg⟩
  obtain ⟨l, r⟩ := sum_upper X Y
  change g'.val = 1
  rw [X.eq_glSum_proj Y, (reductive_gen l).mp hx g' hg,
    (reductive_gen r).mp hy g' hg]
  exact map_one _

lemma red_sum (ctx : Context geo) (hx : red geo X) (hy : red geo Y) :
    red geo (X.sum Y) :=
  ⟨ctx.closed.sum hx.1 hy.1, reductive_sum hx.2 hy.2⟩

lemma Context.redCtx (ctx : Context geo) : Context (red geo) where
  arith hx := ctx.arith hx.1
  closed := {
    unit := ⟨ctx.closed.unit, by rw [RSys.group_unit]; exact reductive_of_finite _⟩
    sum _ _ _ _ _ _ _ _ := red_sum ctx
    tens _ _ _ _ _ _ _ _ hx hy := red_generated ctx (red_sum ctx hx hy)
      ((sum_upper ..).1.tens (sum_upper ..).2)
    dual _ _ _ _ hx := red_generated ctx hx (.dual (.refl _))
    subquotient _ _ _ _ _ _ _ _ hx h := red_generated ctx hx h.generatedBy
  }

lemma Obj.red_lift [Chevalley] (ctx : Context geo) (hu : Obj geo k U)
    (hr : Reductive U.hull) : Obj (red geo) k U := by
  obtain ⟨_, X, hx, f, hf⟩ := hu
  rw [← hf.eq, hull_code (ctx.arith hx) hf.reg] at hr
  have s := X.zClosed_group.theory
  obtain ⟨_, q, hq, hq', e⟩ := X.definedOver_group.exists_normal_quotient
    (s.radical_definedOver X.definedOver_group) s.radical_closed s.radical_normal
  obtain ⟨Y, hy, rfl⟩ := X.exists_rep hq hq'
  have hy' : geo Y := ctx.closed.generatedBy hx hy
  have hyr : Reductive Y.group := (reductive_gen hy).mpr (fun g hg => by
    change g ∈ hy.rep.ker; rw [e]; exact hg)
  obtain ⟨z, hz, he⟩ := hy.regular_proj.exists_factor hy.surjective_proj hf.reg (fun g hg =>
    (reductive_range hf.reg).mp hr g (by
      change g ∈ (unipotentRadical X.group).subgroupOf X.group
      rw [← e]
      exact congrArg Subtype.val (show hy.proj g = 1 from hg)))
  have p : Presents k Y U z := by
    refine ⟨hz, RationalOn.of_comp_surjective (f := hy.proj) ?_
      (X.definedOver_group.of_rat k) (hq'.of_rat k) hy.surjective_proj, ?_⟩
    · change RationalOn k (z.comp hy.proj)
      rw [he]; exact hf.rat
    rw [← hf.eq, ← he]
    exact funext fun i => congrArg z ((ctx.projection hx hy' hy).map i).symm
  exact p.obj ⟨hy', hyr⟩

lemma Context.redAdequacy [Chevalley] (ctx : Context geo) : RedAdequacy geo where
  pro := ctx.redCtx.pro
  factors _ := ⟨fun h => ⟨h.of_red, h.reductive ctx⟩, fun ⟨h, r⟩ => h.red_lift ctx r⟩

end Red

lemma Fam.closed_hull {I : Type} (A : Fam I n) :
    ZClosed (A.hull : Set (GL n ℂ)) := zClosed_zSubgroupClosure _

lemma Fam.semisimple_top {I : Type} {A : Fam I n} (h : Reductive A.hull) :
    A.Semisimple ⊤ := by
  intro S hs
  have sub : RepStable (tautRep A.hull) S :=
    fun g => (A.stable_iff_hull S).mp hs.stable _ g.property
  obtain ⟨T, ht, h⟩ := h.exists_isCompl (coeffRegular_taut _) sub
  exact ⟨T, ⟨definedOver_top _, (A.stable_iff_hull T).mpr (fun _ hg => ht ⟨_, hg⟩)⟩, h⟩

lemma Obj.defined_hull (ctx : Context geo) (hu : Obj geo k U) :
    DefinedOver k (U.hull : Set (GL n ℂ)) := by
  obtain ⟨_, X, hx, f, hf⟩ := hu
  rw [← hf.eq, hull_code (ctx.arith hx) hf.reg]
  exact hf.rat.definedOver_range (X.definedOver_group.of_rat k)

lemma Obj.reductive_of_semisimple [StructureTheory] (ctx : Context geo)
    (hu : Obj geo k U) (hs : U.Semisimple k) :
    Reductive U.hull := by
  apply U.closed_hull.theory.reductive_of_complement (hu.defined_hull ctx)
  intro S h h'
  obtain ⟨T, ht, c⟩ := hs S ⟨h, (U.stable_iff_hull S).mpr h'⟩
  exact ⟨T, c, (U.stable_iff_hull T).mp ht.stable⟩

section Specialization

variable {X Y : Type} [HasSigma X] [Preaffine X] [Preaffine Y]

/-- Specialization over qbar. -/
def Sp (x y : X) : Prop := y ∈ zClosureOver qbar {x}

lemma Sp.closed {x y : X} (h : Sp x y) {s : Set X}
    (hs : ZClosed s) (hh : ∀ σ : GalC, Fixes σ qbar → twist σ x ∈ s) :
    y ∈ s :=
  zClosure_minimal (by exact Set.iUnion₂_subset fun σ hσ =>
    Set.image_subset_iff.mpr (Set.singleton_subset_iff.mpr (hh σ hσ))) hs h

lemma Sp.eq [ZSeparated Y] {x y : X} (h : Sp x y) {f g : X → Y}
    (hf : Regular f) (hg : Regular g)
    (he : ∀ σ : GalC, Fixes σ qbar → f (twist σ x) = g (twist σ x)) :
    f y = g y :=
  h.closed (hf.zClosed_eq hg) he

variable [RationalFrame X] [Affine X]

lemma exists_sp_open {s : Set X} (hs : ZOpen s) {x : X} (hx : x ∈ s) :
    ∃ y ∈ s, Sp x y ∧ IsRationalPoint qbar y := by
  change (s ∩ {y | y ∈ zClosureOver qbar {x} ∧ IsRationalPoint qbar y}).Nonempty
  rw [← zClosure_nonempty]
  refine ⟨x, hs.inter_zClosure ⟨hx, ?_⟩⟩
  rw [zClosed_zClosureOver.zClosure_isRationalPoint definedOver_zClosureOver]
  exact subset_zClosureOver rfl

lemma exists_sp (x : X) :
    ∃ y, Sp x y ∧ IsRationalPoint qbar y := by
  obtain ⟨y, -, h⟩ := exists_sp_open zOpen_univ (Set.mem_univ x)
  exact ⟨y, h⟩

end Specialization

lemma Obj.defined_inter (ctx : Context geo) (hu : Obj geo k U) (hv : Obj geo k V) :
    DefinedOver k {i | U.Inter V i} := by
  obtain ⟨_, X, hx, ⟨f, hf⟩, g, hg⟩ := hu.joint ctx hv
  intro σ hσ i hi
  change U.Inter V i at hi
  change U.Inter V (twist σ i)
  rw [← hf.eq, ← hg.eq, inter_code (ctx.arith hx) hf.reg hg.reg] at hi ⊢
  intro x
  let y : X.group := ⟨twist σ.symm x.val, X.definedOver_group σ.symm (.rat _) x.property⟩
  have e : twist σ y.val = x.val := twist_twist_symm _ _
  have := congrArg (twist σ) (hi y)
  have e₁ : twist σ (f y).val = (f x).val := congrArg Units.val (hf.rat.twist_eq hσ e)
  have e₂ : twist σ (g y).val = (g x).val := congrArg Units.val (hg.rat.twist_eq hσ e)
  rwa [twist_matrix_mul, twist_matrix_mul, e₁, e₂] at this

lemma Fam.closed_inter {I : Type} (A : Fam I n) (B : Fam I m) :
    ZClosed {i | A.Inter B i} := by
  unfold Inter
  rw [Set.ofPred_forall]
  exact zClosed_iInter (fun _ =>
    (regular_id.matrix_mul regular_const).zClosed_eq (regular_const.matrix_mul regular_id))

omit [DecidableEq m] in
lemma Sp.leftInv {i i' : Matrix m n ℂ} {p p' : Matrix n m ℂ}
    (h : Sp (i, p) (i', p')) (e : p * i = 1) : p' * i' = 1 := by
  refine h.eq (regular_snd.matrix_mul regular_fst) regular_const ?_
  intro σ _
  change twist σ p * twist σ i = 1
  rw [← twist_matrix_mul, e, twist_one]

lemma Obj.iso_qbar (ctx : Context geo) (hu : Obj geo qbar U) (hv : Obj geo qbar V) :
    U.Iso qbar V ↔ U.Iso ⊤ V := by
  refine ⟨fun h => h.mono le_top, ?_⟩
  rintro ⟨i, hi, hb⟩
  obtain ⟨p, -, e, d⟩ := hi.exists_inverse hb
  obtain ⟨⟨i', p'⟩, h, hr⟩ := exists_sp (i, p)
  have d' : i' * p' = 1 := by
    refine h.eq (regular_fst.matrix_mul regular_snd) regular_const ?_
    intro σ _
    change twist σ i * twist σ p = 1
    rw [← twist_matrix_mul, d, twist_one]
  have hi' : U.Inter V i' := h.closed ((U.closed_inter V).preimage regular_fst)
    (fun σ hσ => hu.defined_inter ctx hv σ hσ hi.inter)
  exact ⟨i', ⟨(isRationalPoint_prod_iff.mp hr).1, hi'⟩,
    minj_iff_leftInverse.mpr ⟨_, h.leftInv e⟩, fun x => ⟨p' *ᵥ x, by rw [mulVec_mulVec, d', one_mulVec]⟩⟩

lemma Obj.semisimple_qbar [StructureTheory] (ctx : Context geo) (hu : Obj geo qbar U) :
    U.Semisimple qbar ↔ U.Semisimple ⊤ := by
  refine ⟨fun hs => Fam.semisimple_top (hu.reductive_of_semisimple ctx hs), fun hs => ?_⟩
  rw [hu.semisimple_iff_split ctx]
  intro m V hv i hi hinj
  obtain ⟨p, hp, e⟩ := (hu.mono le_top).split_mono ctx hs (hi.mono le_top) hinj
  obtain ⟨p', h, hr⟩ := exists_sp p
  refine ⟨p', ⟨hr, h.closed (U.closed_inter V)
    (fun σ hσ => hu.defined_inter ctx hv σ hσ hp.inter)⟩,
    h.eq (regular_id.matrix_mul regular_const) regular_const ?_⟩
  intro σ hσ
  change twist σ p * i = 1
  rw [← hi.rat σ hσ, ← twist_matrix_mul, e, twist_one]

section Range

variable {i i' : Matrix m n ℂ} {p p' : Matrix n m ℂ}
variable {S T : Submodule ℂ (m → ℂ)}

omit [DecidableEq m] in
private lemma range_proj {l : Type} [Fintype l] (e : p * i = 1) (f : Matrix m l ℂ) :
    f.mulVecLin.range ≤ i.mulVecLin.range ↔ i * (p * f) = f := by
  constructor
  · intro h
    obtain ⟨_, rfl⟩ := mat_range_lift h
    rw [← Matrix.mul_assoc p, e, Matrix.one_mul]
  · intro h
    rw [← h]
    exact mat_range_mul_le ..

omit [DecidableEq m] in
lemma Sp.range_lower (h : Sp (i, p) (i', p')) (e : p * i = 1)
    (hs : DefinedOver qbar (S : Set (m → ℂ))) (lo : S ≤ i.mulVecLin.range) :
    S ≤ i'.mulVecLin.range := by
  obtain ⟨f, hf, -, he⟩ := hs.exists_minj_range (Fintype.card_fin _).symm
  rw [← he, range_proj e] at lo
  rw [← he, range_proj (h.leftInv e)]
  refine h.eq (regular_fst.matrix_mul (regular_snd.matrix_mul regular_const))
    regular_const ?_
  intro σ hσ
  change twist σ i * (twist σ p * f) = f
  rw [← hf σ hσ, ← twist_matrix_mul, ← twist_matrix_mul, lo]

omit [DecidableEq n] [DecidableEq m] in
lemma Sp.range_upper (h : Sp (i, p) (i', p'))
    (ht : DefinedOver qbar (T : Set (m → ℂ))) (up : i.mulVecLin.range ≤ T) :
    i'.mulVecLin.range ≤ T := by
  obtain ⟨q, hq, -, he⟩ := ht.exists_msurj_ker (Fintype.card_fin _).symm
  rw [← he, mat_range_le_ker] at up ⊢
  refine h.eq (regular_const.matrix_mul regular_fst) regular_const ?_
  intro σ hσ
  change q * twist σ i = 0
  rw [← hq σ hσ, ← twist_matrix_mul, up, twist_zero]

lemma Sp.range_stable (h : Sp (i, p) (i', p')) (e : p * i = 1)
    (ctx : Context geo) (hv : Obj geo qbar V)
    (hs : V.Stable i.mulVecLin.range) :
    V.Stable i'.mulVecLin.range := by
  rw [Fam.stable_iff_hull] at hs ⊢
  intro x hx
  rw [matStable_range_iff, range_proj (h.leftInv e)]
  refine h.eq (regular_fst.matrix_mul (regular_snd.matrix_mul
    (regular_const.matrix_mul regular_fst))) (regular_const.matrix_mul regular_fst) ?_
  intro σ hσ
  let y := twist σ.symm x
  have he : twist σ y.val = x.val := congrArg Units.val (twist_twist_symm _ _)
  have eq := hs y (hv.defined_hull ctx _ hσ.symm hx)
  rw [matStable_range_iff, range_proj e] at eq
  change twist σ i * (twist σ p * (x.val * twist σ i)) = x.val * twist σ i
  rw [← he, ← twist_matrix_mul, ← twist_matrix_mul, ← twist_matrix_mul, eq]

end Range

lemma Obj.step_top (ctx : Context geo) (hu : Obj geo qbar U)
    {S T} (st : U.Step qbar S T) : U.Step ⊤ S T := by
  refine ⟨st.left.mono le_top, st.right.mono le_top, st.lt, ?_⟩
  intro Z hz lo up
  obtain ⟨_, _, -, i, -, hi, rfl⟩ := (hu.mono le_top).obtain_mono ctx hz
  obtain ⟨p, e⟩ := minj_iff_leftInverse.mp hi
  obtain ⟨⟨i', p'⟩, h, hr⟩ := exists_sp (i, p)
  have d : Module.finrank ℂ i.mulVecLin.range = Module.finrank ℂ i'.mulVecLin.range :=
    (LinearMap.finrank_range_of_inj (f := i.mulVecLin) hi).trans
      (LinearMap.finrank_range_of_inj (f := i'.mulVecLin)
        (minj_iff_leftInverse.mpr ⟨_, h.leftInv e⟩)).symm
  refine st.cov _ ⟨(isRationalPoint_prod_iff.mp hr).1.definedOver_range,
    h.range_stable e ctx hu hz.stable⟩ ?_ ?_
  · exact lt_of_le_of_ne (h.range_lower e st.left.rat lo.le)
      (by rintro rfl; exact (Submodule.finrank_lt_finrank_of_lt lo).ne d.symm)
  · exact lt_of_le_of_ne (h.range_upper st.right.rat up.le)
      (by rintro rfl; exact (Submodule.finrank_lt_finrank_of_lt up).ne d)

lemma Obj.simple_qbar (ctx : Context geo) (hu : Obj geo qbar U) :
    U.Simple qbar ↔ U.Simple ⊤ :=
  ⟨hu.step_top ctx, fun h =>
    ⟨.bot .., .top .., h.lt, fun Z hz => h.cov Z (hz.mono le_top)⟩⟩

variable {p : Nat.Primes}

lemma Obj.subrep_realize (ctx : Context geo) (hu : Obj geo k U) (j : Idn p) (S) :
    (U.realize j).Subrep k S ↔ U.Subrep k S :=
  ⟨fun h => ⟨h.rat, (hu.stable_realize ctx j _).mp h.stable⟩,
    fun h => ⟨h.rat, (hu.stable_realize ctx j _).mpr h.stable⟩⟩

lemma Obj.step_realize (ctx : Context geo) (hu : Obj geo k U) (j : Idn p) (S T) :
    (U.realize j).Step k S T ↔ U.Step k S T := by
  have e := hu.subrep_realize ctx j
  exact ⟨fun h => ⟨(e _).mp h.left, (e _).mp h.right, h.lt,
           fun Z hz => h.cov Z ((e _).mpr hz)⟩,
    fun h => ⟨(e _).mpr h.left, (e _).mpr h.right, h.lt,
      fun Z hz => h.cov Z ((e _).mp hz)⟩⟩

lemma Obj.simple_realize (ctx : Context geo) (hu : Obj geo k U) (j : Idn p) :
    (U.realize j).Simple k ↔ U.Simple k :=
  hu.step_realize ctx j ⊥ ⊤

lemma Obj.semisimple_realize (ctx : Context geo) (hu : Obj geo k U) (j : Idn p) :
    (U.realize j).Semisimple k ↔ U.Semisimple k := by
  simp only [Fam.Semisimple, hu.subrep_realize ctx j]

lemma Fam.Iso.realize (h : U.Iso k V) (j : Idn p) :
    (U.realize j).Iso k (V.realize j) := by
  obtain ⟨i, hi, hb⟩ := h
  exact ⟨i, ⟨hi.rat, fun g => hi.inter _⟩, hb⟩

lemma Obj.iso_realize (ctx : Context geo) (hu : Obj geo k U) (hv : Obj geo k V) (j : Idn p) :
    (U.realize j).Iso k (V.realize j) ↔ U.Iso k V := by
  refine ⟨?_, fun h => h.realize j⟩
  rintro ⟨i, hi, hb⟩
  exact ⟨i, ⟨hi.rat, (hu.inter_realize ctx hv j _).mp hi.inter⟩, hb⟩

/-- A summand over ℂ of a representation over qbar descends up to
isomorphism. Specialize its embedding so that the original projection
still induces a bijection. -/
lemma Obj.descend_summand (ctx : Context geo) (hv : Obj geo qbar V)
    (h : U.SplitIn ⊤ V) :
    ∃ A : Fam (Tag K) n, Obj geo qbar A ∧ A.Iso ⊤ U := by
  obtain ⟨i, q, hi, hq, e⟩ := h
  have ho : ZOpen {x : Matrix m n ℂ × Matrix n m ℂ | (q * x.1).det ≠ 0} :=
    ((regular_const.matrix_mul regular_fst).matrix_det.zClosed_eq regular_const).isOpen_compl
  obtain ⟨⟨i', q'⟩, hdet, s, hr⟩ := exists_sp_open ho (x := (i, q))
    (show (q * i).det ≠ 0 from by rw [e, det_one]; exact one_ne_zero)
  obtain ⟨A, ha, h⟩ := hv.lift ctx (minj_iff_leftInverse.mpr ⟨_, s.leftInv e⟩)
    (isRationalPoint_prod_iff.mp hr).1 (s.range_stable e ctx hv hi.inter.range)
  have hu : IsUnit (q * i') := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  exact ⟨A, ha, q * i', hq.comp (h.mono le_top), mbij_gl hu.unit⟩

lemma Obj.descend [StructureTheory] (ctx : Context geo) (hu : Obj (red geo) ⊤ U) :
    ∃ A : Fam (Tag K) n, Obj (red geo) qbar A ∧ A.Iso ⊤ U := by
  have c := ctx.redCtx
  obtain ⟨_, _, hx, i, hi, hinj⟩ := hu.embedding c
  have hv := c.obj hx ⊤
  obtain ⟨q, hq, e⟩ := hv.split_mono c (Fam.semisimple_top (hv.reductive ctx)) hi hinj
  exact (c.obj hx qbar).descend_summand c ⟨i, q, hi, hq, e⟩

theorem Base.simpleCorrespondence [StructureTheory] [Chevalley]
    (b : Base geo gen) (j : Idn p) : SimpleCorrespondence geo gen j := by
  have c := b.toContext
  refine {
    origin hu := hu.origin b j
    simple hu := ((hu.mono le_top).simple_realize c j).trans (hu.simple_qbar c).symm
    semisimple hu := ((hu.mono le_top).semisimple_realize c j).trans
      (hu.semisimple_qbar c).symm
    injective hu hv := ((hu.mono le_top).iso_realize c (hv.mono le_top) j).trans
      (hu.iso_qbar c hv).symm
    series hu _ _ h := ⟨h.first, h.last, fun i hi =>
      ((hu.mono le_top).step_realize c j _ _).mpr (hu.step_top c (h.step i hi))⟩
    surjective := ?_
  }
  intro n r hr hs
  obtain ⟨U, hu, rfl⟩ := hr.lift b
  have h := (hu.simple_realize c j).mp hs
  obtain ⟨A, ha, e⟩ := (hu.red_lift c (hu.reductive_of_semisimple c h.semisimple)).descend c
  exact ⟨A, ha.of_red, (ha.of_red.simple_qbar c).mpr (h.iso e.symm), e.symm.realize j⟩

/-! ## Conjugacy of parameters -/

variable {I : Type} {A B C : Fam I n} {L : Subgroup (GL n ℂ)}

lemma Fam.conj_eq {g : GL n ℂ} :
    A.conj g = B ↔ A.Inter B g.val :=
  funext_iff.trans (forall_congr' fun _ =>
    mul_inv_eq_iff_eq_mul.trans (Units.ext_iff))

lemma Fam.conj_one (A : Fam I n) : A.conj 1 = A := by
  funext i; simp [conj]

lemma Fam.conj_mul (A : Fam I n) (g h) :
    A.conj (g * h) = (A.conj h).conj g := by
  funext i; simp [conj, mul_assoc]

lemma Fam.conj_inv {g : GL n ℂ} (h : A.conj g = B) :
    B.conj g⁻¹ = A := by rw [← h, ← conj_mul, inv_mul_cancel, conj_one]

lemma Fam.iso_iff_conj :
    A.Iso k B ↔ ∃ g : GL n ℂ, IsRationalPoint k g ∧ A.conj g = B := by
  constructor
  · rintro ⟨i, hi, hb⟩
    obtain ⟨p, -, e, d⟩ := hi.exists_inverse hb
    exact ⟨⟨i, p, d, e⟩, isRationalPoint_gl_iff.mpr hi.rat, conj_eq.mpr hi.inter⟩
  · rintro ⟨g, hr, h⟩
    exact ⟨g.val, ⟨isRationalPoint_gl_iff.mp hr, conj_eq.mp h⟩, mbij_gl g⟩

lemma Related.refl (k : IntermediateField ℚ ℂ) (L : Subgroup (GL n ℂ)) (A : Fam I n) :
    Related k L A A :=
  ⟨1, Subgroup.one_mem _, isRationalPoint_one, A.conj_one⟩

lemma Related.symm (h : Related k L A B) : Related k L B A := by
  obtain ⟨_, hm, hr, e⟩ := h
  exact ⟨_, inv_mem hm, hr.inv, Fam.conj_inv e⟩

lemma Related.trans (h : Related k L A B) (h' : Related k L B C) :
    Related k L A C := by
  obtain ⟨_, hm, hr, e⟩ := h
  obtain ⟨_, hm', hr', e'⟩ := h'
  exact ⟨_, mul_mem hm' hm, hr'.mul hr, by rw [Fam.conj_mul, e, e']⟩

lemma related_equivalence : Equivalence (α := Fam I n) (Related k L) :=
  ⟨.refl k L, Related.symm, Related.trans⟩

lemma Related.lands (h : Related k L A B) (ha : A.Lands L) : B.Lands L := by
  obtain ⟨_, hm, -, rfl⟩ := h
  have hg := zIdentityComponent_le L hm
  exact fun i => mul_mem (mul_mem hg (ha i)) (inv_mem hg)

lemma Obj.conj (ctx : Context geo) (hu : Obj geo k U)
    {g : GL n ℂ} (hr : IsRationalPoint k g) :
    Obj geo k (U.conj g) := by
  obtain ⟨_, h, hb⟩ := (Fam.iso_iff_conj (A := U)).mpr ⟨g, hr, rfl⟩
  exact hu.of_quot ctx h hb.surjective

lemma Fam.lands_iff (hL : ZClosed (L : Set (GL n ℂ))) :
    A.Lands L ↔ A.hull ≤ L :=
  Set.range_subset_iff.symm.trans (zSubgroupClosure_le_iff hL).symm

lemma Obj.lands_realize (ctx : Context geo) (hu : Obj geo k U) (j : Idn p)
    (hc : ZClosed (L : Set (GL n ℂ))) :
    (U.realize j).Lands L ↔ U.Lands L := by
  rw [Fam.lands_iff hc, Fam.lands_iff hc, hu.hull_realize ctx]

variable {W : Fam (Tag K) n}

lemma Global.conj [StructureTheory] (ctx : Context geo) (hu : Global geo L U)
    (h : Related qbar L U W) : Global geo L W := by
  refine ⟨?_, h.lands hu.lands⟩
  obtain ⟨_, -, hr, rfl⟩ := h
  exact hu.obj.conj ctx.redCtx hr

lemma Obj.related_realize (ctx : Context geo) (hL : Target L)
    (hu : Obj geo qbar U) (hw : Obj geo qbar W) (j : Idn p) :
    Related ⊤ L (U.realize j) (W.realize j) ↔ Related qbar L U W := by
  constructor
  · rintro ⟨g, hg, -, e⟩
    have hi := (hu.inter_realize ctx hw j _).mp (Fam.conj_eq.mp e)
    obtain ⟨a, h, hr⟩ := exists_sp g
    refine ⟨a, h.closed hL.closed.zIdentityComponent
      (fun σ hσ => hL.defined.zIdentityComponent σ hσ hg), hr, Fam.conj_eq.mpr ?_⟩
    exact h.closed ((U.closed_inter W).preimage regular_units_val)
      (fun σ hσ => hu.defined_inter ctx hw σ hσ hi)
  · rintro ⟨g, hg, -, rfl⟩
    exact ⟨g, hg, isRationalPoint_top _, rfl⟩

lemma Obj.localParam (b : Base geo gen) (hu : Obj (red geo) k U)
    (hl : U.Lands L) (j : Idn p) :
    LocalParam gen j L (U.realize j) :=
  ⟨hu.of_red.origin b j, fun _ => hl _, by
    rw [hu.of_red.hull_realize b.toContext]; exact hu.reductive b.toContext⟩

variable {j : Idn p} {r s : Fam (GK K) n}

lemma LocalParam.lift [StructureTheory] [Chevalley] (b : Base geo gen)
    (hL : Target L) (hr : LocalParam gen j L r) :
    ∃ U, Obj (red geo) ⊤ U ∧ U.Lands L ∧ U.realize j = r := by
  obtain ⟨U, hu, rfl⟩ := hr.origin.lift b
  have c := b.toContext
  refine ⟨U, hu.red_lift c ?_, (hu.lands_realize c j hL.closed).mp hr.lands, rfl⟩
  rw [← hu.hull_realize c j]
  exact hr.semisimple

lemma LocalParam.conj [StructureTheory] [Chevalley] (b : Base geo gen)
    (hL : Target L) (hr : LocalParam gen j L r) (h : Related ⊤ L r s) :
    LocalParam gen j L s := by
  obtain ⟨U, hu, hl, rfl⟩ := hr.lift b hL
  obtain ⟨g, hm, hg, rfl⟩ := h
  have h' : Related ⊤ L U (U.conj g) := ⟨g, hm, hg, rfl⟩
  exact (hu.conj b.toContext.redCtx hg).localParam b (h'.lands hl) j

lemma rationalOn_top {X Y : Type} [HasSigma X] [HasSigma Y] {s : Set X} (f : s → Y) :
    RationalOn (⊤ : IntermediateField ℚ ℂ) f := by
  intro σ hσ
  obtain rfl := fixes_top_iff.mp hσ
  simp

lemma Obj.along (ctx : Context geo) (hu : Obj geo ⊤ U)
    (hc : ZClosed (L : Set (GL n ℂ))) (hl : U.Lands L)
    {f : L →* GL m ℂ} (hf : Regular f) :
    Obj geo ⊤ (hl.along f) := by
  obtain ⟨_, X, hx, r, h⟩ := hu
  obtain rfl := h.eq
  have le := (Fam.lands_iff hc).mp hl
  rw [hull_code (ctx.arith hx) h.reg] at le
  let r' : X.group →* L := r.codRestrict L (fun x => le ⟨x, rfl⟩)
  have g : Presents ⊤ X (hl.along f) (f.comp r') :=
    ⟨hf.monoidHom_comp (h.reg.subtype_mk _), rationalOn_top _, rfl⟩
  exact g.obj hx

lemma Origin.along (b : Base geo gen) (hr : Origin gen j r)
    (hc : ZClosed (L : Set (GL n ℂ))) (hl : r.Lands L)
    {f : L →* GL m ℂ} (hf : Regular f) :
    Origin gen j (hl.along f) := by
  obtain ⟨U, hu, rfl⟩ := hr.lift b
  exact (hu.along b.toContext hc
    ((hu.lands_realize b.toContext j hc).mp hl) hf).origin b j

lemma origin_along_iff (b : Base geo gen) (hc : ZClosed (L : Set (GL n ℂ)))
    (hl : r.Lands L) {f : L →* GL m ℂ} (hf : Regular f) (hi : Injective f) :
    Origin gen j (hl.along f) ↔ Origin gen j r := by
  refine ⟨fun h => ?_, fun h => h.along b hc hl hf⟩
  let e := MonoidHom.ofInjective hi
  have hc' := hf.zClosed_range_subgroup hc
  have := hc.affine_subgroup
  have := hc'.affine_subgroup
  have he : Regular e := hf.subtype_mk _
  let t := L.subtype.comp e.symm.toMonoidHom
  have ht : Regular t := (regular_subgroup_subtype L).comp he.symm_mulEquiv
  have hl' : (hl.along f).Lands f.range := fun _ => ⟨_, rfl⟩
  have eq : hl'.along t = r :=
    funext fun g => congrArg Subtype.val (e.symm_apply_apply ⟨_, hl g⟩)
  exact eq ▸ h.along b hc' hl' ht

end OAI.NumberTheory.Transcendence.MumfordTate.Companions
