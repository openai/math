module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.NewtonAdditivity
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Grassmannian
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.NewtonBasis
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-!
# Uniform-rank case of Newton classes and gluing

We construct and prove exact-sequence additivity of the Newton classes
using projectivization traces. Only assumes `Coh.Splitting`.

* Functoriality under pullback is clear from uniqueness of BundleFormula coefficients.
* When adding a line summand, use a restriction to the projectivization
  of the smaller bundle, plus a section, to get the desired formula after
  multiplying by a certain monic polynomial (`Frame.annihilate`).
  Cancel by replacing the line by a hyperplane in a sufficiently big
  auxiliary projective bundle, with section recapturing the original line.
* For a line quotient L of F with kernel E, two line quotients of F ⊕ L
  (from F, resp. from L) have the same cohomology pullback, so applied
  to the universal kernel this reduces the formula to the split case.
* Any other short exact sequence follows recursively after pulling
  back to obtain a line quotient of the third term.

Then we glue to handle nonuniform ranks.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Newton

universe u

variable {k R : Type} [CommRing k] [CommRing R]
    {H : Coh.{u} k R} {c : H.C1} {good : SchFT k → Prop}
    {X Y : SchFT k} {n m : ℕ}

variable {E F G : SheafM X.X}

namespace ProjData

variable (p : ProjData X E n)

lemma lift (f : Y ⟶ X) {M : Y.X.Line} (r : LineQuotient E f.hom M) :
    ∃ t : Y ⟶ p.P, t ≫ p.π = f ∧ (t.hom.lineMap p.L).Isomorphic M := by
  obtain ⟨t,e,h⟩ := p.pb.univ.lift r
  exact ⟨⟨t, by rw [← p.π.over, ← Category.assoc, e, f.over]⟩, SFT.Hom.ext e, h⟩

variable (hb : H.Splitting c good) (hx : good X)

lemma map (hy : good Y) {E' : SheafM Y.X}
    (q : ProjData Y E' n) (f : Y ⟶ X) (hf : SheafPull f.hom E E') :
    (∀ i, H.pull f _ (p.tr hb hx i) = q.tr hb hy i) ∧
      ∀ j, H.pullEv f ((p.frame hb hx).b j) = (q.frame hb hy).b j := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨r,_⟩ := q.pb.univ
  obtain ⟨t,sq,h⟩ := p.lift (q.π ≫ f) (r.comp u (fun x => (hu x).span_range))
  exact p.natural hb hx hy q f t sq h

end ProjData

attribute [local instance] ProjectiveBundles.assemblyStep
variable (hb : H.Splitting c good) (hx : good X) (hy : good Y)

include hb hx

lemma exists_data (he : E.VBOfRank n) : Nonempty (ProjData X E n) := by
  obtain ⟨P,f,L,h⟩ := ProjectiveBundles.exists_pb X (hb.qp hx) E he
  exact ⟨⟨P,f,L,h⟩⟩

def data (he : E.VBOfRank n) : ProjData X E n := (exists_data hb hx he).some

/-- Newton class in the uniform-rank case. -/
public def cls (he : E.VBOfRank n) (i : ℕ) : H.g X (2*i) :=
  (data hb hx he).tr hb hx i

public lemma cls_eq (he : E.VBOfRank n) (p : ProjData X E n) (i : ℕ) :
    cls hb hx he i = p.tr hb hx i := by
  simpa [cls, hb.pull_id hx] using
    ((data hb hx he).map hb hx hx p (𝟙 X) (.id E)).1 i

public lemma pull_cls (f : Y ⟶ X) {E' : SheafM Y.X} (hf : SheafPull f.hom E E')
    (he : E.VBOfRank n) (he' : E'.VBOfRank n) (i : ℕ) :
    H.pull f _ (cls hb hx he i) = cls hb hy he' i :=
  ((data hb hx he).map hb hx hy (data hb hy he') f hf).1 i

lemma cls_equiv (e : E.Equiv F) (he : E.VBOfRank n) (hf : F.VBOfRank n) (i : ℕ) :
    cls hb hx he i = cls hb hx hf i := by
  simpa [hb.pull_id hx] using pull_cls hb hx hx (𝟙 X) (.equiv e) he hf i

lemma cls_zero (he : E.VBOfRank 0) (i : ℕ) : cls hb hx he i = 0 := by
  simp [cls, ProjData.tr, Frame.t]

/-- Direct sum with a tautological line summand, over an auxiliary PB. -/
lemma cls_add_big
    (b : ProjData X G m) {E' : SheafM b.P.X} (pull : SheafPull b.π.hom E E')
    (he : E.VBOfRank n) (he' : E'.VBOfRank n)
    (i : ℕ) (hi : i+n < m) :
    cls hb (b.ok hb hx) (he'.prod (line_rank b.L)) i =
      cls hb (b.ok hb hx) he' i + H.pow _ (c _ b.L) i (by omega) := by
  have hy := b.ok hb hx
  obtain ⟨a⟩ := exists_data hb hx he
  obtain ⟨p⟩ := exists_data hb hy he'
  obtain ⟨q⟩ := exists_data hb hy (he'.prod (line_rank b.L))
  rw [cls_eq hb hy _ q, cls_eq hb hy _ p, ← sub_eq_zero, ← sub_sub]
  apply b.cancel hb hx i _ hi (a.frame hb hx).b
  have swap (j) :
      (b.frame hb hx).pb ((a.frame hb hx).b j) = (p.frame hb hy).b j :=
    (a.map hb hx hy p b.π pull).2 j
  simp only [swap]
  obtain ⟨lq,_⟩ := p.pb.univ
  obtain ⟨r,sq,hr⟩ := q.lift p.π
    (lq.precomp (E'.fst _) (SES.prod' _ _).surj)
  obtain ⟨s,sec,hs⟩ := q.lift (𝟙 b.P)
    (.ofHom (E'.snd b.L.toMod) (SES.prod _ _).surj)
  exact p.annihilate hb hy q r sq hr b.L s sec hs i

lemma cls_add (he : E.VBOfRank n) (L : X.X.Line) (i : ℕ) :
    cls hb hx (he.prod (line_rank L)) i =
      cls hb hx he i + H.pow _ (c _ L) i (by omega) := by
  obtain ⟨G,hg⟩ := exists_vb_rank X.X (i+n)
  obtain ⟨b⟩ := exists_data hb hx (hg.prod (line_rank L))
  have hy := b.ok hb hx
  obtain ⟨s,sec,hs⟩ := b.lift (𝟙 X)
    (.ofHom (G.snd L.toMod) (SES.prod _ _).surj)
  have h := SheafPull.pullMod b.π.hom E
  have h' : SheafPull s.hom (b.π.hom.map𝒪.pullMod E) E :=
    .of_comp (by rw [← SFT.comp_hom, sec]; exact .id E) h
  have he' := pullrk b.π.hom he
  rw [← pull_cls hb hy hx s (h'.prod (.line hs)) (he'.prod (line_rank b.L)),
      cls_add_big hb hx b h he he' i (by omega), map_add, pull_cls hb hy hx s h' he' he,
      hb.toLaw.pull_pow hx hy, hb.pull hx hy, hb.iso hx hs]

public lemma cls_line (L : X.X.Line) (i : ℕ) :
    cls hb hx (line_rank L) i = H.pow _ (c _ L) i (by omega) := by
  obtain ⟨G,hg⟩ := exists_vb_rank X.X 0
  obtain ⟨e⟩ := (SES.prod G L.toMod).left_rank_zero hg
  rw [← cls_equiv hb hx e (hg.prod (line_rank L)) (line_rank L), cls_add hb hx hg L,
    cls_zero, zero_add]

lemma pull_eval (a : ProjData X E n) (L : X.X.Line)
    {d : ℤ} (u : ∀ j : Fin n, H.g X (d-2*j.val))
    (s : X ⟶ a.P) (sec : s ≫ a.π = 𝟙 _) (hs : (s.hom.lineMap a.L).Isomorphic L) :
    H.pull s _ (H.pbfMap a.π n (c _ a.L) d u) =
      H.pbfMap (𝟙 X) n (c _ L) d u := by
  rw [H.pbfMap_apply, H.pbfMap_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hy := a.ok hb hx
  rw [hb.pull_cup hx hy, hb.toLaw.pull_pow hx hy, hb.pull hx hy, hb.iso hx hs,
    ← LinearMap.comp_apply (H.pull s _), ← hb.pull_comp hx hy hx, sec]

lemma kernel_value (he : E.VBOfRank (n+1)) (L : X.X.Line) (i : ℕ) :
    ∃ x : H.g X (2*i), ∀ {A : SheafM X.X} {j : A.Hom E} {p : E.Hom L.toMod},
      SES j p → ∀ (ha : A.VBOfRank n), cls hb hx ha i = x := by
  obtain ⟨a⟩ := exists_data hb hx he
  have hy := a.ok hb hx
  obtain ⟨D,hd,fiber⟩ := a.pb.univ.section_kernel he
  obtain ⟨u,hu⟩ := (hb.pbf hx hy a.π a.pb.family _).surjective (cls hb hy hd i)
  refine ⟨H.pbfMap (𝟙 X) _ (c _ L) _ u, ?_⟩
  intro A j p seq ha
  obtain ⟨s₀,sec,hs,h⟩ := fiber seq
  let s : X ⟶ a.P :=
    ⟨s₀, by rw [← a.π.over, ← Category.assoc, sec, Category.id_comp]⟩
  rw [← pull_cls hb hy hx s h hd ha, ← hu]
  exact pull_eval hb hx a L u s (SFT.Hom.ext sec) hs

lemma cls_ses_line (he : E.VBOfRank n) (hf : F.VBOfRank (n+1)) (L : X.X.Line)
    {j : E.Hom F} {p : F.Hom L.toMod} (seq : SES j p) (i : ℕ) :
    cls hb hx hf i = cls hb hx he i + H.pow _ (c _ L) i (by omega) := by
  obtain ⟨x,h⟩ := kernel_value hb hx (hf.prod (line_rank L)) L i
  rw [h (SES.prod F _) hf, ← h (seq.prod_left _) (he.prod (line_rank L)), cls_add]

public lemma cls_ses (he : E.VBOfRank n) (hf : F.VBOfRank (n+m)) (hg : G.VBOfRank m)
    {j : E.Hom F} {p : F.Hom G} (seq : SES j p) (i : ℕ) :
    cls hb hx hf i = cls hb hx he i + cls hb hx hg i := by
  induction m generalizing X with
  | zero =>
    obtain ⟨e⟩ := seq.right_rank_zero hg
    rw [cls_zero, add_zero (cls ..)]
    exact (cls_equiv hb hx e he hf i).symm
  | succ m ih =>
    obtain ⟨a⟩ := exists_data hb hx hg
    have hy := a.ok hb hx
    apply hb.toBundleFormula.pull_injective hx hy a.π (Nat.succ_pos m) a.pb.family
    rw [map_add,
      pull_cls hb hx hy _ (.pullMod a.π.hom _) hf (pullrk _ hf),
      pull_cls hb hx hy _ (.pullMod a.π.hom _) he (pullrk _ he),
      pull_cls hb hx hy _ (.pullMod a.π.hom _) hg (pullrk _ hg)]
    obtain ⟨K,hk,_,_,seq'⟩ := a.pb.univ.kernel hg
    obtain ⟨D,_,_,_,s,t⟩ := (seq.pullVB hg.vb a.π.hom).refine_right seq'
    have hd := t.rank_middle (pullrk _ he) hk
    erw [cls_ses_line hb hy hd (pullrk _ hf) a.L s,
         cls_ses_line hb hy hk (pullrk _ hg) a.L seq',
         ih hy (pullrk _ he) hd hk t]
    exact add_assoc ..

/-! ## Gluing on rank strata -/

attribute [local instance] os_local

omit hb hx

public lemma exists_stratum (X : SchFT k) {E : SheafM X.X} (he : E.VB) (n : ℕ) :
    ∃ (T : SchFT k) (t : T ⟶ X), IsOpenImmersion t.hom ∧ IsProjective t.hom ∧
      Set.range t.hom = {x | rk E x = n} ∧ (t.hom.map𝒪.pullMod E).VBOfRank n := by
  have cl : IsClopen {x | rk E x = n} :=
    (isClopen_discrete ({n} : Set ℕ)).preimage (rk_continuous he)
  let U : X.X.Opens := ⟨_,cl.isOpen⟩
  have : IsClosedImmersion U.ι :=
    .of_isPreimmersion _ (by rw [Scheme.Opens.range_ι]; exact cl.isClosed)
  have : IsSFT U.ι := {}
  refine ⟨⟨U, U.ι ≫ X.π⟩, ⟨U.ι,rfl⟩, inferInstanceAs (IsOpenImmersion U.ι),
    IsProjective.of_isClosedImmersion U.ι, Scheme.Opens.range_ι U, ?_⟩
  refine ModSh.vbOfRank_iff_vb_finrank.mpr ⟨pullvb U.ι he, fun x =>
    (rk_pull he (U.ι.map𝒪.isBC_unitMod _) x).trans x.2⟩

structure Cover (X : SchFT k) (E : SheafM X.X) where
  T : Set.range (rk E) → SchFT k
  t : ∀ n, T n ⟶ X
  part : Partition (fun n => (t n).hom)
  proj (n : _) : IsProjective (t n).hom
  ran (n : _) : Set.range (t n).hom = {x | rk E x = n.val}
  rank (n : _) : ((t n).hom.map𝒪.pullMod E).VBOfRank n.val

lemma exists_cover (he : E.VB) : Nonempty (Cover X E) := by
  choose T t op proj ran rank using
    fun n : Set.range (rk E) => exists_stratum X he n.val
  refine ⟨⟨T,t,⟨op,?_⟩,proj,ran,rank⟩⟩
  intro x
  simp only [ran, Set.mem_ofPred]
  exact ⟨⟨_,x,rfl⟩,rfl,fun _ h => Subtype.ext h.symm⟩

lemma finiteRange (he : E.VB) : Finite (Set.range (rk E)) :=
  (isCompact_range (rk_continuous he)).finite_of_discrete

include hb hx

lemma Cover.ok (u : Cover X E) (n : _) : good (u.T n) :=
  letI := u.part.isOpenImmersion n
  letI := u.proj n
  hb.stable hx (u.t n)

public lemma detect_rank (he : E.VB) {d} {x y : H.g X d}
    (test : ∀ (Y) (_ : good Y) (f : Y ⟶ X) [Smooth f.hom] [IsProjective f.hom]
      (n : ℕ), (f.hom.map𝒪.pullMod E).VBOfRank n → H.pull f _ x = H.pull f _ y) :
    x = y := by
  have := finiteRange he
  obtain ⟨u⟩ := exists_cover (X := X) he
  apply (hb.partition hx (u.ok hb hx) u.t u.part d).injective
  funext n
  have := u.part.isOpenImmersion n
  have := u.proj n
  exact test _ (u.ok hb hx n) _ _ (u.rank n)

lemma empty_eq [IsEmpty X.X] {d} (x y : H.g X d) : x = y := by
  refine (hb.partition (ι := Empty) hx
    (U := Empty.elim) (fun i => i.elim) (fun i => i.elim)
    ⟨fun i => i.elim,fun x => isEmptyElim x⟩ d).injective ?_
  exact funext fun i => i.elim

lemma exists_glue (he : E.VB) (i : ℕ) :
    ∃ x : H.g X (2*i), ∀ {Y} (hy : good Y) (f : Y ⟶ X) {E' : SheafM Y.X}
      (_ : SheafPull f.hom E E') {n} (he' : E'.VBOfRank n),
      H.pull f _ x = cls hb hy he' i := by
  have := finiteRange he
  obtain ⟨u⟩ := exists_cover (X := X) he
  obtain ⟨x,h⟩ := (hb.partition hx (u.ok hb hx) u.t u.part _).surjective
    (fun n => cls hb (u.ok hb hx n) (u.rank n) i)
  refine ⟨x,?_⟩
  intro Y hy f E' hf n he'
  cases isEmpty_or_nonempty Y.X
  · exact empty_eq hb hy ..
  rename_i hn
  have val (y : Y.X) : rk E (f.hom y) = n :=
    let ⟨_,v⟩ := hf
    (rk_pull he v y).symm.trans (he'.finrank y)
  let j : Set.range (rk E) := ⟨n,_,val hn.some⟩
  have sub : Set.range f.hom ⊆ Set.range (u.t j).hom := by
    rw [u.ran]; rintro _ ⟨y,rfl⟩; exact val y
  have := u.part.isOpenImmersion j
  obtain ⟨g,hg⟩ : ∃ g, f = g ≫ u.t j :=
    ⟨⟨IsOpenImmersion.lift _ _ sub, by
        rw [← (u.t j).over, IsOpenImmersion.lift_fac_assoc, f.over]⟩,
      SFT.Hom.ext (IsOpenImmersion.lift_fac _ _ sub).symm⟩
  have eq : H.pull (u.t j) _ x = cls hb (u.ok hb hx j) (u.rank j) i := congrFun h j
  rw [hg] at hf ⊢
  rw [hb.pull_comp hy (u.ok hb hx j) hx, LinearMap.comp_apply, eq]
  exact pull_cls hb _ hy g (.of_comp hf (.pullMod _ E)) _ he' i

def glue (he : E.VB) (i : ℕ) := (exists_glue hb hx he i).choose

lemma glue_uniform (he : E.VBOfRank n) (i : ℕ) :
    glue hb hx he.vb i = cls hb hx he i := by
  have h := (exists_glue hb hx he.vb i).choose_spec hx (𝟙 X) (.id E) he
  rw [hb.pull_id hx, LinearMap.id_apply] at h
  exact h

lemma pull_glue (f : Y ⟶ X) (he : E.VB) (i : ℕ) :
    H.pull f _ (glue hb hx he i) = glue hb hy (pullvb f.hom he) i := by
  apply detect_rank hb hy (pullvb f.hom he)
  intro Z hz g _ _ n e
  rw [← LinearMap.comp_apply, ← hb.pull_comp hz hy hx]
  exact ((exists_glue hb hx he i).choose_spec hz (g ≫ f)
      ((SheafPull.pullMod g.hom _).comp (.pullMod f.hom E)) e).trans
    ((exists_glue hb hy (pullvb f.hom he) i).choose_spec hz g (.pullMod _ _) e).symm

lemma glue_ses (he : E.VB) (hf : F.VB) (hg : G.VB)
    {j : E.Hom F} {p : F.Hom G} (seq : SES j p) (i : ℕ) :
    glue hb hx hf i = glue hb hx he i + glue hb hx hg i := by
  apply detect_rank hb hx he
  intro Y hy f _ _ n e
  apply detect_rank hb hy (pullvb f.hom hg)
  intro Z hz g _ _ m e'
  have s := (seq.pullVB hg f.hom).pullVB (pullvb f.hom hg) g.hom
  have a := pullrk g.hom e
  have b := s.rank_middle a e'
  simp only [map_add, pull_glue hb hx hy, pull_glue hb hy hz]
  rw [glue_uniform hb hz b, glue_uniform hb hz a, glue_uniform hb hz e']
  exact cls_ses hb hz a b e' s i

/-- Raw Newton class constructed via traces & gluing. -/
public def power (i : ℕ) : K0 X.X →+ H.g X (2*i) :=
  KGroup.lift (fun _ h => glue hb hx h i)
    (fun seq he hf hg => glue_ses hb hx he hf hg seq i)

lemma power_mk (he : E.VB) (i : ℕ) :
    power hb hx i (K0.mk he) = glue hb hx he i :=
  KGroup.lift_mk ..

public lemma power_uniform (he : E.VBOfRank n) (i : ℕ) :
    power hb hx i (K0.mk he.vb) = cls hb hx he i := by
  rw [power_mk, glue_uniform hb hx he]

public lemma power_line (L : X.X.Line) (i : ℕ) :
    power hb hx i (K0.line L) = H.pow _ (c _ L) i (by omega) := by
  rw [K0.line, power_uniform hb hx (line_rank L), cls_line]

public lemma pull_power (f : Y ⟶ X) (i : ℕ) (x : K0 X.X) :
    H.pull f _ (power hb hx i x) = power hb hy i (K0.pull f.hom x) := by
  induction x using KGroup.induction with
  | zero => simp
  | add _ _ ha hb => simp [ha,hb]
  | neg _ h => simp [h]
  | mk E he =>
    change H.pull f _ (power hb hx i (K0.mk he)) = _
    rw [power_mk, pull_glue hb hx hy, ← power_mk, ← K0.pull_mk]

public lemma rootGraph_sound (i : ℕ) (x : K0 X.X × H.g X (2*i))
    (mem : x ∈ H.rootGraph c X i) :
    power hb hx i x.1 = x.2 := by
  induction mem using AddSubgroup.closure_induction with
  | mem x h =>
    obtain ⟨L,rfl⟩ := h
    exact power_line hb hx L i
  | zero => exact map_zero _
  | add _ _ _ _ ih ih' => simp [ih,ih']
  | neg _ _ ih => simp [ih]

public lemma isPsum (i : ℕ) : H.IsPsum c X i (power hb hx i) := by
  intro T t _ _ x y h
  rw [pull_power hb hx (hb.stable hx t)]
  exact rootGraph_sound hb _ i _ h

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Newton
