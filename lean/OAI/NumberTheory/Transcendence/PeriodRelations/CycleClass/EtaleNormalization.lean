module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport.PrimeClass
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Point
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ZeroCycles

import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Ideal.Vanishing

/-!
# Symbol normalization by slices

Work with étale cycle classes defined by local symbols. Cut an arbitrary
prime transversely down to points. The sum of the resulting point classes
is the prime class times a power of the hyperplane class. This holds
integrally as well as at any finite level.

And slicing the diagonal class gives the point class.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

namespace OAI.NumberTheory.Transcendence.PeriodRelations

/-! ### Restricting to a patch at each point -/

namespace EtaleSupport

variable {R : Type} [CommRing R] {X : Scheme.{0}} {S : Set X} {i : ℤ}

lemma pull_empty {Y : Scheme.{0}} (j : Y ⟶ X) {T : Set Y}
    (h : j ⁻¹' S ⊆ T) (h' : j ⁻¹' S ⊆ (∅ : Set Y)) (x : H R S i) :
    pull j h x = 0 := by
  rw [← incl_pull j h' (Set.empty_subset T) x, (subsingleton_empty R i).elim (pull j h' x) 0, map_zero]

lemma sum_local (h : IsClosed S) [Fintype S]
    (v : ∀ x : S, H R (closure {x.val}) i) (a : H R S i)
    (hc : ∀ x : S, IsClosed ({x.val} : Set X))
    (hl : ∀ x : S, ∃ (U : Scheme.{0}) (j : U ⟶ X) (_ : IsOpenImmersion j)
      (_ : x.val ∈ Set.range j)
      (_ : ∀ y : U, j y ∈ S → j y = x.val),
      pull j .rfl a =
        pull j (Set.preimage_mono (closure_minimal (Set.singleton_subset_iff.mpr x.property) h))
          (v x)) :
    forget a = ∑ x, forget (v x) := by
  choose U j hj hr hu he using hl
  have uniq (p : X.GeomPt) (hp : p.center ∈ S) : Subsingleton (Σ x, p.Lift (j x)) := by
    have e (x) (t : p.Lift (j x)) : p.center = x.val := by
      obtain ⟨y,hy⟩ := (p.nonempty_lift_iff (j x)).mp ⟨t⟩
      exact hy ▸ hu x y (hy ▸ hp)
    refine ⟨?_⟩
    rintro ⟨x,t⟩ ⟨z,u⟩
    obtain rfl := Subtype.ext ((e x t).symm.trans (e z u))
    congr 1
    exact Subsingleton.elim ..
  have hs (x : S) : closure {x.val} ⊆ S :=
    closure_minimal (Set.singleton_subset_iff.mpr x.property) h
  have : a = ∑ x, incl (hs x) (v x) := by
    apply (partition R S j (fun _ => rfl) uniq h
      (fun x hx => ⟨_,hr ⟨x,hx⟩⟩) i).1
    refine funext fun x => ?_
    beta_reduce
    rw [map_sum,Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · rw [pull_incl,he]
    intro z _ hz
    rw [pull_incl,pull_empty]
    intro y hy
    have e : j x y = z.val := (hc z).closure_eq.le hy
    exact hz (Subtype.ext (e.symm.trans (hu x y (hs z hy))))
  rw [this,map_sum]
  exact Finset.sum_congr rfl (fun _ _ => forget_incl ..)

end EtaleSupport

namespace CycleClass

open EtaleSupport SFT

variable {k : Type} [Field k] {X Y : SchFT k} {x : X.X} {r b d n : ℕ}

namespace MultiCut

variable {L : X.X.Line} (c : MultiCut x L b)

/-! ### Geometry of good cuts -/

/-- Cut conditions used in comparing the classes at x. -/
structure SymbolCut (r : ℕ) : Prop where
  reduced : AlgebraicGeometry.IsReduced c.I.subscheme
  patch : ∃ (U : Scheme.{0}) (j : U ⟶ X.X) (_ : IsOpenImmersion j)
    (_ : (c.I.support : Set X.X) ⊆ Set.range j)
    (_ : Smooth (((pointIdeal x).comap j).subschemeι ≫ j ≫ X.π))
    (f : Fin r → Γ(U, ⊤)), Cuts f ((pointIdeal x).comap j)

lemma symbolCut_exists [IsAlgClosed k] [Cutting] (hp : SP X) (x : X.X)
    (ha : L.IsVeryAmple X.π) :
    ∃ c : MultiCut x L (dimZ X x), 0 < c.degree ∧ c.SymbolCut (cod X x) := by
  have := hp.1
  have := hp.2
  obtain ⟨U,j,hj,hx,I,f,hsm,e,hf,_⟩ := test_patch X.π (coheight_eq X x)
  obtain rfl : (pointIdeal x).comap j = I := by
    have := Smooth.isReduced (I.subschemeι ≫ j ≫ X.π)
    rw [pointIdeal, comap_vanishingIdeal_of_open]
    exact Eq.trans (congrArg vanishingIdeal (SetLike.coe_injective e.symm)) (vanishingIdeal_support_of_reduced I)
  obtain ⟨c,hc,hne,hred⟩ := Cutting.section_exists (IsProjective.isProper _) ha (height_eq X x)
    (U := ⟨_,j.isOpenEmbedding.isOpen_range⟩) hx
  exact ⟨c,c.degree_pos hne,hred,U,j,hj,hc,hsm,f,hf⟩

lemma symbol_patch (h : c.SymbolCut r) {y} (hy : y ∈ c.I.support) :
    ∃ (U : Scheme.{0}) (j : U ⟶ X.X) (_ : IsOpenImmersion j) (_ : y ∈ Set.range j)
      (_ : ∀ t, j t ∈ c.I.support → j t = y)
      (_ : Smooth (((pointIdeal x).comap j).subschemeι ≫ j ≫ X.π))
      (f : Fin r → Γ(U, ⊤)) (u : U.Rawˣ),
      Cuts f ((pointIdeal x).comap j) ∧ (j.lineMap L).Reg u.val := by
  let S := (c.I.support : Set X.X) \ {y}
  have hs : IsClosed S := by
    rw [← Set.biUnion_of_singleton S]
    exact c.finite.sdiff.isClosed_biUnion (fun z hz => c.closed _ hz.1)
  obtain ⟨u,hu⟩ := L.exists_frame y
  obtain ⟨W,hyW,hW⟩ := hu.exists_regOn
  obtain ⟨U,j,_,hj,_,f,hf⟩ := h.patch
  let V : U.Opens := ⟨j ⁻¹' (Sᶜ ∩ W), (hs.isOpen_compl.inter W.isOpen).preimage j.continuous⟩
  let i := V.ι ≫ j
  refine ⟨_, i, inferInstance, ?_, ?_, ?_, (fun l => V.ι.appTop (f l)),
    Units.map i.rawMap.toMonoidHom u, ?_, fun t => LineBundle.RegAt.pull i t (hW t.2.2)⟩
  · obtain ⟨z,rfl⟩ := hj hy
    exact ⟨⟨z,(fun h => h.2 rfl),hyW⟩,rfl⟩
  · exact fun t ht => by_contra fun hne => t.2.1 ⟨ht,hne⟩
  · rw [show i = V.ι ≫ j from rfl, comap_comp, Category.assoc]
    exact restrict_smooth _ _ _
  · rw [show i = V.ι ≫ j from rfl, comap_comp]
    exact hf.map _

lemma symbol_support : closure {x} ∩ common c.s ⊆ (c.I.support : Set X.X) := by
  intro y hy
  rw [SetLike.mem_coe, mem_support_iff_stalk_le, c.stalk, sup_le_iff, Ideal.span_le,
    ← mem_support_iff_stalk_le, support_pointIdeal]
  refine ⟨hy.1,?_⟩
  rintro _ ⟨i,rfl⟩
  exact fun hu => (Set.mem_iInter.mp hy.2 i) ((c.reg i).mem_unitOpen.mpr hu)

lemma cut_equations {U : Scheme.{0}} (j : U ⟶ X.X) {f : Fin r → Γ(U, ⊤)}
    (hf : Cuts f ((pointIdeal x).comap j))
    (u : U.Rawˣ) (hu : (j.lineMap L).Reg u.val) :
    ∃ g : Fin b → Γ(U, ⊤),
      (∀ i, j.rawMap (c.s i) = raw U (g i) * u.val) ∧
      Cuts (Fin.append f g) (c.I.comap j) := by
  have h (i) : U.RegOn ((⊤ : U.Opens) : Set U) (u⁻¹.val * j.rawMap (c.s i)) :=
    fun t _ => (hu t).frame_iff'.mp ((c.reg i).pull _ t)
  refine ⟨fun i => (h i).sectionOf,fun i => ?_,cuts_iff.mpr fun t => ?_⟩
  · rw [show raw U (h i).sectionOf = _ from
      funext (fun t => (h i).germOs_sectionOf t trivial),mul_comm _ u.val,Units.mul_inv_cancel_left]
  rw [stalk_comap,c.stalk,Ideal.map_sup, ← stalk_comap, hf.stalk, Ideal.map_span]

  refine eq_of_forall_ge_iff fun I => ?_
  rw [← Set.range_comp]
  simp only [sup_le_iff, Ideal.span_le, Set.range_subset_iff, SetLike.mem_coe,
    Fin.forall_fin_add, Fin.append_left, Fin.append_right]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  erw [(h i).germOs_sectionOf t trivial]
  exact (I.unit_mul_mem_iff_mem (Pi.isUnit_iff.mp u⁻¹.isUnit t)).symm

lemma SymbolCut.smooth [IsAlgClosed k] (h : c.SymbolCut r) :
    Smooth (c.I.subschemeι ≫ X.π) := by
  have := h.reduced
  rw [Scheme.Hom.smooth_iff_forall_smoothAt]
  intro t
  apply Scheme.Hom.smoothAt_of_isMax
  intro u hu
  exact c.I.subschemeι.le_iff_of_isPreimmersion.mp
    ((c.maximal ((c.I.range_subschemeι).le ⟨t,rfl⟩)).2 (c.I.range_subschemeι.le ⟨u,rfl⟩)
      (c.I.subschemeι.le_iff_of_isPreimmersion.mpr hu))

abbrev ptSet : Set X.X := c.I.support

lemma symbol_card [Fintype c.ptSet] (h : c.SymbolCut r) :
    Fintype.card c.ptSet = c.degree := by
  have := h.reduced
  have e : c.degree = ∑ _y ∈ c.points, (1 : ℕ) := by
    refine Finset.sum_congr rfl (fun y hy => ?_)
    rw [colength_eq_one (c.maximal ((c.mem_points y).mp hy))]
    rfl
  rw [e,Finset.sum_const,smul_eq_mul,mul_one]
  simp [points,ptSet]

lemma pt_cod (hd : SmoothOfRelativeDimension d X.π) (y : c.ptSet) :
    Order.coheight y.val = d :=
  closed_cod hd (c.closed y.val y.property)

/-! ### Symbol cut formula -/

variable [IsAlgClosed k] [LocalEtaleClass] (z : KummerRoot n k)

lemma pull_symbol_eq [Smooth X.π] (hx : Order.coheight x = r)
    {U : Scheme.{0}} (j : U ⟶ X.X) [IsOpenImmersion j] (I : U.IdealSheafData)
    [Smooth (I.subschemeι ≫ j ≫ X.π)]
    (h : (I.support : Set U) = j ⁻¹' closure {x})
    {f : Fin r → Γ(U, ⊤)} (hf : Cuts f I)
    {S} (hs : j ⁻¹' closure {x} ⊆ S) :
    pull j hs (etale.supported z X r x) =
      symbol (z.sp.pull (j ≫ X.π)) f ((hf.locus_eq.trans h).le.trans hs) := by
  rw [← incl_pull j h.ge (h.le.trans hs),
    etale.normalized z X r x hx j I h f hf hf.locus_eq, incl_symbol]

local notation "E" => etale k (ZMod n)

lemma etale_cut [Fintype c.ptSet]
    (hd : SmoothOfRelativeDimension (r+b) X.π) (hx : Order.coheight x = r)
    (h : c.SymbolCut r) :
    (E).cup X (by omega)
      (etale.cl z X r (.prime x hx))
      ((E).pow X (etale.c1 z X L) b (mul_comm _ _)) =
    ∑ y : c.ptSet, etale.cl z X (r+b) (.prime y.val (c.pt_cod hd y)) := by
  have := SmoothOfRelativeDimension.smooth (r+b) X.π
  have := h.smooth c
  simp only [etale.cl_prime]
  let v := cup (k := (2*↑(r+b) : ℤ)) (by omega) c.symbol_support
    (etale.supported z X r x)
    (EtaleSupport.sections (z.sp.pull X.π) L c.s .rfl)
  refine Eq.trans ?_ (sum_local (S := c.ptSet) c.I.support.isClosed
    (fun y => etale.supported z X (r+b) y.val) v
    (fun y => c.closed y.val y.property) ?_)
  · unfold v
    rw [forget_cup,forget_sections X _ L c.reg]
    rfl
  intro y
  obtain ⟨U,j,_,hj,uniq,_,f,u,hf,hu⟩ := c.symbol_patch h y.property
  obtain ⟨g,e,hg⟩ := c.cut_equations j hf u hu
  have := restrict_smooth X.π c.I j
  have sx : (((pointIdeal x).comap j).support : Set U) = j ⁻¹' closure {x} := by
    rw [support_pull,support_pointIdeal]
    rfl

  have sy : ((c.I.comap j).support : Set U) = j ⁻¹' closure {y.val} := by
    rw [support_pull,(c.closed _ y.property).closure_eq]
    exact Set.Subset.antisymm (fun t => uniq t)
      (Set.preimage_mono (Set.singleton_subset_iff.mpr y.property))
  have lf := hf.locus_eq.trans sx
  have lg := common_eq c.reg j g u e
  have sub : (j ⁻¹' closure {x}) ∩ (j ⁻¹' common c.s) ⊆ j ⁻¹' c.ptSet :=
    Set.preimage_mono c.symbol_support
  refine ⟨U,j,inferInstance,hj,uniq,?_⟩
  rw [pull_symbol_eq z (c.pt_cod hd y) j _ sy hg,
    symbol_append _ _ _ lf.le lg.le sub]
  unfold v
  rw [pull_cup _ _ _ _ .rfl .rfl sub,
    pull_symbol_eq z hx j _ sx hf, pull_sections _ c.reg j g u hu e _ _ lg.le,
    ← KummerRoot.pull_comp]

end MultiCut

/-! ### More finite-level identities -/

namespace etale

variable [IsAlgClosed k] [Smooth X.π] [Smooth Y.π] (z : KummerRoot n k)

local notation "E" => etale k (ZMod n)

lemma unit_prime [LocalEtaleClass] (g : GenPt x) :
    cl z X 0 (.prime x g.coe_zero) = (E).one X := by
  rw [cl_prime]
  have eq : EtaleSupport.full (show closure {x} = Set.univ from g) ((E).one X) =
      supported z X 0 x := by
    erw [← normalized_iff z X 0 x g.coe_zero]
    intro U j _ I _ h f _ hl
    erw [pull_full,symbol_zero,one_eq,Et.pullH_constClass]
  rw [← eq]
  exact forget_full ..

lemma prime_open [LocalEtaleClass] (f : X ⟶ Y) [IsOpenImmersion f.hom]
    (hx : Order.coheight x = r) (hy : Order.coheight (f.hom x) = r) :
    (E).pull f (2*r) (cl z Y r (.prime (f.hom x) hy)) =
      cl z X r (.prime x hx) := by
  have e := closure_preimage f.hom x
  have eq : pull f.hom e.le (supported z Y r (f.hom x)) = supported z X r x := by
    rw [← normalized_iff z X r x hx]
    intro U j _ I _ h s hs hl
    have h' : (I.support : Set U) = (j ≫ f.hom) ⁻¹' closure {f.hom x} := by
      rw [h, ← e]; rfl
    have : Smooth (I.subschemeι ≫ (j ≫ f.hom) ≫ Y.π) := by
      rwa [Category.assoc,f.over]
    rw [pull_pull,normalized z Y r _ hy _ I h' s hs hl,
      Category.assoc,f.over]
  rw [cl_prime,cl_prime,← eq,forget_pull]
  rfl

variable [EtaleBundleFormula] [EtHomotopy] [EtIntegralBC.{1}]

lemma prime_regular (f : X ⟶ Y) {y : Y.X}
    (hx : Order.coheight x = r) (hy : Order.coheight y = r)
    (I : X.X.IdealSheafData) (J : Y.X.IdealSheafData)
    [Smooth (I.subschemeι ≫ X.π)] [Smooth (J.subschemeι ≫ Y.π)]
    (ix : (I.support : Set X.X) = closure {x}) (jy : (J.support : Set Y.X) = closure {y})
    (sq : J.comap f.hom = I) :
    (E).pull f (2*r) (cl z Y r (.prime y hy)) = cl z X r (.prime x hx) := by
  have e : f.hom ⁻¹' closure {y} ⊆ closure {x} := by
    rw [← jy, ← support_pull,sq,ix]
  rw [cl_prime,cl_prime,supported_eq z _ hy _ jy,supported_eq z _ hx _ ix,
    ← (regular_prime Y.π J hy jy).pull_fundamental z jy f.hom f.over sq
      (regular_prime X.π I hx ix) ix e,
    forget_pull]
  rfl

omit [Smooth X.π] in
lemma prime_slice (hp : PC X d) (g : GenPt x) (s : Sect X)
    (hx : Order.coheight ((dbl X).hom x) = d)
    (hs : Order.coheight (s.hom (basePt k)) = d) :
    (E).pull (slice X s) (2*d)
      (cl z (SFT.prod X X) d (.prime _ hx)) =
    cl z X d (.prime _ hs) := by
  have := hp.sp.1
  have := hp.sp.reduced
  have := (hp.sp.prod hp.sp).1
  have := sect_closed s
  have := dbl_closed X
  have : MorphismProperty.RespectsIso @Smooth.{0} :=
    MorphismProperty.RespectsIso.mk _
      (fun _ _ hf => by infer_instance)
      (fun _ _ hf => by infer_instance)
  have := property_ker (@Smooth) s (base_pc k).sp.1
  have := property_ker (@Smooth) (dbl X) hp.sp.1
  refine prime_regular z _ hs hx _ _ ?_ ?_ (ker_of_closed_pullback (slice_square s)).symm
  · rw [← point_ker_sect,support_pointIdeal]; rfl
  · rw [← point_ker _ g,support_pointIdeal]; rfl

end etale

end CycleClass

end OAI.NumberTheory.Transcendence.PeriodRelations
