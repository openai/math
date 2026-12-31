module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Functions

/-!
# Ordinary ideals and opens

Compatibility of the testwise definitions `Display.Eqn`, `Patch`
with local definitions in the ringed topos (`fc:topos:opens`),
expressed concretely via predicates on tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display

open CategoryTheory PrimeSpectrum

variable {k : Type} [CommRing k] {D : Display k} {X Y : D.Test}
universe w

/-- A condition on sections which is local and determines at most one
section has solutions if locally soluble. -/
private theorem exists_of_local [IsSite D] (F : D.Testᵒᵖ ⥤ Type w)
    (hf : Presheaf.IsSheaf D.J F) (P : ∀ X, SAt F X → Prop)
    (pull : ∀ {X x}, P X x → ∀ {Y} (f : Y ⟶ X), P Y (rsec F f x))
    (loc : ∀ {X x}, Locally X (fun Y f => P Y (rsec F f x)) → P X x)
    (unique : ∀ {X x y}, P X x → P X y → x = y)
    (h : Locally X (fun Y _ => ∃ y, P Y y)) : ∃ x, P X x := by
  obtain ⟨c,hc⟩ := h.vcover
  choose y hy using hc
  obtain ⟨x,e,_⟩ := c.covering.glues hf y (fun _ _ _ _ _ _ =>
    unique (pull (hy _) _) (pull (hy _) _))
  refine ⟨x, loc (c.covering.locally fun i Z g => ?_)⟩
  rw [rsec_comp, e]
  exact pull (hy i) g

section Equations

local notation:max "cf " f:max => coeff (baseMap f)

/-- Given ideals `I X` of sections of the structure sheaf, they form an
ideal subsheaf locally generated, i.e. locally an image of a sum of
copies of the structure sheaf. At a test where this holds we can use all
sections of that ideal on the test as generating family. -/
structure IsOrdinary (I : (X : D.Test) → Ideal X.base.unop) : Prop where
  pull {X Y : D.Test} (f : Y ⟶ X) {x} : x ∈ I X → cf f x ∈ I Y
  loc {X : D.Test} {x} : Locally X (fun Y f => cf f x ∈ I Y) → x ∈ I X
  generate (X : D.Test) : Locally X (fun Y _ => ∀ {Z} (g : Z ⟶ Y), ∀ z ∈ I Z,
    Locally Z (fun _ h => cf h z ∈ (I Y).map (cf (h ≫ g))))

private theorem im_comp {Z : D.Test} (h : Z ⟶ Y) (g : Y ⟶ X) (I) :
    Ideal.map (cf (h ≫ g)) I = (I.map (cf g)).map (cf h) := by
  rw [baseMap_comp, map_coeff_comp]

variable [IsSite D]

theorem Eqn.ordinary (I : D.Eqn) : IsOrdinary I.on where
  pull f _ hx := I.map f ▸ Ideal.mem_map_of_mem _ hx
  loc e := Locally.ideal_mem (e.mono (fun _ _ h => by rw [I.map]; exact h))
  generate _ := Locally.all fun _ _ _ g z hz => Locally.all fun _ h => by
    rw [im_comp, I.map]
    exact Ideal.mem_map_of_mem _ hz

theorem IsOrdinary.eqn {I} (h : IsOrdinary (D := D) I) :
    ∃ J : D.Eqn, J.on = I := by
  let P (X) (j : Ideal X.base.unop) :=
    ∀ {Y} (g : Y ⟶ X), j.map (cf g) = I Y
  have self (X j) (e : P X j) : j = I X := by
    simpa using e (𝟙 X)
  suffices ∀ X, ∃ j, P X j by
    refine ⟨⟨I, fun {X Y} f => ?_⟩, rfl⟩
    obtain ⟨j,e⟩ := this Y
    rw [← self Y j e]
    exact e f
  intro X
  apply exists_of_local _ D.isSheaf_ideals P
  · intro _ _ e _ f _ g
    exact (im_comp g f _).symm.trans (e _)
  · intro X j e Y g
    have t : Locally Y (fun Z a => ((j : Ideal _).map (cf g)).map (cf a) = I Z) :=
      (e.pull g).mono fun Z a k => (im_comp a g _).symm.trans (self _ _ k)
    apply le_antisymm
    · exact fun y hy => h.loc (t.mono fun _ _ k => k ▸ Ideal.mem_map_of_mem _ hy)
    · exact fun y hy => Locally.ideal_mem (t.mono fun _ _ k => k.symm ▸ h.pull _ hy)
  · exact fun e d => (self _ _ e).trans (self _ _ d).symm
  · refine (h.generate X).mono fun Y _ k => ⟨I Y, fun g => le_antisymm ?_ ?_⟩
    · exact Ideal.map_le_iff_le_comap.mpr fun _ => h.pull g
    · exact fun z hz => Locally.ideal_mem ((k g z hz).mono fun _ a v => (im_comp a g _) ▸ v)

end Equations

section Opens

/-- A sub-terminal, locally a union of invertibility loci. -/
structure IsLocus (P : D.Test → Prop) : Prop where
  pull {X Y : D.Test} (f : Y ⟶ X) : P X → P Y
  loc {X : D.Test} : Locally X (fun Y _ => P Y) → P X
  union_units (X : D.Test) :
    Locally X fun Y _ => ∃ s : Set Y.base.unop, ∀ {Z} (g : Z ⟶ Y),
      P Z ↔ Locally Z fun _ h => ∃ a ∈ s, IsUnit (coeff (baseMap (h ≫ g)) a)


private theorem affD_surj (T : Aff k) (U : affOpen T) :
    ∃ I, affD I = U := by
  refine ⟨vanishingIdeal (U : Set T.space)ᶜ, SetLike.coe_injective ?_⟩
  rw [coe_affD, zeroLocus_vanishingIdeal_eq_closure,
    U.isOpen.isClosed_compl.closure_eq, compl_compl]

private theorem rad_inf {ι : Type} [Finite ι] {T : Aff k} (I : ι → Ideal T.unop) :
    (⨅ i, I i).radical = ⨅ i, (I i).radical := by
  classical
  suffices ∀ s : Finset ι,
      (⨅ i ∈ s, I i).radical = ⨅ i ∈ s, (I i).radical by
    let inst := Fintype.ofFinite ι
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => rw [Finset.iInf_insert, Ideal.radical_inf, Finset.iInf_insert, ih]

private def openBase (k : Type) [CommRing k] : (Aff k)ᵒᵖ ⥤ Type where
  obj S := affOpen S.unop
  map f := ↾(preimage f.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

variable [IsSite D]

private theorem openBase_sheaf : Presheaf.IsSheaf D.J (D.pullBase (openBase k)) := by
  rw [isSheaf_iff_basic]
  intro X c x hx
  change ∀ i, affOpen (c.Y i).base at x
  choose I hI using fun i => affD_surj _ (x i)
  let J := ⨅ i, Ideal.comap (coeff (baseMap (c.f i))) (I i)
  have eqn (i) : preimage (baseMap (c.f i)) (affD J) = x i := by
    rw [← hI, preimage_affD]
    apply le_antisymm (affD_mono (Ideal.map_le_iff_le_comap.mpr (iInf_le _ i)))
    unfold J
    rw [affD_le_iff, (c.vflat i).flat.map_iInf, rad_inf]
    refine le_iInf fun j => ?_
    obtain ⟨Z,p,q,_,sq,h⟩ := (c.vflat j).exists_square (c.f i)
    rw [(c.vflat i).flat.map_comap h, ← Ideal.comap_radical,
      ← Ideal.map_le_iff_le_comap, ← affD_le_iff, ← preimage_affD,
      ← preimage_affD, hI, hI]
    exact le_of_eq (hx i j _ p q sq.w)
  refine ⟨affD J, eqn, fun U e => ?_⟩
  have joint := c.covering.joint
  change affOpen X.base at U
  change U = affD J
  change ∀ i, preimage _ U = x i at e
  exact le_antisymm (joint.open_le fun i => ((e i).trans (eqn i).symm).le)
    (joint.open_le fun i => ((e i).trans (eqn i).symm).ge)

private theorem span_top_iff (s : Set X.base.unop) (f : Y ⟶ X) :
    preimage (baseMap f) (affD (Ideal.span s)) = ⊤ ↔
      Locally Y (fun _ h => ∃ a ∈ s, IsUnit (coeff (baseMap (h ≫ f)) a)) := by
  constructor
  · rw [preimage_affD,affD_eq_top_iff,Ideal.map_span]
    intro he
    obtain ⟨t,sub,top⟩ := Ideal.span_eq_top_iff_finite _ |>.mp he
    choose Z g hg p using fun i : t => exists_principal i.1
    let c : BasicCover Y := {
      ι := t
      Y := Z
      f := g
      cartesian := hg
      basic := Or.inl ⟨Subtype.val, by simpa using top, p⟩
    }
    refine c.covering.locally (fun i _ h => ?_)
    obtain ⟨a,ha,e⟩ := sub i.2
    refine ⟨a,ha,?_⟩
    rw [baseMap_comp,baseMap_comp]
    change IsUnit (coeff (baseMap h) (coeff (baseMap (g i)) (coeff (baseMap f) a)))
    rw [e]
    exact ((hits_basic_iff ..).mp (p i).hits).map _
  · intro hh
    refine top_unique (Locally.open_le (hh.mono ?_))
    rintro _ h ⟨a,ha,u⟩
    rw [← preimage_comp, ← baseMap_comp]
    exact fun _ _ => basicOpen_le_affD (Ideal.subset_span ha) ((hits_basic_iff ..).mpr u trivial)

/-- Truth that the test lies in this open. -/
def Patch.truth (U : D.Patch) (X : D.Test) : Prop := U.on X = ⊤

theorem Patch.isLocus (U : D.Patch) : IsLocus U.truth where
  pull f h := by
    rw [truth, ← U.map f, h]
    rfl
  loc h := top_unique (Locally.open_le (h.mono fun _ _ e => by rw [U.map, e]; exact le_top))
  union_units _ := Locally.all fun Y _ => by
    obtain ⟨I,q⟩ := affD_surj _ (U.on Y)
    refine ⟨I, fun g => ?_⟩
    rw [← span_top_iff, Ideal.span_eq, q, U.map]
    rfl

theorem open_le_slots {U V : affOpen X.base}
    (h : ∀ {Y} (f : Y ⟶ X), preimage (baseMap f) U = ⊤ → preimage (baseMap f) V = ⊤) :
    U ≤ V := by
  obtain ⟨I,rfl⟩ := affD_surj _ U
  intro x hx
  have : ∃ a ∈ I, a ∉ x.asIdeal := by
    by_contra! e
    exact hx e
  obtain ⟨a,ha,g⟩ := this
  obtain ⟨Y,f,_,p⟩ := exists_principal a
  obtain ⟨y,rfl⟩ : x ∈ Set.range (spaceMap (baseMap f)) := p.space_range.symm ▸ g
  have j := h f (top_unique (fun _ hy => basicOpen_le_affD ha (p.hits hy)))
  exact show y ∈ preimage _ V by rw [j]; trivial

theorem Patch.le_iff_truth (U V : D.Patch) :
    U ≤ V ↔ ∀ X, U.truth X → V.truth X :=
  ⟨fun h X e => top_unique (e.ge.trans (h X)), fun h _ => open_le_slots (by
    intro Y f
    rw [U.map,V.map]
    exact h Y)⟩

theorem IsLocus.patch {P} (h : IsLocus (D := D) P) :
    ∃ U : D.Patch, U.truth = P := by
  let Q X (u : affOpen X.base) :=
    ∀ {Y} (f : Y ⟶ X), preimage (baseMap f) u = ⊤ ↔ P Y
  have self (X u) (e : Q X u) : u = ⊤ ↔ P X := by simpa using e (𝟙 X)
  have pull {X u} (e : Q X u) {Y} (f : Y ⟶ X) : Q Y (preimage (baseMap f) u) := by
    intro _ g; rw [← preimage_comp, ← baseMap_comp]; exact e _
  have uniq {X u v} (e : Q X u) (d : Q X v) : u = v :=
    le_antisymm (open_le_slots (fun f => (e f).trans (d f).symm |>.mp))
      (open_le_slots (fun f => (d f).trans (e f).symm |>.mp))
  suffices ∀ X, ∃ u, Q X u by
    choose u q using this
    exact ⟨⟨u, fun f => uniq (pull (q _) f) (q _)⟩, funext fun X => propext (self _ _ (q X))⟩
  intro X
  refine exists_of_local _ openBase_sheaf Q pull ?_ uniq ((h.union_units X).mono ?_)
  · intro X u e Y f
    change affOpen X.base at u
    have t : Locally Y fun Z g =>
        preimage (baseMap g) (preimage (baseMap f) u) = ⊤ ↔ P Z :=
      (e.pull f).mono fun _ _ k => by
        rw [← preimage_comp, ← baseMap_comp]
        exact self _ _ k
    exact ⟨fun p => h.loc (t.mono fun _ _ k => k.mp (by rw [p]; rfl)), fun p =>
      top_unique (Locally.open_le (t.mono fun _ g k => (k.mpr (h.pull g p)).ge))⟩
  · rintro _ _ ⟨s,r⟩
    exact ⟨affD (Ideal.span s), fun f => (span_top_iff s f).trans (r f).symm⟩

omit [IsSite D] in
theorem Eqn.patch_truth (I : D.Eqn) (X) :
    I.patch.truth X ↔ I.on X = ⊤ :=
  affD_eq_top_iff _


theorem Patch.locally_or {U V : D.Patch} (h : U ⊔ V = ⊤) (X) :
    Locally X (fun Y _ => U.truth Y ∨ V.truth Y) := by
  obtain ⟨I,hI⟩ := affD_surj _ (U.on X)
  obtain ⟨J,hJ⟩ := affD_surj _ (V.on X)
  have e : preimage (baseMap (𝟙 X)) (affD (Ideal.span ((I : Set _) ∪ J))) = ⊤ := by
    rw [Ideal.span_union, Ideal.span_eq, Ideal.span_eq, affD_sup, hI, hJ]
    change preimage _ ((U ⊔ V).on X) = _
    rw [h]
    rfl
  refine ((span_top_iff ..).mp e).mono ?_
  rintro Y f ⟨a,h,u⟩
  rw [Category.comp_id] at u
  unfold Patch.truth
  rw [← U.map f, ← V.map f, ← hI, ← hJ, preimage_affD, preimage_affD, affD_eq_top_iff,
    affD_eq_top_iff]
  exact h.imp (fun ha => Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha) u)
    (fun ha => Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha) u)

end Opens

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display
