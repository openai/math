module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Apiary.On
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Lamps
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio.Link

/-!
# The norm of a patch
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst

open CategoryTheory Sites Apiary Radio Shape

variable {k : Type} [Field k]

variable {D : Display k} {S : Type} {P : Sheet D S}

abbrev up (P : Sheet D S) (W : D.Patch) := W.restrict (down P)

variable [IsPrest D] (U : (site P).Patch)

theorem at_cell {X} {Y : D.Test} (u : (down P).obj X ⟶ Y) (x i)
    (e : leaf X x = P.trans u x i) :
    x ∈ U.on X ↔ locMap u x ∈ U.on (cell P Y i) := by
  obtain ⟨Z,f,z,-,⟨j,g,h⟩,rfl⟩ := (cell_locally u).point x
  have r : leaf Z z = P.trans ((down P).map g) z j := carried g z
  change leaf X (locMap f z) = _ at e
  rw [carried f,e,h,P.trans_comp,Shuffle.mul_apply,locMap_map] at r
  obtain rfl := EquivLike.injective _ (EquivLike.injective _ r)
  have t : locMap g z = locMap u (locMap f z) := by
    rw [← locMap_map (down P),h,locMap_comp,locMap_map]; rfl
  unfold locMap at t ⊢
  rw [← t]
  change z ∈ preimage (baseMap f) (U.on X) ↔ z ∈ preimage (baseMap g) _
  rw [U.map,U.map]

variable [Finite S]

/-- Downstairs patch: all sheets belong. -/
abbrev spectral : D.Patch where
  on X := ⟨{x | ∀ i, x ∈ U.on (cell P X i)}, by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => (U.on (cell P X i)).isOpen⟩
  map {X Y} f := by
    ext x
    change (∀ i, locMap f x ∈ U.on (cell P Y i)) ↔ ∀ i, x ∈ U.on (cell P X i)
    symm
    rw [(EquivLike.surjective (P.trans f x)).forall]
    exact forall_congr' fun i => at_cell U _ _ _ rfl

theorem up_le (W) : up P W ≤ U ↔ W ≤ spectral U := by
  constructor
  · exact fun h X x hx i => h (cell P X i) hx
  · intro h X x hx
    apply (at_cell U (𝟙 _) x (leaf X x) (by simp)).mpr
    simpa using h ((down P).obj X) hx (leaf X x)

variable {U}

theorem spectral_top : spectral U = ⊤ ↔ U = ⊤ := by
  rw [← top_le_iff, ← up_le, ← top_le_iff]; rfl

theorem spectral_union (W) : spectral (U ⊔ up P W) = spectral U ⊔ W := by
  ext X x
  change (∀ i, x ∈ U.on (cell P X i) ∨ x ∈ W.on X) ↔ _
  rw [forall_or_right]; rfl

omit [IsPrest D] [Finite S] in
theorem up_top [Nonempty S] (W) : up P W = ⊤ ↔ W = ⊤ :=
  ⟨fun e => top_unique (fun X => e.ge (cell P X (Classical.ofNonempty))), by rintro rfl; rfl⟩

theorem spectral_co (c : IsCoatom U) : IsCoatom (spectral U) := by
  refine ⟨mt spectral_top.mp c.1, fun W h => ?_⟩
  have g : U ⊔ up P W = ⊤ := c.2 _ (lt_of_le_not_ge le_sup_left
    (fun n => h.not_ge ((up_le U W).mp (le_sup_right.trans n))))
  simpa [spectral_union,h.le] using spectral_top.mpr g

open PrimeSpectrum

omit [IsPrest D] in
private theorem many {X : D.Test} {A : S → affOpen X.base}
    (h : ∀ i, Locally X (fun _ f => ∃ a, preimage (baseMap f) (A i) = basicOpen a))
    (s : Set S) :
    Locally X (fun _ f => ∃ a, ∀ x, x ∈ basicOpen a ↔ ∀ i ∈ s, locMap f x ∈ A i) := by
  induction s,s.toFinite using Set.Finite.induction_on with
  | empty => exact Locally.all (fun _ _ => ⟨1,by simp⟩)
  | @insert i s _ _ ih =>
    refine ((h i).and ih).mono ?_
    rintro _ f ⟨⟨a,ha⟩,b,hb⟩
    exact ⟨a*b,fun x => by rw [basicOpen_mul, ← ha, Set.forall_mem_insert, ← hb]; rfl⟩

theorem spectral_thin (t : Thin U) : Thin (spectral U) := by
  intro X
  have single i : Locally X (fun _ f => ∃ a,
      preimage (baseMap f) (U.on (cell P X i)) = basicOpen a) := by
    refine (down P).view.mapLocally (t (cell P X i)) ?_
    rintro Y g ⟨a,h⟩ Z f
    erw [baseMap_comp]
    change ∃ a, preimage (baseMap f) (preimage (baseMap (X := Y) g) (U.on (cell P X i))) = basicOpen a
    rw [U.map,h]
    exact ⟨_, preimage_basicOpen ..⟩
  refine (many single Set.univ).mono ?_
  rintro Y f ⟨a,h⟩
  rw [← (spectral U).map f]
  exact ⟨a, by ext x; simpa using! (h x).symm⟩

omit [IsPrest D] in
private lemma avoiding (X : D.Test) x :
    ∃ A : D.Patch, A ≠ ⊤ ∧ ∀ V : D.Patch, x ∉ V.on X → V ≤ A := by
  let F Y (V : {V : D.Patch // x ∉ V.on X}) := V.val.on Y
  let A : D.Patch :=
    { on := fun Y => ⨆ V : {V : D.Patch // x ∉ V.on X}, V.val.on Y
      map := fun f => by
        ext y
        change locMap f y ∈ iSup (F _) ↔ y ∈ iSup (F _)
        simp_rw [TopologicalSpace.Opens.mem_iSup]
        refine exists_congr (fun V => ?_)
        dsimp only [F]
        rw [← V.val.map f]
        rfl }
  refine ⟨A,fun e => ?_,fun V h Y => le_iSup (F Y) ⟨V,h⟩⟩
  have h : x ∈ A.on X := by rw [e]; trivial
  obtain ⟨V,hV⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  exact V.2 hV

def rays (P : Sheet D S) (W : D.Patch) :=
  {V : (site P).Patch | IsCoatom V ∧ up P W ≤ V}

/-- Finite supply of coatoms over a downstairs coatom; any closed
locus meeting that fiber contains one. -/
theorem spectrum (P : Sheet D S) {W} (c : IsCoatom W) :
    (rays P W).Finite ∧ ∀ U, spectral U ≤ W → ∃ V ∈ rays P W, U ≤ V := by
  obtain ⟨X,x,h⟩ : ∃ X x, x ∉ W.on X := by
    by_contra! t
    exact c.1 (top_unique (fun X x _ => t X x))
  choose A proper high using fun i => avoiding (cell P X i) x
  have lifts {U} (u : spectral U ≤ W) : ∃ i, U ≤ A i := by
    obtain ⟨i,t⟩ : ∃ i, x ∉ U.on (cell P X i) :=
      not_forall.mp (fun e => h (u X e))
    exact ⟨i,high i U t⟩
  have above i : up P W ≤ A i := high i _ h
  have full {V} (n : V ≠ ⊤) (v : up P W ≤ V) : ∃ i, V ≤ A i :=
    lifts ((c.le_iff_eq (mt spectral_top.mp n)).mp ((up_le _ _).mp v)).le
  constructor
  · refine (Set.finite_range A).subset ?_
    rintro V ⟨d,v⟩
    obtain ⟨i,l⟩ := full d.1 v
    exact ⟨i,(d.le_iff_eq (proper i)).mp l⟩
  intro U u
  obtain ⟨i,v,m⟩ := Set.Finite.exists_maximalFor A {i | U ≤ A i} (Set.toFinite _) (lifts u)
  refine ⟨_, ⟨⟨proper i,fun V l => ?_⟩, above i⟩, v⟩
  by_contra n
  obtain ⟨j,a⟩ := full n ((above i).trans l.le)
  exact (lt_of_lt_of_le l a).not_ge (m (le_trans v (l.le.trans a)) (l.le.trans a))

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst
