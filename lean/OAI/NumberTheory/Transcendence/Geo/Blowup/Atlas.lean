module

public import Mathlib.AlgebraicGeometry.Gluing

/-! # Building a terminal object from charts

Consider a property of test maps `Y → X` that is local on the source,
e.g. making a particular ideal Cartier. We want a terminal object among
tests. Sometimes it's easier to construct terminal objects on an atlas,
i.e., on each of a family of open conditions on tests.

We'll glue using Mathlib's colimit for locally directed systems of opens,
indexed by finite conjunctions of the conditions.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TerminalAtlas
universe u

structure Problem (X : Scheme.{u}) where
  good {Y : Scheme.{u}} : (Y ⟶ X) → Prop
  comp_open {Y Z : Scheme.{u}} (g : Z ⟶ Y) [IsOpenImmersion g] {f : Y ⟶ X} :
    good f → good (g ≫ f)
  of_local {Y : Scheme.{u}} (f : Y ⟶ X) :
    (∀ y : Y, ∃ (Z : Scheme.{u}) (g : Z ⟶ Y) (_ : IsOpenImmersion g),
      y ∈ Set.range g ∧ good (g ≫ f)) → good f

variable {X Y Z W : Scheme.{u}}

/-- A natural open condition on tests. -/
structure Condition (P : Problem X) where
  atPoint {Y : Scheme.{u}} : (Y ⟶ X) → Y → Prop
  isOpen {Y : Scheme.{u}} {f : Y ⟶ X} : P.good f → IsOpen {y | atPoint f y}
  natural {Y Z : Scheme.{u}} {f : Y ⟶ X} {g : Z ⟶ X} :
    P.good f → P.good g → ∀ (i : Z ⟶ Y), i ≫ f = g →
    ∀ z, atPoint f (i z) ↔ atPoint g z

variable {P : Problem X}

instance : LE (Condition P) where
  le C D := ∀ ⦃Y : Scheme.{u}⦄ ⦃f : Y ⟶ X⦄, P.good f → ∀ y, C.atPoint f y → D.atPoint f y

instance : Preorder (Condition P) where
  le_refl _ := fun _ _ _ _ h ↦ h
  le_trans _ _ _ h k := fun _ _ hf y hy ↦ k hf y (h hf y hy)

instance : OrderTop (Condition P) where
  top := { atPoint := fun _ _ ↦ True
           isOpen := fun _ ↦ isOpen_univ
           natural := fun _ _ _ _ _ ↦ Iff.rfl }
  le_top _ := fun _ _ _ _ _ ↦ trivial

def Condition.locus (C : Condition P) {f : Y ⟶ X} (hf : P.good f) : Y.Opens :=
  ⟨_, C.isOpen hf⟩

/-- Terminal object for tests satisfying the condition at all points. -/
structure Final (C : Condition P) (p : Y ⟶ X) : Prop where
  good : P.good p
  holds (y : Y) : C.atPoint p y
  lift {Z : Scheme.{u}} (f : Z ⟶ X) :
    P.good f → (∀ z, C.atPoint f z) → ∃! g, g ≫ p = f

lemma Condition.atPoint_locus {C : Condition P} {p : Y ⟶ X} (h : P.good p)
    (U : Y.Opens) (hU : ∀ y ∈ U, C.atPoint p y) (z : U.toScheme) :
    C.atPoint (U.ι ≫ p) z :=
  (C.natural h (P.comp_open U.ι h) _ rfl z).mp (hU z.1 z.2)

namespace Final

variable {C D : Condition P} {p : Y ⟶ X} {q : Z ⟶ X}

lemma unique (hp : Final D p) (h : P.good q) {g g' : Z ⟶ Y}
    (hg : g ≫ p = q) (hg' : g' ≫ p = q) : g = g' :=
  (hp.lift _ h (fun z ↦ (D.natural hp.good h g hg z).mp (hp.holds _))).unique hg hg'

lemma isIso (hp : Final C p) (hq : Final C q) (g : Z ⟶ Y)
    (hg : g ≫ p = q) : IsIso g := by
  obtain ⟨k,hk,-⟩ := hq.lift _ hp.good hp.holds
  exact ⟨k, hq.unique hq.good (by rw [Category.assoc, hk, hg]) (Category.id_comp _),
    hp.unique hp.good (by rw [Category.assoc, hg, hk]) (Category.id_comp _)⟩

lemma restrict (hp : Final D p) (e : C ≤ D) :
    Final C ((C.locus hp.good).ι ≫ p) := by
  let U := C.locus hp.good
  refine ⟨P.comp_open U.ι hp.good, Condition.atPoint_locus hp.good U (fun _ ↦ id), ?_⟩
  intro T f hf hc
  obtain ⟨g,hg,-⟩ := hp.lift f hf fun t ↦ e hf t (hc t)
  have hr : Set.range g ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨t,rfl⟩
    exact (C.natural hp.good hf g hg t).mpr (hc t)
  refine ⟨IsOpenImmersion.lift U.ι g hr, ?_, ?_⟩
  · exact (IsOpenImmersion.lift_fac_assoc _ _ hr _).trans hg
  · intro k hk
    rw [← cancel_mono U.ι, IsOpenImmersion.lift_fac]
    exact hp.unique hf (by rw [Category.assoc]; exact hk) hg

lemma inclusion (hp : Final D p) (hq : Final C q) (e : C ≤ D)
    (g : Z ⟶ Y) (hg : g ≫ p = q) :
    IsOpenImmersion g ∧ ∀ y : Y, y ∈ Set.range g ↔ C.atPoint p y := by
  let U := C.locus hp.good
  have hu : Final C (U.ι ≫ p) := hp.restrict e
  obtain ⟨s,hs,-⟩ := hq.lift _ hu.good hu.holds
  have := hq.isIso hu s hs
  have h : s ≫ g = U.ι :=
    hp.unique hu.good (by rw [Category.assoc, hg]; exact hs) rfl
  refine ⟨?_, fun y ↦ ⟨?_,?_⟩⟩
  · rw [← show inv s ≫ U.ι = g by nth_rw 1 [← h]; rw [IsIso.inv_hom_id_assoc]]
    infer_instance
  · rintro ⟨z,rfl⟩
    exact (C.natural hp.good hq.good g hg z).mpr (hq.holds z)
  · intro hy
    refine ⟨s ⟨y,hy⟩, ?_⟩
    erw [← Scheme.Hom.comp_apply, h]
    rfl

end Final

lemma lift_through_chart {C : Condition P} (p : Y ⟶ X) (hp : P.good p)
    (i : W ⟶ Y) [IsOpenImmersion i] (hi : Final C (i ≫ p))
    (hr : ∀ y, C.atPoint p y → y ∈ Set.range i)
    (f : Z ⟶ X) (hf : P.good f) (hc : ∀ z, C.atPoint f z) : ∃! g, g ≫ p = f := by
  obtain ⟨k,hk,-⟩ := hi.lift f hf hc
  refine ⟨k ≫ i, (Category.assoc _ _ _).trans hk, fun g hg ↦ ?_⟩
  have sub : Set.range g ⊆ Set.range i := by
    rintro _ ⟨z,rfl⟩
    exact hr _ ((C.natural hp hf g hg z).mpr (hc z))
  have h := hi.unique hf hk ((IsOpenImmersion.lift_fac_assoc i g sub p).trans hg)
  rw [h, IsOpenImmersion.lift_fac]

variable {ι : Type u} (C : ι → Condition P)

def Covers : Prop :=
  ∀ ⦃Y : Scheme.{u}⦄ (p : Y ⟶ X), P.good p → ∀ y, ∃ i, (C i).atPoint p y

def cover (cov : Covers C) {p : Y ⟶ X} (hp : P.good p) : Y.OpenCover :=
  Y.openCoverOfIsOpenCover (fun i ↦ (C i).locus hp) (by
    apply top_le_iff.mp
    intro y _
    obtain ⟨i,h⟩ := cov p hp y
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i,h⟩)

lemma final_of_local (cov : Covers C) {p : Y ⟶ X} (hp : P.good p)
    (h : ∀ i ⦃Z : Scheme.{u}⦄ (f : Z ⟶ X), P.good f →
      (∀ z, (C i).atPoint f z) → ∃! g, g ≫ p = f) :
    Final (P := P) ⊤ p := by
  have aux {Z : Scheme.{u}} (f : Z ⟶ X) (hf : P.good f) (i : (cover C cov hf).I₀) :=
    h i _ (P.comp_open ((cover C cov hf).f i) hf)
      (Condition.atPoint_locus hf ((C i).locus hf) fun _ ↦ id)
  have uniq {Z : Scheme.{u}} {f : Z ⟶ X} (hf : P.good f) {g g' : Z ⟶ Y}
      (hg : g ≫ p = f) (hg' : g' ≫ p = f) : g = g' :=
    (cover C cov hf).hom_ext _ _ fun i ↦ (aux f hf i).unique
      (by rw [Category.assoc, hg]) (by rw [Category.assoc, hg'])
  refine ⟨hp, fun _ ↦ trivial, ?_⟩
  intro Z f hf _
  suffices ∃ g, g ≫ p = f by
    obtain ⟨g,hg⟩ := this
    exact ⟨g,hg,fun _ h ↦ uniq hf h hg⟩
  let 𝒰 := cover C cov hf
  have hex (i : 𝒰.I₀) : ∃ g : 𝒰.X i ⟶ Y, g ≫ p = 𝒰.f i ≫ f := (aux f hf i).exists
  choose g hg using hex
  have he (i j : 𝒰.I₀) :
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i = pullback.snd _ _ ≫ g j :=
    uniq (P.comp_open (pullback.fst _ _) (P.comp_open (𝒰.f i) hf))
      (by rw [Category.assoc, hg])
      (by rw [Category.assoc, hg, pullback.condition_assoc])
  exact ⟨𝒰.glueMorphisms g he, 𝒰.hom_ext _ _ fun i ↦
    (𝒰.ι_glueMorphisms_assoc _ _ _ _).trans (hg i)⟩

/-- The condition admits a terminal test. -/
def HasFinal (D : Condition P) : Prop :=
  ∃ (Y : Scheme.{u}) (p : Y ⟶ X), Final D p

lemma HasFinal.mono {C D : Condition P} (h : HasFinal D) (e : C ≤ D) : HasFinal C := by
  obtain ⟨_,_,hp⟩ := h
  exact ⟨_,_,hp.restrict e⟩

section gluing
variable [Preorder ι]

private lemma exists_diagram (mon : Monotone C) (final : ∀ i, HasFinal (C i)) :
    ∃ (F : ι ⥤ Scheme.{u}) (p : ∀ i, F.obj i ⟶ X),
      (∀ i, Final (C i) (p i)) ∧ ∀ {i j} (e : i ⟶ j), F.map e ≫ p j = p i := by
  choose U p hp using final
  choose g hg using fun (i j : ι) (e : i ⟶ j) ↦
    ((hp j).lift _ (hp i).good (fun x ↦ mon e.le (hp i).good x ((hp i).holds x))).exists
  exact ⟨{ obj := U
           map := g _ _
           map_id := fun i ↦ (hp i).unique (hp i).good (hg _ _ _) (Category.id_comp _)
           map_comp := fun {i _ k} _ _ ↦ (hp k).unique (hp i).good
             (hg _ _ _) (by rw [Category.assoc, hg, hg]) },
    p,hp,fun e ↦ hg _ _ e⟩

private lemma isLocallyDirected (F : ι ⥤ Scheme.{u})
    [∀ {i j} (e : i ⟶ j), IsOpenImmersion (F.map e)]
    (h : ∀ {i j k} (ei : i ⟶ k) (ej : j ⟶ k) (x : F.obj i) (y : F.obj j),
      F.map ei x = F.map ej y →
      ∃ (l : ι) (a : l ⟶ i) (_ : l ⟶ j), x ∈ Set.range (F.map a)) :
    (F ⋙ Scheme.forget).IsLocallyDirected where
  cond := by
    intro i j k ei ej (x : F.obj i) (y : F.obj j) (he : F.map ei x = F.map ej y)
    obtain ⟨l,a,b,z,hz⟩ := h ei ej x y he
    refine ⟨l,a,b,z,hz,(F.map ej).isOpenEmbedding.injective ?_⟩
    change F.map ej (F.map b z) = _
    rw [← Scheme.Hom.comp_apply, ← F.map_comp, Subsingleton.elim (b ≫ ej) (a ≫ ei),
      F.map_comp, Scheme.Hom.comp_apply, hz, he]

lemma hasFinal_of_locallyDirected (mon : Monotone C) (cov : Covers C)
    (final : ∀ i, HasFinal (C i))
    (refinePoint : ∀ i j ⦃Y : Scheme.{u}⦄ (p : Y ⟶ X), P.good p →
      ∀ y, (C i).atPoint p y → (C j).atPoint p y →
        ∃ l, l ≤ i ∧ l ≤ j ∧ (C l).atPoint p y) :
    HasFinal (P := P) ⊤ := by
  obtain ⟨F,p,hp,naturality⟩ := exists_diagram C mon final
  have incl {i j} (e : i ⟶ j) :=
    (hp j).inclusion (hp i) (mon e.le) _ (naturality e)
  have {i j} (e : i ⟶ j) := (incl e).1
  have refinement (i j : ι) (x : F.obj i) (hx : (C j).atPoint (p i) x) :
      ∃ (l : ι) (a : l ⟶ i) (_ : l ⟶ j), x ∈ Set.range (F.map a) := by
    obtain ⟨l,hi,hj,hl⟩ := refinePoint i j _ (hp i).good x ((hp i).holds x) hx
    exact ⟨l,homOfLE hi,homOfLE hj, ((incl _).2 x).mpr hl⟩
  have := isLocallyDirected F (fun {i j _} ei ej x y he ↦
    refinement i j x (((C j).natural (hp _).good (hp i).good _ (naturality ei) x).mp (by
      rw [he]
      exact ((incl ej).2 _).mp ⟨y,rfl⟩)))
  let cone : Cocone F :=
    ⟨X,⟨p,fun _ _ e ↦ (naturality e).trans (Category.comp_id _).symm⟩⟩
  let q : colimit F ⟶ X := colimit.desc F cone
  have w i : colimit.ι F i ≫ q = p i := colimit.ι_desc cone i
  have hq : P.good q := by
    refine P.of_local q fun y ↦ ?_
    obtain ⟨i,x,hx⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F y
    exact ⟨_,colimit.ι F i,inferInstance,⟨x,hx⟩, (w i).symm ▸ (hp i).good⟩
  refine ⟨_,q,final_of_local C cov hq fun j _ f hf hc ↦
    lift_through_chart q hq (colimit.ι F j) ((w j).symm ▸ hp j) ?_ f hf hc⟩
  intro y hy
  obtain ⟨i,x,rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F y
  obtain ⟨l,a,b,z,rfl⟩ := refinement i j x
    (((C j).natural hq (hp i).good _ (w i) x).mp hy)
  exact ⟨F.map b z, by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
    colimit.w, colimit.w]⟩

end gluing

private def conjunction (s : Finset ι) : Condition P where
  atPoint p y := ∀ i ∈ s, (C i).atPoint p y
  isOpen hp := by
    simp only [Set.ofPred_forall]
    exact isOpen_biInter_finset fun i _ ↦ (C i).isOpen hp
  natural hf hg k e z :=
    forall_congr' fun i ↦ forall_congr' fun _ ↦ (C i).natural hf hg k e z

/-- Gluing a terminal test from terminal charts. -/
theorem hasFinal (cov : Covers C) (final : ∀ i, HasFinal (C i)) :
    HasFinal (P := P) ⊤ := by
  classical
  let D (s : {s : Finset ι // s.Nonempty}ᵒᵈ) := conjunction C s.1
  apply hasFinal_of_locallyDirected D
  · intro s t h _ _ _ _ hy i hi
    exact hy i (h hi)
  · intro _ p hp y
    obtain ⟨i,h⟩ := cov p hp y
    exact ⟨⟨{i},Finset.singleton_nonempty _⟩, fun j hj ↦ (Finset.mem_singleton.mp hj).symm ▸ h⟩
  · rintro ⟨s,i,hi⟩
    exact (final i).mono (fun _ _ _ _ h ↦ h i hi)
  · rintro ⟨s,hs⟩ ⟨t,_⟩ _ _ _ _ h k
    exact ⟨⟨s ∪ t, hs.mono Finset.subset_union_left⟩, Finset.subset_union_left,
      Finset.subset_union_right, fun i hi ↦ (Finset.mem_union.mp hi).elim (h i) (k i)⟩

end OAI.NumberTheory.Transcendence.TerminalAtlas
