module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreLocus
public import OAI.NumberTheory.Transcendence.Geo.Point.AffSpace
public import OAI.NumberTheory.Transcendence.Geo.Deligne.MV
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.TensorPair
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.SFT
import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine
import OAI.NumberTheory.Transcendence.Geo.Deligne.Detect
import OAI.NumberTheory.Transcendence.Geo.Affine.Excision

/-!
# Arrangement geometry: formal goodness and purity

Universal language for the geometric part of the cutting argument.
Universal equivalences for Mayer–Vietoris theories satisfying an affine
space axiom. `Good n` for a cell over the base is the closure under
these equivalences, triangles, shifts, sums/retracts and Tate twists,
starting with the base itself (the precise rule for triangles models
"concentrated in degree n"). Also `Controlled` for a cellular
filtration, with a good graded piece in each degree.

We include an elementary "purity" operation: if we can straighten a
hypersurface in a second-boundary-relative pair (exhibit product
coordinates with the affine line near that hypersurface), we have a
deletion rule for goodness, with the excised pair represented by a
Tate twist.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry

/-! ## General Mayer–Vietoris facts -/

namespace Deligne.MV

open CategoryTheory.Limits

variable {S : Scheme.{0}} {F : (SFT S)ᵒᵖ ⥤ Cx} {X Y Z W : SFT S}

lemma qiso_closed_full (hF : MV F) (i : Z ⟶ X) [IsClosedImmersion i.hom]
    (full : Set.range i.hom = Set.univ) : (F.map i.op).Qiso := by
  have exc : IsMVExcision i.hom i.hom :=
    Or.inl (.of_closed_cover _ _ (fun x => Or.inl (full.symm.subset trivial)))
  have pb : IsPullback (𝟙 Z : Z ⟶ Z).hom (𝟙 Z : Z ⟶ Z).hom i.hom i.hom :=
    IsKernelPair.id_of_mono i.hom
  apply (hF.square exc pb).horiz_iff.mpr
  rw [op_id, F.map_id]
  exact Cx.Hom.qiso_id

lemma square_proper (hF : MV F) (i : Z ⟶ X) (f : Y ⟶ X)
    (a : W ⟶ Z) (b : W ⟶ Y) [IsClosedImmersion b.hom]
    (exc : IsProperExcision i.hom f.hom) (sq : a ≫ i = b ≫ f)
    (h : f.hom ⁻¹' Set.range i.hom ⊆ Set.range b.hom) :
    Cx.IsCart (F.map i.op) (F.map f.op) (F.map a.op) (F.map b.op) := by
  let p := pullback.fst i f
  let q := pullback.snd i f
  let j := pullback.lift a b sq
  have jp : j ≫ p = a := pullback.lift_fst ..
  have jq : j ≫ q = b := pullback.lift_snd ..
  have pb : IsPullback p.hom q.hom i.hom f.hom :=
    SFT.isPullback_hom (IsPullback.of_hasPullback i f)
  have : IsClosedImmersion j.hom := SFT.isClosedImmersion_of_comp j q (by
    rw [jq]
    infer_instance)
  have : IsClosedImmersion q.hom := MorphismProperty.of_isPullback pb exc.closed
  have hj : Set.range j.hom = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : f.hom (q.hom x) ∈ Set.range i.hom := by
      rw [← Scheme.Hom.comp_apply, ← pb.w, Scheme.Hom.comp_apply]
      exact Set.mem_range_self _
    obtain ⟨w, hw⟩ := h hx
    refine ⟨w, q.hom.isEmbedding.injective ?_⟩
    rwa [← Scheme.Hom.comp_apply, ← SFT.comp_hom, jq]
  have bot : Cx.IsCart (F.map q.op) (.id _) (F.map j.op) (F.map b.op) := by
    apply Cx.IsCart.of_vert _ (Cx.Hom.qiso_id) (hF.qiso_closed_full _ hj)
    rw [Cx.Hom.comp_id, ← Cx.comp_eq, ← F.map_comp, ← op_comp, jq]
  have hpb := (hF.square (.inl exc) pb).paste_vert bot
  rwa [Cx.Hom.id_comp, ← Cx.comp_eq, ← F.map_comp, ← op_comp, jp] at hpb

end Deligne.MV

namespace MixedTate.Modular.Segre

open Cell
variable {S : Scheme.{0}} {A B C : Cell (SFT S)} {X Y Z W : SFT S} {n : ℤ}

/-- Tests for equivalences: Mayer–Vietoris theories with an affine space axiom. -/
structure Test (F : (SFT S)ᵒᵖ ⥤ Cx.{0}) : Prop extends Deligne.MV F where
  aff (ι : Type) [Finite ι] : (F.map (SFT.affSpace ι S).toBase.op).Qiso

def UZero (A : Cell (SFT S)) : Prop :=
  ∀ F, Test F → (A.coh F).Acyclic

def UEquiv (f : A ⟶ B) : Prop :=
  ∀ F, Test F → (pull F f).Qiso

lemma uZero_single (X : SFT S) (he : IsEmpty X.X) : UZero (single X) :=
  fun F h => (Cx.iso_qiso (cohSingleIso F X)).acyclic_iff.mpr (h.empty he)

namespace UEquiv

lemma cone_zero (f : A ⟶ B) : UEquiv f ↔ UZero (Cell.cone f) :=
  forall_congr' fun _ => imp_congr_right fun _ => qiso_pull_iff ..

lemma of_iso (f : A ⟶ B) [IsIso f] : UEquiv f :=
  fun F _ => Cx.iso_qiso (pullIso F (asIso f))

lemma inCone (f : A ⟶ B) (h : UZero A) : UEquiv (Cell.inCone f) :=
  fun F hF => (coneLES F f).bijective_f_iff.mpr (h F hF)

lemma coneMap {D : Cell (SFT S)} (f : A ⟶ B) (g : C ⟶ D)
    {a : A ⟶ C} {b : B ⟶ D} (ha : UEquiv a) (hb : UEquiv b)
    (sq : a ≫ g = f ≫ b) :
    UEquiv (Cell.coneMap f g a b sq) :=
  fun F h => qiso_pull_coneMap F f g a b sq (ha F h) (hb F h)

lemma comp_iff_left {f : A ⟶ B} {g : B ⟶ C} (hg : UEquiv g) :
    UEquiv (f ≫ g) ↔ UEquiv f := by
  refine forall_congr' fun F => imp_congr_right fun h => ?_
  rw [pull_comp]
  exact ⟨(hg F h).cancel_right, fun k => k.comp (hg F h)⟩

lemma comp {f : A ⟶ B} {g : B ⟶ C} (hf : UEquiv f) (hg : UEquiv g) :
    UEquiv (f ≫ g) := hg.comp_iff_left.mpr hf

lemma single (f : X ⟶ Y) (h : ∀ F, Test F → (F.map f.op).Qiso) :
    UEquiv (singleMap f) := by
  intro F hF
  exact (Cx.qiso_iff_square (cohSingleIso_naturality F f).symm
    (Cx.iso_qiso _) (Cx.iso_qiso _)).mpr (h F hF)

lemma pairMap (a : W ⟶ Z) (b : W ⟶ Y) (i : Z ⟶ X) (f : Y ⟶ X)
    (sq : a ≫ i = b ≫ f)
    (h : ∀ F, Test F → Cx.IsCart (F.map i.op) (F.map f.op)
      (F.map a.op) (F.map b.op)) :
    UEquiv (Cell.pairMap b i a f sq) := fun F hF =>
  (pull_pairMap_qiso_iff ..).mpr (h F hF).qiso

end UEquiv

variable (S) in
abbrev Axis := SFT.affSpace Unit S

def origin (S : Scheme.{0}) : SFT.base S ⟶ Axis S :=
  (SFT.base S).toAffSpace 0

def away (S : Scheme.{0}) : (Axis S).X.Opens :=
  (SFT.pointClosed (origin S)).compl

def punctured (S : Scheme.{0}) : (Axis S).Locus :=
  SFT.Locus.opens (Axis S) (away S)

variable [IsLocallyNoetherian S]

variable (S) in
abbrev TateAxis := pair (SFT.Locus.incl (le_top (a := punctured S)))

inductive Good : ℤ → Cell (SFT S) → Prop
  | zero (n : ℤ) (A : Cell (SFT S)) : UZero A → Good n A
  | base : Good 0 (single (SFT.base S))
  | shift {n : ℤ} {A : Cell (SFT S)} (j : ℤ) : Good n A → Good (n+j) (A.shift j)
  | source {n : ℤ} {A B : Cell (SFT S)} (f : A ⟶ B) :
      Good n B → Good (n+1) (cone f) → Good n A
  | target {n : ℤ} {A B : Cell (SFT S)} (f : A ⟶ B) :
      Good n A → Good n (cone f) → Good n B
  | conical {n : ℤ} {A B : Cell (SFT S)} (f : A ⟶ B) :
      Good (n-1) A → Good n B → Good n (cone f)
  | twist {n : ℤ} {A : Cell (SFT S)} : Good n A → Good (n+2) (A.prodCell (TateAxis S))
  | span {n : ℤ} {A : Cell (SFT S)} {ι : Type} [Fintype ι] (B : ι → Cell (SFT S))
      (p : ∀ i, A ⟶ B i) (q : ∀ i, B i ⟶ A) :
      ∑ i, p i ≫ q i = 𝟙 A → (∀ i, Good n (B i)) → Good n A

lemma UEquiv.good {f : A ⟶ B} (hf : UEquiv f) :
    Good n A ↔ Good n B :=
  ⟨fun h => .target f h (.zero _ _ ((cone_zero f).mp hf)),
   fun h => .source f h (.zero _ _ ((cone_zero f).mp hf))⟩

lemma Good.iso_iff (e : A ≅ B) :
    Good n A ↔ Good n B :=
  (UEquiv.of_iso e.hom).good

/-- Existence of a cellular filtration up to universal equivalence. -/
inductive Controlled : ℤ → Cell (SFT S) → Prop
  | zero (n : ℤ) (A : Cell (SFT S)) : UZero A → Controlled n A
  | step {n : ℤ} {A B : Cell (SFT S)} (f : A ⟶ B) :
      Controlled (n-1) A → Good n (cone f) → Controlled n B
  | replace {n : ℤ} {A B : Cell (SFT S)} (f : A ⟶ B) :
      Controlled n A → UEquiv f → Controlled n B

lemma Controlled.iso_iff (e : A ≅ B) :
    Controlled n A ↔ Controlled n B :=
  ⟨fun h => .replace e.hom h (UEquiv.of_iso _), fun h => .replace e.inv h (UEquiv.of_iso _)⟩

lemma Good.triple
    (f : X ⟶ Y) (g : Y ⟶ Z) (p : X ⟶ Z) (e : p = f ≫ g) :
    Good n (cone (pairMap f p (𝟙 _) g ((Category.id_comp _).trans e))) ↔
      Good n (pair g) := by
  unfold pairMap
  rw [Good.iso_iff (squareFlip ..)]
  exact (UEquiv.inCone _ ((UEquiv.cone_zero _).mp (.of_iso _))).good.symm

lemma Good.pair_comp
    {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Good n (pair f)) (hg : Good n (pair g)) :
    Good n (pair (f ≫ g)) :=
  .target _ hf ((triple f g _ rfl).mpr hg)

lemma Good.pair_change_bottom
    {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Good (n-1) (pair f)) (h : Good n (pair (f ≫ g))) :
    Good n (pair g) :=
  (triple f g _ rfl).mp (.conical _ hf h)

omit [IsLocallyNoetherian S] in
lemma UEquiv.aff_toBase {ι : Type} [Finite ι] (e : SFT.affSpace ι S ≅ X) :
    UEquiv (singleMap X.toBase) := by
  have := UEquiv.comp (.of_iso (singleMap e.inv))
    (UEquiv.single (SFT.affSpace ι S).toBase (fun _ h => h.aff ι))
  rwa [← singleMap_comp, SFT.hom_base (e.inv ≫ _)] at this

open TopologicalSpace
open AlgebraicGeometry.SFT.Locus

/-- Good pair of loci (argument order as for relative cohomology). -/
def PurePair (n : ℤ) (L M : X.Locus) : Prop :=
  ∃ h : M ≤ L, Good n (pair (incl h))

namespace PurePair

variable {L M N : X.Locus}

lemma self (n : ℤ) (L : X.Locus) : PurePair n L L :=
  ⟨le_rfl, .zero _ _ ((UEquiv.cone_zero (singleMap _)).mp (by
    rw [incl_self]
    exact .of_iso _))⟩

lemma le (h : PurePair n L M) : M ≤ L := h.choose

lemma good (h : PurePair n L M) : Good n (pair (incl h.le)) := h.choose_spec

lemma transitive (h : PurePair n L M) (k : PurePair n M N) :
    PurePair n L N :=
  ⟨k.le.trans h.le, by simpa using k.good.pair_comp h.good⟩

lemma triple (h : PurePair n L N) (k : PurePair (n-1) M N) (i : M ≤ L) :
    PurePair n L M :=
  ⟨i, k.good.pair_change_bottom (by simpa using h.good)⟩

lemma aff {ι κ : Type} [Finite ι] [Finite κ] (n : ℤ) (h : M ≤ L)
    (e : SFT.affSpace ι S ≅ L.sub) (d : SFT.affSpace κ S ≅ M.sub) :
    PurePair n L M := by
  refine ⟨h, .zero _ _ ((UEquiv.cone_zero _).mp ((UEquiv.aff_toBase e).comp_iff_left.mp ?_))⟩
  rw [← singleMap_comp, SFT.hom_base (incl h ≫ _)]
  exact UEquiv.aff_toBase d

lemma aff_bot {ι : Type} [Finite ι] (e : SFT.affSpace ι S ≅ L.sub) :
    PurePair 0 L ⊥ :=
  ⟨bot_le, (UEquiv.inCone _ (uZero_single _ inferInstance)).good.mp
    ((UEquiv.aff_toBase e).good.mpr .base)⟩

lemma pull_iff (i : M ≤ L) (f : Y ⟶ X) [IsImmersion f.hom]
    (h : (L : Set X.X) ⊆ Set.range f.hom) :
    PurePair n (L.pull f) (M.pull f) ↔ PurePair n L M := by
  have := f.iso_restrictLocus_pull L h
  have := f.iso_restrictLocus_pull M (fun _ hx => h (i hx))
  have p := (UEquiv.of_iso (pairMap _ _ _ _
    (f.restrictLocus_incl_comm (pull_mono f i) i le_rfl le_rfl).symm)).good (n := n)
  exact ⟨fun a => ⟨_, p.mp a.good⟩, fun a => ⟨_, p.mpr a.good⟩⟩

/-- Excision for a closed cover of the locus. -/
lemma excision (L : X.Locus) (D E : Closeds X.X)
    (cover : ∀ x ∈ L, x ∈ D ∨ x ∈ E) :
    PurePair n (L ⊓ closed X E) ((L ⊓ closed X E) ⊓ closed X D) ↔
      PurePair n L (L ⊓ closed X D) := by
  let l := L ⊓ closed X E
  have i : L ⊓ closed X D ≤ L := inf_le_left
  have j : l ≤ L := inf_le_left
  have k : l ⊓ closed X D ≤ L ⊓ closed X D := inf_le_inf j le_rfl
  have m : l ⊓ closed X D ≤ l := inf_le_left
  have := isClosed_incl D rfl i
  have := isClosed_incl E rfl j
  have := isClosed_incl D rfl m
  have w : incl k ≫ incl i = incl m ≫ incl j := by rw [incl_incl, incl_incl]
  have he : UEquiv (pairMap _ _ _ _ w) := by
    apply UEquiv.pairMap
    intro _ h
    apply h.toMV.square_proper _ _ _ _ _ w
    · rw [range_incl, range_incl]
      intro x hx
      rw [Set.mem_preimage, Set.mem_preimage, ← Scheme.Hom.comp_apply,
        ← SFT.comp_hom, incl_imm] at hx
      exact ⟨l.mem_imm x, hx.2⟩
    · apply IsProperExcision.of_closed_cover
      rw [range_incl, range_incl]
      intro x
      exact (cover _ (L.mem_imm x)).imp (fun h => ⟨L.mem_imm x, h⟩)
        (fun h => ⟨L.mem_imm x, h⟩)
  exact ⟨fun h => ⟨_, he.good.mp h.good⟩, fun h => ⟨_, he.good.mpr h.good⟩⟩

/-- Add a further cutting boundary. -/
lemma add_cut (L : X.Locus) (D E : Closeds X.X)
    (h : PurePair n L (L ⊓ closed X D))
    (k : PurePair (n-1) (L ⊓ closed X E) ((L ⊓ closed X E) ⊓ closed X D)) :
    PurePair n L (L ⊓ closed X (D ⊔ E)) := by
  refine h.triple ?_ inf_le_left
  have hc := excision (L ⊓ closed X (D ⊔ E)) D E (n := n-1) (fun _ hx => hx.2)
  rw [inf_assoc, ← closed_inf] at hc
  rw [inf_eq_right.mpr (le_sup_right : E ≤ D ⊔ E), inf_assoc L (closed X (D ⊔ E)),
    ← closed_inf, inf_eq_right.mpr (le_sup_left : D ≤ D ⊔ E)] at hc
  exact hc.mp k

end PurePair

/-! ## Goodness with a support condition and a boundary -/

def outgoing (L : X.Locus) (U : X.X.Opens) :=
  incl (show L ⊓ opens X U ≤ L from inf_le_left)

lemma range_outgoing (L : X.Locus) (U : X.X.Opens) :
    Set.range (outgoing L U).hom = L.imm.hom ⁻¹' (U : Set X.X) := by
  rw [outgoing, range_incl, coe_inf, Set.preimage_inter,
    show L.imm.hom ⁻¹' L = Set.univ from Set.eq_univ_of_forall L.mem_imm,
    Set.univ_inter, coe_opens]

instance (L : X.Locus) (U : X.X.Opens) :
    IsOpenImmersion (outgoing L U).hom :=
  isOpen_incl U rfl _

def column (L H : X.Locus) (U : X.X.Opens) :=
  pairMap (outgoing (L ⊓ H) U) (outgoing L U)
    (incl (inf_le_inf inf_le_left le_rfl)) (incl inf_le_left) (by simp [outgoing])

/-- Good in degree `n` for the pair consisting of the locus `L`
relative to its part in `H`, with supports away from `U`. -/
def Supported (n : ℤ) (L H : X.Locus) (U : X.X.Opens) : Prop :=
  Good n (cone (column L H U))

namespace Supported

lemma remove {L H : X.Locus} {U : X.X.Opens}
    (h : Supported (n+1) L H U) (k : PurePair n L (L ⊓ H)) :
    PurePair n (L ⊓ opens X U) ((L ⊓ opens X U) ⊓ H) := by
  rw [inf_right_comm]
  refine ⟨inf_le_inf inf_le_left le_rfl, ?_⟩
  unfold Supported column pairMap at h
  rw [Good.iso_iff (squareFlip ..)] at h
  exact .source _ k.good h

lemma _root_.OAI.NumberTheory.Transcendence.Cell.pairMap_comm
    {C : Type*} [Category* C] {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : C}
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} {f₃ : X₃ ⟶ Y₃} {f₄ : X₄ ⟶ Y₄}
    {a : X₁ ⟶ X₂} {b : X₂ ⟶ X₄} {c : X₁ ⟶ X₃} {d : X₃ ⟶ X₄}
    {a' : Y₁ ⟶ Y₂} {b' : Y₂ ⟶ Y₄} {c' : Y₁ ⟶ Y₃} {d' : Y₃ ⟶ Y₄}
    {sq₁ sq₂ sq₃ sq₄}
    (w : a ≫ b = c ≫ d) (w' : a' ≫ b' = c' ≫ d') :
    pairMap f₁ f₂ a a' sq₁ ≫ pairMap f₂ f₄ b b' sq₂ =
      pairMap f₁ f₃ c c' sq₃ ≫ pairMap f₃ f₄ d d' sq₄ := by
  unfold pairMap
  rw [coneMap_comp, coneMap_comp]
  congr 1
  · rw [← singleMap_comp, ← singleMap_comp, w]
  · rw [← singleMap_comp, ← singleMap_comp, w']

section

variable {f : Y ⟶ X} {L : X.Locus} {U : X.X.Opens} {M : Y.Locus}

def outMap (h : M ≤ L.pull f) (U : X.X.Opens) :=
  pairMap (outgoing M (f.hom ⁻¹ᵁ U)) (outgoing L U)
    (f.restrictLocus _ _ (inf_le_inf h le_rfl)) _ (f.restrictLocus_incl_comm _ _ _ h).symm

omit [IsLocallyNoetherian S] in
private lemma image_inter (M : Y.Locus) (H : X.Locus) (f : Y ⟶ X)
    [IsImmersion f.hom] :
    (M ⊓ H.pull f).image f = M.image f ⊓ H := by
  apply SetLike.coe_injective
  exact Set.image_inter_preimage ..

lemma outMap_equiv [IsImmersion f.hom] (h : M ≤ L.pull f)
    (E : X.X.Opens) (e : M.image f = L ⊓ opens X E)
    (cov : ∀ x ∈ L, x ∈ U ∨ x ∈ E) :
    UEquiv (outMap h U) := by
  let g := f.restrictLocus M L h
  have r : Set.range g.hom = L.imm.hom ⁻¹' (E : Set X.X) := by
    rw [f.range_restrictLocus, ← coe_image, e, coe_inf, Set.preimage_inter]
    have hl : L.imm.hom ⁻¹' L = Set.univ := Set.eq_univ_of_forall L.mem_imm
    rw [hl, Set.univ_inter, coe_opens]
  have : IsOpenImmersion g.hom := IsImmersion.isOpen_of_open_range _ (by
    rw [r]
    exact E.isOpen.preimage L.imm.hom.continuous)
  unfold outMap
  apply UEquiv.pairMap
  intro F P
  apply P.toMV.square
  · right
    apply IsOpenExcision.of_or
    rw [r]
    unfold outgoing
    rw [range_incl]
    intro x
    exact (cov _ (L.mem_imm x)).imp_left (fun h => ⟨L.mem_imm x, h⟩)
  · apply IsOpenImmersion.isPullback
    · rw [← SFT.comp_hom, ← SFT.comp_hom]
      exact congrArg SFT.Hom.hom (f.restrictLocus_incl_comm _ _ _ h)
    · apply SetLike.coe_injective
      change g.hom ⁻¹' Set.range _ = Set.range _
      rw [range_outgoing, range_outgoing]
      ext x
      rw [Set.mem_preimage, Set.mem_preimage, ← Scheme.Hom.comp_apply, ← SFT.comp_hom,
        f.restrictLocus_imm]
      rfl

end

lemma excision (L H : X.Locus) (U : X.X.Opens)
    (f : Y ⟶ X) [IsImmersion f.hom] (M : Y.Locus)
    (E : X.X.Opens) (e : M.image f = L ⊓ opens X E)
    (cov : ∀ x ∈ L, x ∈ U ∨ x ∈ E) :
    Supported n M (H.pull f) (f.hom ⁻¹ᵁ U) ↔ Supported n L H U := by
  have h := (image_le_iff f).mp (le_of_eq_of_le e inf_le_left)
  have h₂ : M ⊓ H.pull f ≤ (L ⊓ H).pull f := inf_le_inf h le_rfl
  have q := outMap_equiv h E e cov
  have q₂ := outMap_equiv h₂ E (by rw [image_inter, e, inf_right_comm])
    (fun x hx => cov x hx.1)
  refine (UEquiv.coneMap (column M (H.pull f) (f.hom ⁻¹ᵁ U)) (column L H U)
    q₂ q ?_).good
  unfold column outMap
  exact pairMap_comm (f.restrictLocus_incl_comm ..).symm (f.restrictLocus_incl_comm ..).symm

lemma pull (L H : X.Locus) (U : X.X.Opens)
    (f : Y ⟶ X) [IsImmersion f.hom] (E : X.X.Opens)
    (e : ∀ x ∈ L, x ∈ Set.range f.hom ↔ x ∈ E)
    (cov : ∀ x ∈ L, x ∉ U → x ∈ Set.range f.hom) :
    Supported n (L.pull f) (H.pull f) (f.hom ⁻¹ᵁ U) ↔ Supported n L H U := by
  refine excision L H U f _ E ?_ (fun x hx => or_iff_not_imp_left.mpr
    (fun hn => (e x hx).mp (cov x hx hn)))
  apply SetLike.coe_injective
  rw [coe_image, coe_pull, Set.image_preimage_eq_inter_range, coe_inf, coe_opens]
  ext x
  exact and_congr_right (e x)

lemma shrink (L H : X.Locus) (U E : X.X.Opens)
    (cov : ∀ x ∈ L, x ∉ U → x ∈ E) :
    Supported n (L ⊓ opens X E) H U ↔ Supported n L H U := by
  refine excision L H U (𝟙 X) _ E ?_
    (fun x hx => or_iff_not_imp_left.mpr (cov x hx))
  apply SetLike.coe_injective
  exact Set.image_id _

lemma opens_iff (H : X.Locus) (U V W : X.X.Opens)
    (e : ∀ x ∉ U, x ∈ V ↔ x ∈ W) :
    Supported n (opens X V) H U ↔ Supported n (opens X W) H U := by
  rw [← shrink _ H U W (fun x hx h => (e x h).mp hx),
    inf_comm, shrink _ H U V (fun x hx h => (e x h).mpr hx)]

/-! ## A product computation -/

section box
variable {L M : X.Locus} {R T : Y.Locus}

/-- A square of inclusions. -/
def tile {K L M N : X.Locus} (k₁ : K ≤ L) (k₂ : K ≤ M)
    (l : L ≤ N) (m : M ≤ N) : Cell (SFT S) :=
  cone (pairMap (incl k₁) (incl m) (incl k₂) (incl l) (by simp))

variable [Smooth R.sub.π] [Smooth T.sub.π]

private lemma boxIso_left (h : M ≤ L) :
    SFT.prodMap (incl h) (𝟙 _) ≫ (L.boxIso T).hom =
      (M.boxIso T).hom ≫ incl (box_mono h le_rfl) := by
  simpa using boxIso_nat M T h le_rfl

private lemma boxIso_right (L : X.Locus) (k : R ≤ T) :
    SFT.prodMap (𝟙 _) (incl k) ≫ (L.boxIso T).hom =
      (L.boxIso R).hom ≫ incl (box_mono le_rfl k) := by
  simpa using boxIso_nat L R le_rfl k

lemma box_square (h : M ≤ L) (k : R ≤ T) :
    Good n ((pair (incl h)).prodCell (pair (incl k))) ↔
      Good n (tile (box_mono (le_refl M) k) (box_mono h le_rfl)
        (box_mono h le_rfl) (box_mono le_rfl k)) := by
  refine (Good.iso_iff (PairBoundary.tensorSquareIso _ _ _)).trans ?_
  refine (UEquiv.coneMap _ _
    (UEquiv.of_iso (pairMap _ _ _ _ (boxIso_right M k).symm))
    (UEquiv.of_iso (pairMap _ _ _ _ (boxIso_right L k).symm)) ?_).good
  exact pairMap_comm (boxIso_left h).symm (boxIso_left h).symm

end box

lemma prism [IsReduced S] (L H : X.Locus)
    (h : PurePair n L (L ⊓ H)) :
    Supported (n+2)
      (L.pull (SFT.fst X (Axis S))) (H.pull (SFT.fst X (Axis S)))
      ((SFT.snd X (Axis S)).hom ⁻¹ᵁ away S) := by
  have : Smooth (Axis S).π := by infer_instance
  have : Smooth (punctured S).sub.π := smooth_opens _
  have : Smooth (⊤ : (Axis S).Locus).sub.π := smooth_opens (X := Axis S) ⊤
  have e := (box_square h.le (le_top (a := punctured S))).mp h.good.twist
  have q (K : X.Locus) :
      K.box (⊤ : (Axis S).Locus) = K.pull (SFT.fst X (Axis S)) := by
    simp [box]
  simp only [q] at e
  exact e

end Supported

/-! ## Deletion -/

abbrev Tube (Y : SFT S) := Y.prod (Axis S)
abbrev zslice (Y : SFT S) : Y ⟶ Tube Y := SFT.boxSlice Y (origin S)
abbrev zcut (Y : SFT S) : Closeds (Tube Y).X := SFT.sliceClosed Y (origin S)
abbrev foot (Y : SFT S) : Tube Y ⟶ Y := SFT.fst _ _

omit [IsLocallyNoetherian S] in
lemma zcut_compl (Y : SFT S) :
    (zcut Y).compl = (SFT.snd Y (Axis S)).hom ⁻¹ᵁ away S := rfl

lemma Supported.in_tube [IsReduced S] (V : (Tube Y).X.Opens) (H : (Tube Y).Locus)
    (vertical : (H.pull (zslice Y)).pull (foot Y) = H)
    (cut : PurePair n (opens _ V ⊓ closed _ (zcut Y))
      ((opens _ V ⊓ closed _ (zcut Y)) ⊓ H)) :
    Supported (n+2) (opens _ V) H (zcut Y).compl := by
  have rr : Set.range (zslice Y).hom = zcut Y := (SFT.coe_sliceClosed ..).symm
  have h := (PurePair.pull_iff cut.le (zslice Y)
    (fun _ hx => rr.symm.subset hx.2)).mpr cut
  simp only [pull_inf, zcut, zslice, pull_sliceClosed, inf_top_eq] at h
  have p := Supported.prism _ _ h
  rw [vertical, pull_opens, pull_opens, ← zcut_compl] at p
  refine (Supported.opens_iff H _ _ _ ?_).mp p
  intro y hy
  have hy' : y ∈ (zcut Y) := not_not.mp hy
  obtain ⟨x, rfl⟩ := rr.symm.subset hy'
  change (zslice Y).hom ((foot Y).hom ((zslice Y).hom x)) ∈ V ↔ _
  rw [SFT.boxSlice_fst_apply]

/-- Tube chart straightening a deletion and a cut. In chart coordinates
`(y,t)`, the deletion is at `t=0` and the cut is vertical.
The chart needn't cover everything, but should cover all the part of
the deletion under consideration. -/
def Aligned (P D H : Closeds X.X) (U : X.X.Opens) : Prop :=
  ∃ (Y : SFT S) (g : Tube Y ⟶ X) (E : X.X.Opens),
    IsImmersion g.hom ∧
    Set.range g.hom = (P : Set X.X) ∩ (E : Set X.X) ∧
    (∀ x ∈ P, x ∈ U → x ∈ D → x ∈ E) ∧
    g.hom ⁻¹' D = zcut Y ∧
    ∀ t, g.hom ((zslice Y).hom ((foot Y).hom t)) ∈ H ↔ g.hom t ∈ H

omit [IsLocallyNoetherian S] in
lemma Aligned.shrink {P D H : Closeds X.X} {U V : X.X.Opens}
    (h : Aligned P D H U) (le : V ≤ U) : Aligned P D H V := by
  obtain ⟨Y, g, E, i, r, c, d, v⟩ := h
  exact ⟨Y, g, E, i, r, fun _ hp hx => c _ hp (le hx), d, v⟩

/-- Relative purity in a tube chart. -/
lemma Aligned.pure_support [IsReduced S]
    {P D H : Closeds X.X} {U : X.X.Opens}
    (a : Aligned P D H U)
    (h : PurePair n ((closed X P ⊓ opens X U) ⊓ closed X D)
      (((closed X P ⊓ opens X U) ⊓ closed X D) ⊓ closed X H)) :
    Supported (n+2) (closed X P ⊓ opens X U) (closed X H) D.compl := by
  obtain ⟨Y, g, E, i, r, c, d, v⟩ := a
  have eq (x) (hx : x ∈ closed X P ⊓ opens X U) :
      x ∈ Set.range g.hom ↔ x ∈ E := by rw [r]; exact and_iff_right hx.1
  have cov (x) (hx : x ∈ closed X P ⊓ opens X U) (hd : x ∈ D) :
      x ∈ Set.range g.hom :=
    (eq x hx).mpr (c x hx.1 hx.2 hd)
  have p := (PurePair.pull_iff h.le g (fun x hx => cov x hx.1 hx.2)).mpr h
  have pP : (closed X P).pull g = ⊤ := top_unique (fun t _ => by
    have ht := r.subset (Set.mem_range_self (f := g.hom) t)
    exact ht.1)
  have pD : (closed X D).pull g = closed _ (zcut Y) := SetLike.coe_injective d
  simp only [pull_inf, pP, pD, top_inf_eq, pull_opens] at p
  refine (Supported.pull _ _ _ g E eq (fun x hx hd => cov x hx (not_not.mp hd))).mp ?_
  have : g.hom ⁻¹ᵁ D.compl = (zcut Y).compl :=
    SetLike.coe_injective (congrArg (·ᶜ) d)
  rw [pull_inf, pP, top_inf_eq, pull_opens, this]
  exact Supported.in_tube _ _ (ext v) p

/-! ## API for arrangement cutting -/

variable (X) in
def patch (U : X.X.Opens) (P : Closeds X.X) : X.Locus :=
  closed X P ⊓ opens X U

variable (X) in
/-- Good pair for a closed piece restricted to an open, relative to a
closed cutting boundary. -/
def Piece (n : ℤ) (U : X.X.Opens) (P H : Closeds X.X) : Prop :=
  PurePair n (patch X U P) (patch X U (P ⊓ H))

omit [IsLocallyNoetherian S] in
@[simp]
lemma mem_patch {U : X.X.Opens} {P : Closeds X.X} {x : X.X} :
    x ∈ patch X U P ↔ x ∈ P ∧ x ∈ U := Iff.rfl

omit [IsLocallyNoetherian S] in
lemma patch_inter (U : X.X.Opens) (P D : Closeds X.X) :
    patch X U P ⊓ closed X D = patch X U (P ⊓ D) :=
  inf_right_comm ..

omit [IsLocallyNoetherian S] in
lemma patch_opens (P : Closeds X.X) (U V : X.X.Opens) :
    patch X U P ⊓ opens X V = patch X (U ⊓ V) P :=
  inf_assoc ..

namespace Piece

variable {P Q H D : Closeds X.X} {U : X.X.Opens}

lemma eq_boundary (p : Piece X n U P H) (e : P ⊓ H = P ⊓ D) :
    Piece X n U P D := by
  rw [Piece, ← e]
  exact p

lemma of_le (h : P ≤ H) : Piece X n U P H := by
  rw [Piece, inf_eq_left.mpr h]
  exact PurePair.self ..

lemma of_cover (h : ∀ x ∈ P, x ∈ U → x ∈ H) : Piece X n U P H := by
  have e : patch X U (P ⊓ H) = patch X U P := le_antisymm
    (fun _ hx => ⟨hx.1.1, hx.2⟩) (fun _ hx => ⟨⟨hx.1, h _ hx.1 hx.2⟩, hx.2⟩)
  rw [Piece, e]
  exact PurePair.self ..

lemma boundary (p : Piece X n U P H) :
    PurePair n (patch X U P) (patch X U P ⊓ closed X H) := by
  rwa [patch_inter]

lemma cut (p : Piece X n U P H) (q : Piece X (n-1) U (P ⊓ D) H) :
    Piece X n U P (H ⊔ D) := by
  rw [Piece, ← patch_inter]
  exact PurePair.add_cut _ _ _ p.boundary (by rw [patch_inter]; exact q.boundary)

lemma delete [IsReduced S] (p : Piece X n U P H)
    (q : Piece X (n-1) U (P ⊓ D) H)
    (a : Aligned P D H U) : Piece X n (U ⊓ D.compl) P H := by
  have h : Supported (n+1) (patch X U P) (closed X H) D.compl := by
    rw [show n+1=n-1+2 by omega]
    apply a.pure_support
    rw [← patch, patch_inter]
    exact q.boundary
  rw [Piece, ← patch_inter, ← patch_opens]
  exact h.remove p.boundary

lemma excise (p : Piece X n U (P ⊓ D) H) (h : P ≤ H ⊔ D) :
    Piece X n U P H := by
  rw [Piece, ← patch_inter, ← PurePair.excision (patch X U P) H D (fun _ hx => h hx.1),
    patch_inter]
  exact p.boundary

lemma merge (p : Piece X n U P H) (q : Piece X n U Q H) (h : P ⊓ Q ≤ H) :
    Piece X n U (P ⊔ Q) H := by
  have l : Piece X n U ((P ⊔ Q) ⊓ (H ⊔ P)) H := by
    refine excise ?_ (inf_le_right : _ ≤ H ⊔ P)
    rw [inf_eq_right.mpr (le_inf le_sup_left le_sup_right : P ≤ _)]
    exact p
  have r : Piece X n U (P ⊔ Q) (H ⊔ P) := by
    refine excise ?_ (sup_le (le_trans le_sup_right le_sup_left) le_sup_right)
    rw [inf_eq_right.mpr (le_sup_right : Q ≤ P ⊔ Q)]
    refine q.eq_boundary ?_
    rw [inf_sup_left, sup_eq_left.mpr (le_inf inf_le_left ((inf_comm ..).le.trans h))]
  unfold Piece at *
  rw [inf_assoc, inf_eq_right.mpr (le_sup_left : H ≤ H ⊔ P)] at l
  exact r.transitive l

lemma sup {ι : Type*} (s : Finset ι) (p : ι → Closeds X.X)
    (hp : ∀ i ∈ s, Piece X n U (p i) H)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i ⊓ p j ≤ H) :
    Piece X n U (s.sup p) H := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_le bot_le
  | @insert a s ha ih =>
    rw [Finset.sup_insert]
    simp only [Finset.forall_mem_insert] at hp hd
    refine hp.1.merge (ih hp.2 (fun i hi => (hd.2 i hi).2)) ?_
    rw [Finset.sup_inf_distrib_left]
    exact Finset.sup_le fun i hi => hd.1.2 i hi (ne_of_mem_of_not_mem hi ha).symm

end Piece

end MixedTate.Modular.Segre
end OAI.NumberTheory.Transcendence
