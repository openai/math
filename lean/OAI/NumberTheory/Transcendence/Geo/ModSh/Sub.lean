module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.Fallback
public import OAI.NumberTheory.Transcendence.Geo.Topos.Quotient
public import OAI.NumberTheory.Transcendence.Deep.Comonad.Finite
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Subsheaves of modules

`M.Sub` is the type of subsheaves of a sheaf of modules. An element
is specified by submodules of the stalks with a proof that they are
open, i.e., membership of a section at a point implies membership
locally. This is the same as stability under the Godement comonad.

* `P.mod` subtype module
* Complete lattice of subsheaves, `core` right adjoint to taking stalks
* `map`, `comap`, `ker`, `range`
* `P.quotient`, `P.mkQ`, `P.liftQ`, `P.mapQ`
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Site (G)

variable {S : Site} {R : RingSh S}
variable {M : ModSh R} {N : ModSh R}

namespace ModSh

theorem coact_smul (M : ModSh R) (p : S.pt) (a : R p) (x : M p) :
    M.sheets.coact p (a • x) = R.sheets.coact p a • M.sheets.coact p x :=
  (inferInstance : R.sheets.HasSMul M.sheets).smul.coact p a x

/-- A subsheaf of modules. -/
@[ext]
structure Sub (M : ModSh R) where
  stalk (p : S.pt) : Submodule (R p) (M p)
  isOpen : M.sheets.Open (fun p x => x ∈ stalk p)

namespace Sub

instance : CoeFun M.Sub (fun _ => ∀ p, Submodule (R p) (M p)) := ⟨stalk⟩

@[implicit_reducible]
def modAux (P : M.Sub) : ModSh R where
  stalk p := P p
  sheets := P.isOpen.sub
  good_zero := M.good_zero
  good_add := M.good_add
  good_neg := M.good_neg
  good_smul := M.good_smul

abbrev mod (P : M.Sub) : ModSh R :=
  { P.modAux with
    stalk := fun p => P p
    instAddCommGroup := fun _ => inferInstance
    instModule := fun _ => inferInstance }

theorem good_mod_iff (P : M.Sub) {U : S.Obj} (s : P.mod.Fam U) :
    P.mod.Good s ↔ M.Good (fun p x => s p x) := Iff.rfl

def subtype (P : M.Sub) : P.mod.Hom M where
  stalk p := (P p).subtype
  good := P.isOpen.map_val

@[simp] theorem subtype_stalk (P : M.Sub) (p : S.pt) :
    P.subtype p = (P p).subtype := rfl

instance : PartialOrder M.Sub := PartialOrder.lift stalk (fun _ _ => Sub.ext)

theorem le_def {P Q : M.Sub} : P ≤ Q ↔ ∀ p, P p ≤ Q p := Iff.rfl

/-- The maximal subsheaf with stalks contained in the given submodules. -/
def core (A : ∀ p, Submodule (R p) (M p)) : M.Sub where
  stalk p := {
    carrier := {x | G.Pred (fun q y => y ∈ A q) (M.sheets.coact p x)}
    zero_mem' := by
      simp only [Set.mem_ofPred_eq, Sheets.coact_zero]
      exact G.pred_global p (fun q => (A q).zero_mem)
    add_mem' := by
      simp only [Set.mem_ofPred_eq, Sheets.coact_add]
      intro x y hx hy
      exact hx.map₂ hy (fun q _ _ => (A q).add_mem)
    smul_mem' := by
      simp only [Set.mem_ofPred_eq, coact_smul]
      intro a x hx
      exact (G.pred_true _).map₂ hx (fun q b _ _ => (A q).smul_mem b)
  }
  isOpen := by
    rw [Sheets.open_iff_coact]
    intro p x hx
    have h := G.Pred.dup hx
    rw [Sheets.dup_coact, G.pred_map_iff] at h
    exact h

theorem mem_core (A : ∀ p, Submodule (R p) (M p)) (p : S.pt) (x : M p) :
    x ∈ core A p ↔ G.Pred (fun q y => y ∈ A q) (M.sheets.coact p x) := Iff.rfl

theorem core_le (A : ∀ p, Submodule (R p) (M p)) : (core A).stalk ≤ A :=
  fun p x hx => by simpa using ((mem_core A p x).mp hx).extract

theorem gc_stalk_core : GaloisConnection (stalk (M := M)) core := fun P A =>
  ⟨fun h _ _ hx => (P.isOpen.coact hx).mono (fun q _ g => h q g),
    fun h => le_trans (show P.stalk ≤ _ from h) (core_le A)⟩

theorem open_of_le_core (A : ∀ p, Submodule (R p) (M p)) (h : A ≤ (core A).stalk) :
    M.sheets.Open (fun p x => x ∈ A p) :=
  (M.sheets.open_iff_coact _).mpr (fun p _ g => h p g)

def gciStalkCore : GaloisCoinsertion (stalk (M := M)) core where
  choice A h := ⟨A, open_of_le_core A h⟩
  gc := gc_stalk_core
  u_l_le _ := core_le _
  choice_eq A h := Sub.ext (le_antisymm h (core_le A))

instance : CompleteLattice M.Sub :=
  { gciStalkCore.liftCompleteLattice with
    top := ⟨⊤, M.sheets.open_true⟩
    le_top _ _ := le_top
    inf := fun P Q => ⟨P.stalk ⊓ Q.stalk, P.isOpen.and Q.isOpen⟩
    inf_le_left _ _ _ := inf_le_left
    inf_le_right _ _ _ := inf_le_right
    le_inf _ _ _ h g p := le_inf (h p) (g p) }

@[simp] theorem core_stalk (P : M.Sub) : core P.stalk = P := gciStalkCore.u_l_eq P

@[simp] theorem le_core_iff (P : M.Sub) (A : ∀ p, Submodule (R p) (M p)) :
    P ≤ core A ↔ P.stalk ≤ A := (gc_stalk_core P A).symm

@[simp] theorem top_stalk (p : S.pt) : (⊤ : M.Sub) p = ⊤ := rfl
@[simp] theorem bot_stalk (p : S.pt) : (⊥ : M.Sub) p = ⊥ := rfl

@[simp] theorem inf_stalk (P Q : M.Sub) (p : S.pt) : (P ⊓ Q) p = P p ⊓ Q p := rfl

@[simp] theorem sup_stalk (P Q : M.Sub) (p : S.pt) : (P ⊔ Q) p = P p ⊔ Q p := rfl

@[simp] theorem iSup_stalk {ι : Sort*} (F : ι → M.Sub) (p : S.pt) :
    (⨆ i, F i) p = ⨆ i, F i p := by
  rw [gc_stalk_core.l_iSup, iSup_apply]

@[simp] theorem iInf_stalk {ι : Type*} [Finite ι] (F : ι → M.Sub) (p : S.pt) :
    (⨅ i, F i) p = ⨅ i, F i p := by
  let Q : M.Sub := ⟨fun q => ⨅ i, F i q,
    (Sheets.open_forall (fun i => (F i).isOpen)).congr (by simp)⟩
  exact le_antisymm (le_iInf fun i => le_def.mp (iInf_le F i) p)
    (le_def.mp (show Q ≤ _ from le_iInf fun _ _ => iInf_le _ _) p)

/-- Span of an open set of generators. -/
def span (s : ∀ p, Set (M p)) (hs : M.sheets.Open (fun p x => x ∈ s p)) : M.Sub where
  stalk p := Submodule.span _ (s p)
  isOpen := by
    refine open_of_le_core _ (fun p => Submodule.span_le.mpr fun x hx => ?_)
    exact (hs.coact hx).mono (fun _ _ h => Submodule.subset_span h)

@[simp] theorem span_stalk (s : ∀ p, Set (M p)) (hs) (p : S.pt) :
    span s hs p = Submodule.span _ (s p) := rfl

theorem span_le (s : ∀ p, Set (M p)) (hs) (P : M.Sub) :
    span s hs ≤ P ↔ ∀ p, s p ⊆ P p := forall_congr' fun _ => Submodule.span_le

def map (f : M.Hom N) (P : M.Sub) : N.Sub where
  stalk p := (P p).map (f p)
  isOpen := P.isOpen.image f.good

def comap (f : M.Hom N) (Q : N.Sub) : M.Sub where
  stalk p := (Q p).comap (f p)
  isOpen := Q.isOpen.preimage f.good

@[simp] theorem map_stalk (f : M.Hom N) (P : M.Sub) (p : S.pt) :
    P.map f p = (P p).map (f p) := rfl

@[simp] theorem comap_stalk (f : M.Hom N) (Q : N.Sub) (p : S.pt) :
    Q.comap f p = (Q p).comap (f p) := rfl

theorem gc_map_comap (f : M.Hom N) : GaloisConnection (map f) (comap f) :=
  fun _ _ => forall_congr' fun _ => Submodule.map_le_iff_le_comap

def inclusion {P Q : M.Sub} (h : P ≤ Q) : P.mod.Hom Q.mod where
  stalk p := Submodule.inclusion (h p)
  good _ _ hs := hs

@[simp] theorem inclusion_stalk {P Q : M.Sub} (h : P ≤ Q) (p : S.pt) :
    inclusion h p = Submodule.inclusion (h p) := rfl

end Sub

namespace Hom

def ker (f : M.Hom N) : M.Sub := Sub.comap f ⊥

@[simp] theorem ker_stalk (f : M.Hom N) (p : S.pt) :
    f.ker p = LinearMap.ker (f p) := rfl

def range (f : M.Hom N) : N.Sub where
  stalk p := LinearMap.range (f p)
  isOpen := f.good.open_range

@[simp] theorem range_stalk (f : M.Hom N) (p : S.pt) :
    f.range p = LinearMap.range (f p) := rfl

theorem range_le_iff (f : M.Hom N) (Q : N.Sub) :
    f.range ≤ Q ↔ ∀ p x, f p x ∈ Q p :=
  ⟨fun h p x => h p ⟨x,rfl⟩, by rintro h p _ ⟨x,rfl⟩; exact h p x⟩

theorem ker_eq_bot (f : M.Hom N) : f.ker = ⊥ ↔ ∀ p, Function.Injective (f p) := by
  simp [Sub.ext_iff, funext_iff, LinearMap.ker_eq_bot]

theorem range_eq_top (f : M.Hom N) : f.range = ⊤ ↔ ∀ p, Function.Surjective (f p) := by
  simp [Sub.ext_iff, funext_iff, LinearMap.range_eq_top]

theorem range_le_ker_iff {L : ModSh R} (f : M.Hom N) (g : N.Hom L) :
    f.range ≤ g.ker ↔ g.comp f = 0 := by
  rw [Sub.le_def, Hom.ext_iff, funext_iff]
  exact forall_congr' fun _ => LinearMap.range_le_ker_iff

def codRestrict (f : M.Hom N) (Q : N.Sub) (h : ∀ p x, f p x ∈ Q p) :
    M.Hom Q.mod where
  stalk p := (f p).codRestrict _ (h p)
  good _ _ hs := f.good hs

@[simp] theorem codRestrict_stalk (f : M.Hom N) (Q : N.Sub) (h) (p : S.pt) :
    f.codRestrict Q h p = (f p).codRestrict _ (h p) := rfl

def restrict (f : M.Hom N) {P : M.Sub} {Q : N.Sub} (h : P ≤ Q.comap f) :
    P.mod.Hom Q.mod where
  stalk p := (f p).restrict (fun _ hx => h p hx)
  good _ _ hs := f.good hs

@[simp] theorem restrict_stalk (f : M.Hom N) {P : M.Sub} {Q : N.Sub}
    (h : P ≤ Q.comap f) (p : S.pt) :
    f.restrict h p = (f p).restrict (fun _ hx => h p hx) := rfl

end Hom

namespace Sub

@[simp] theorem range_subtype (P : M.Sub) : P.subtype.range = P := by ext; simp

@[simp] theorem ker_subtype (P : M.Sub) : P.subtype.ker = ⊥ := by ext; simp

theorem subtype_injective (P : M.Sub) (p : S.pt) : Function.Injective (P.subtype p) :=
  Subtype.val_injective

end Sub

end ModSh

/-! ## Quotients -/

namespace Sheets

theorem kernelPairOpen_of_open_ker
    {A : S.pt → Type*} {B : S.pt → Type*}
    [∀ p, AddCommGroup (A p)] [∀ p, AddCommGroup (B p)]
    {a : Sheets A} [a.Additive] (f : ∀ p, A p →+ B p)
    (hk : a.Open (fun p x => f p x = 0)) :
    a.KernelPairOpen (fun p => f p) := by
  intro U s t hs ht p x e
  obtain ⟨V, y, i, h, g⟩ := hk (hs.sub ht) x (by simp [e])
  exact ⟨V, y, i, h, fun q z => by simpa [sub_eq_zero] using g q z⟩

end Sheets

namespace ModSh.Sub

variable (P : M.Sub)

theorem kernelPairOpen_mkQ : M.sheets.KernelPairOpen (fun p => (P p).mkQ) :=
  Sheets.kernelPairOpen_of_open_ker (fun p => (P p).mkQ.toAddMonoidHom)
    (P.isOpen.congr fun _ _ => (Submodule.Quotient.mk_eq_zero _).symm)

def quotientSheets : Sheets (fun p => M p ⧸ P p) :=
  M.sheets.quotient _ P.kernelPairOpen_mkQ (fun p => (P p).mkQ_surjective)

theorem map_mkQ : M.sheets.Map P.quotientSheets (fun p => (P p).mkQ) :=
  Sheets.map_quotient _ _

theorem additive_quotientSheets : P.quotientSheets.Additive :=
  Sheets.Map.additive_of_surjective (fun p => (P p).mkQ.toAddMonoidHom) P.map_mkQ
    (fun p => (P p).mkQ_surjective)

theorem smul_quotientSheets :
    R.sheets.Map₂ P.quotientSheets P.quotientSheets (fun _ => (· • ·)) :=
  Sheets.Map₂.of_surjective (RingSh.Hom.id R).good (fun _ => Function.surjective_id)
    P.map_mkQ (fun p => (P p).mkQ_surjective)
    (fun _ _ _ ha hs => P.map_mkQ (M.good_smul ha hs))

@[implicit_reducible]
def quotientAux : ModSh R where
  stalk p := M p ⧸ P p
  sheets := P.quotientSheets
  good_zero := P.additive_quotientSheets.zero _
  good_add h g := P.additive_quotientSheets.add h g
  good_neg h := P.additive_quotientSheets.neg h
  good_smul h g := P.smul_quotientSheets h g

abbrev quotient : ModSh R :=
  { P.quotientAux with
    stalk := fun p => M p ⧸ P p
    instAddCommGroup := fun _ => inferInstance
    instModule := fun _ => inferInstance }

def mkQ : M.Hom P.quotient where
  stalk p := (P p).mkQ
  good := P.map_mkQ

@[simp] theorem mkQ_stalk (p : S.pt) : P.mkQ p = (P p).mkQ := rfl

theorem mkQ_surjective (p : S.pt) : Function.Surjective (P.mkQ p) :=
  (P p).mkQ_surjective

@[simp] theorem ker_mkQ : P.mkQ.ker = P := by ext; simp

@[simp] theorem range_mkQ : P.mkQ.range = ⊤ := P.mkQ.range_eq_top.mpr P.mkQ_surjective

@[simp] theorem mkQ_comp_subtype : P.mkQ.comp P.subtype = 0 := by
  rw [← Hom.range_le_ker_iff, ker_mkQ, range_subtype]

def liftQ (f : M.Hom N) (h : P ≤ f.ker) : P.quotient.Hom N where
  stalk p := (P p).liftQ (f p) (h p)
  good := P.mkQ.good.of_surjective P.mkQ_surjective f.good

@[simp] theorem liftQ_stalk (f : M.Hom N) (h) (p : S.pt) :
    P.liftQ f h p = (P p).liftQ (f p) (h p) := rfl

@[simp] theorem liftQ_comp_mkQ (f : M.Hom N) (h) :
    (P.liftQ f h).comp P.mkQ = f := by ext; rfl

def mapQ (Q : N.Sub) (f : M.Hom N) (h : P ≤ Q.comap f) :
    P.quotient.Hom Q.quotient where
  stalk p := (P p).mapQ (Q p) (f p) (h p)
  good := P.mkQ.good.of_surjective P.mkQ_surjective (Q.mkQ.comp f).good

@[simp] theorem mapQ_stalk (Q : N.Sub) (f : M.Hom N) (h) (p : S.pt) :
    P.mapQ Q f h p = (P p).mapQ (Q p) (f p) (h p) := rfl

@[simp] theorem mapQ_comp_mkQ (Q : N.Sub) (f : M.Hom N) (h) :
    (P.mapQ Q f h).comp P.mkQ = Q.mkQ.comp f := by ext; rfl

end ModSh.Sub

end OAI.NumberTheory.Transcendence
