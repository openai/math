module

public import OAI.NumberTheory.Langlands.WDOps
public import OAI.NumberTheory.Langlands.WD.Morphism
public import OAI.NumberTheory.Langlands.FRep.FRepOp

/-!
# Direct sums of pairs
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (A B C D : WD k W)

instance : Subsingleton (0 : WD k W) := inferInstanceAs (Subsingleton Unit)

@[simp] theorem iso_zero_iff : A.Iso 0 ↔ A.r.dim = 0 := by
  refine ⟨fun h => A.r.iso_zero_iff.mp h.r, fun h => ?_⟩
  obtain ⟨e⟩ := A.r.iso_zero_iff.mpr h
  exact ⟨⟨e, fun _ => Subsingleton.elim ..⟩⟩

/-! ### Binary sums -/

def fst : (A.prod B).Hom A := ⟨A.r.fst B.r, fun _ => rfl⟩

def snd : (A.prod B).Hom B := ⟨A.r.snd B.r, fun _ => rfl⟩

def inl : A.Hom (A.prod B) := ⟨A.r.inl B.r, fun _ => Prod.ext rfl (map_zero B.N).symm⟩

def inr : B.Hom (A.prod B) := ⟨A.r.inr B.r, fun _ => Prod.ext (map_zero A.N).symm rfl⟩

@[simp] theorem fst_apply (x : A.prod B) : A.fst B x = x.1 := rfl
@[simp] theorem snd_apply (x : A.prod B) : A.snd B x = x.2 := rfl
@[simp] theorem inl_apply (x : A) : A.inl B x = (x, 0) := rfl
@[simp] theorem inr_apply (x : B) : A.inr B x = (0, x) := rfl

section

variable {A B C D}

def Hom.prod (f : A.Hom B) (g : A.Hom C) : A.Hom (B.prod C) :=
  ⟨f.r.prod g.r, fun x => Prod.ext (f.map_N x) (g.map_N x)⟩

@[simp] theorem Hom.prod_apply (f : A.Hom B) (g : A.Hom C) (x : A) :
    f.prod g x = (f x, g x) := rfl

def Hom.coprod (f : A.Hom C) (g : B.Hom C) : (A.prod B).Hom C :=
  f.comp (A.fst B) + g.comp (A.snd B)

@[simp] theorem Hom.coprod_apply (f : A.Hom C) (g : B.Hom C) (x : A.prod B) :
    f.coprod g x = f x.1 + g x.2 := rfl

def Hom.prodMap (f : A.Hom B) (g : C.Hom D) : (A.prod C).Hom (B.prod D) :=
  ⟨f.r.prodMap g.r, fun x => Prod.ext (f.map_N x.1) (g.map_N x.2)⟩

@[simp] theorem Hom.prodMap_apply (f : A.Hom B) (g : C.Hom D) (x : A.prod C) :
    f.prodMap g x = (f x.1, g x.2) := rfl

def Equiv.prodCongr (e : A.Equiv B) (d : C.Equiv D) : (A.prod C).Equiv (B.prod D) :=
  ⟨e.r.prodCongr d.r, fun x => Prod.ext (e.map_N x.1) (d.map_N x.2)⟩

@[simp] theorem Equiv.prodCongr_apply (e : A.Equiv B) (d : C.Equiv D) (x : A.prod C) :
    e.prodCongr d x = (e x.1, d x.2) := rfl

theorem Iso.prod : A.Iso B → C.Iso D → (A.prod C).Iso (B.prod D)
  | ⟨e⟩, ⟨d⟩ => (e.prodCongr d).iso

end

def prodComm : (A.prod B).Equiv (B.prod A) :=
  .ofLinear (.prodComm k A B) (fun _ _ => rfl) (fun _ => rfl)

def prodAssoc : ((A.prod B).prod C).Equiv (A.prod (B.prod C)) :=
  .ofLinear (.prodAssoc k A B C) (fun _ _ => rfl) (fun _ => rfl)

theorem prod_comm : (A.prod B).Iso (B.prod A) := (A.prodComm B).iso

theorem prod_assoc : ((A.prod B).prod C).Iso (A.prod (B.prod C)) := (A.prodAssoc B C).iso

theorem prod_zero : (A.prod 0).Iso A :=
  ⟨.ofLinear (.prodUnique (M := A) (M₂ := Unit)) (fun _ _ => rfl) (fun _ => rfl)⟩

theorem zero_prod : ((0 : WD k W).prod A).Iso A := (prod_comm ..).trans (A.prod_zero)

/-! ### Finite families -/

variable {ι κ : Type} [Finite ι] [Finite κ] (X Y : ι → WD k W)

/-- Projection. -/
def proj (i : ι) : (pi X).Hom (X i) :=
  .ofLinear (LinearMap.proj i) (fun _ _ => rfl) (fun _ => rfl)

@[simp] theorem proj_apply (i : ι) (x : pi X) : proj X i x = x i := rfl

section

variable {A X Y}

/-- Map to a product. -/
def Hom.pi (f : ∀ i, A.Hom (X i)) : A.Hom (pi X) :=
  .ofLinear (LinearMap.pi fun i => (f i).toLinearMap)
    (fun g x => funext fun i => (f i).intertwine g x)
    (fun x => funext fun i => (f i).map_N x)

@[simp] theorem Hom.pi_apply (f : ∀ i, A.Hom (X i)) (x : A) (i : ι) :
    pi f x i = f i x := rfl

def Hom.piMap (f : ∀ i, (X i).Hom (Y i)) : (WD.pi X).Hom (WD.pi Y) :=
  pi fun i => (f i).comp (proj X i)

@[simp] theorem Hom.piMap_apply (f : ∀ i, (X i).Hom (Y i)) (x : WD.pi X) (i : ι) :
    piMap f x i = f i (x i) := rfl

def Equiv.piCongr (e : ∀ i, (X i).Equiv (Y i)) : (pi X).Equiv (pi Y) :=
  ⟨FRep.Equiv.piCongr fun i => (e i).r, fun x => funext fun i => (e i).map_N (x i)⟩

@[simp] theorem Equiv.piCongr_apply (e : ∀ i, (X i).Equiv (Y i)) (x : pi X) (i : ι) :
    piCongr e x i = e i (x i) := rfl

theorem Iso.pi (e : ∀ i, (X i).Iso (Y i)) : (pi X).Iso (pi Y) :=
  (Equiv.piCongr fun i => Classical.choice (e i)).iso

end

section

variable [DecidableEq ι]

/-- Inclusion. -/
def single (i : ι) : (X i).Hom (pi X) :=
  .ofLinear (LinearMap.single k (fun j => (X j : Type)) i)
    (fun g x => funext fun j => by
      change (Pi.single i _ : ∀ j, X j) j = (X j).r.ρ g ((Pi.single i x : ∀ j, X j) j)
      obtain rfl | h := eq_or_ne j i
      · simp
      · simp [h])
    (fun x => funext fun j => by
      change (Pi.single i _ : ∀ j, X j) j = (X j).N ((Pi.single i x : ∀ j, X j) j)
      obtain rfl | h := eq_or_ne j i
      · simp
      · simp [h])

theorem single_apply (i : ι) (x : X i) :
    single X i x = (Pi.single i x : ∀ j, X j) := rfl

@[simp] theorem single_apply_same (i : ι) (x : X i) :
    single X i x i = x := by rw [single_apply, Pi.single_eq_same]

@[simp] theorem single_apply_of_ne {j i : ι} (h : j ≠ i) (x : X i) :
    single X i x j = 0 := by rw [single_apply, Pi.single_eq_of_ne h]

theorem single_injective (i : ι) : Function.Injective (single X i) :=
  Function.LeftInverse.injective (g := proj X i) (single_apply_same X i)

end

theorem proj_surjective (i : ι) : Function.Surjective (proj X i) := by
  classical
  exact fun x => ⟨single X i x, single_apply_same X i x⟩

section

variable {ι : Type} [Fintype ι] {X : ι → WD k W} {A}

@[simp] theorem sum_single [DecidableEq ι] (x : pi X) :
    (∑ i, single X i (x i)) = x := by
  funext i
  change proj X i (∑ j, single X j (x j)) = x i
  rw [map_sum, Finset.sum_eq_single i]
  · exact single_apply_same ..
  · exact fun _ _ h => single_apply_of_ne _ h.symm _
  · simp

/-- Map from a sum. -/
def Hom.copi (f : ∀ i, (X i).Hom A) : (WD.pi X).Hom A :=
  ∑ i, (f i).comp (proj X i)

theorem Hom.copi_apply (f : ∀ i, (X i).Hom A) (x : WD.pi X) :
    copi f x = ∑ i, f i (x i) := by rw [copi, sum_apply]; rfl

@[simp] theorem Hom.copi_apply_single [DecidableEq ι]
    (f : ∀ i, (X i).Hom A) (i : ι) (x : X i) :
    copi f (single X i x) = f i x := by
  rw [copi_apply, Finset.sum_eq_single i]
  · rw [single_apply_same]
  · intro j _ h; rw [single_apply_of_ne _ h, map_zero]
  · simp

end

variable {X A} in
theorem Hom.ext_pi [DecidableEq ι] {f g : (WD.pi X).Hom A}
    (h : ∀ i x, f (single X i x) = g (single X i x)) : f = g := by
  let := Fintype.ofFinite ι
  ext x
  rw [← sum_single x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => h i (x i)

/-! ### Structural isomorphisms -/

theorem pi_option (X : Option ι → WD k W) :
    (pi X).Iso ((X none).prod (pi fun i => X (some i))) :=
  ⟨.ofLinear (.piOptionEquivProd k (M := fun i => (X i : Type)))
    (fun _ _ => rfl) (fun _ => rfl)⟩

theorem pi_empty [IsEmpty ι] : (pi X).Iso 0 := by
  let := Fintype.ofFinite ι
  simp

def piReindex (e : κ ≃ ι) : (pi X).Equiv (pi fun j => X (e j)) :=
  ⟨FRep.piReindex _ e, fun _ => rfl⟩

@[simp] theorem piReindex_apply (e : κ ≃ ι) (x : pi X) (j : κ) :
    piReindex X e x j = x (e j) := rfl

theorem pi_reindex (e : κ ≃ ι) : (pi X).Iso (pi fun j => X (e j)) :=
  (piReindex X e).iso

/-- Pass an iff on binary sums to finite families. -/
theorem pi_iff (P : WD k W → Prop) (hi : ∀ {A B : WD k W}, A.Iso B → (P A ↔ P B))
    (hz : P 0) (hp : ∀ A B : WD k W, P (A.prod B) ↔ P A ∧ P B) :
    P (pi X) ↔ ∀ i, P (X i) := by
  let := Fintype.ofFinite ι
  suffices ∀ ι [Fintype ι], ∀ X : ι → WD k W, P (pi X) ↔ ∀ i, P (X i) from this _ X
  apply Fintype.induction_empty_option
  · intro α β _ e ih X
    let := Fintype.ofEquiv β e.symm
    rw [hi (pi_reindex X e), ih]
    symm
    exact e.symm.forall_congr_left
  · intro X; rw [hi (pi_empty X)]; simp [hz]
  · intro α _ ih X
    rw [hi (pi_option X), hp, ih, Option.forall]

/-- Repeated sum. -/
@[instance_reducible]
def copies (n : ℕ) : WD k W := pi fun _ : Fin n => A

@[simp] theorem r_copies (n : ℕ) : (A.copies n).r = A.r.copies n := rfl

end OAI.NumberTheory.Langlands.WD
