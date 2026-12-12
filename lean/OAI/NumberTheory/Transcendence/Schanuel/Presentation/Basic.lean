module

public import OAI.NumberTheory.Transcendence.Tensor.Layout.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Register
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Matrix Classical
open scoped Kronecker

variable {I X Y Z T : Type}

/-- Surjectivity as column-vector operator. -/
def Surj [Fintype X] (A : Matrix Y X ℂ) : Prop := Function.Surjective A.mulVec

/-- Injectivity as column-vector operator. -/
def Inj [Fintype X] (A : Matrix Y X ℂ) : Prop := Function.Injective A.mulVec

lemma kron_mulVec [Fintype X] [Fintype Z] (A : Matrix Y X ℂ) (B : Matrix T Z ℂ)
    (v : X × Z → ℂ) (y : Y) (t : T) :
    ((A ⊗ₖ B) *ᵥ v) (y,t) = (A *ᵥ (fun x => (B *ᵥ (fun z => v (x,z))) t)) y := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, mul_assoc, Finset.mul_sum]

namespace Surj

variable [Fintype X] {A : Matrix Y X ℂ}

lemma one [DecidableEq X] : Surj (1 : Matrix X X ℂ) :=
  fun v => ⟨v, one_mulVec v⟩

lemma mul [Fintype Y] {B : Matrix Z Y ℂ} (hB : Surj B) (hA : Surj A) :
    Surj (B * A) := fun z => by
  obtain ⟨y,rfl⟩ := hB z
  obtain ⟨x,rfl⟩ := hA y
  exact ⟨x, (mulVec_mulVec ..).symm⟩

lemma rows (hA : Surj A) {f : Z → Y} (hf : Function.Injective f) :
    Surj (A.submatrix f id) := fun v => by
  obtain ⟨u,hu⟩ := hA (Function.extend f v 0)
  exact ⟨u, funext fun z => (congrFun hu (f z)).trans (hf.extend_apply ..)⟩

variable [Fintype Z] {B : Matrix T Z ℂ}

lemma kron (hA : Surj A) (hB : Surj B) : Surj (A ⊗ₖ B) := fun v => by
  choose u hu using fun t => hA (fun y => v (y,t))
  choose w hw using fun x => hB (fun t => u t x)
  refine ⟨Function.uncurry w, ?_⟩
  ext ⟨y,t⟩
  rw [kron_mulVec]
  simp [Function.uncurry, hw, hu]

lemma blocks (hA : Surj A) (hB : Surj B) : Surj (fromBlocks A 0 0 B) := fun v => by
  obtain ⟨a,ha⟩ := hA (v ∘ Sum.inl)
  obtain ⟨b,hb⟩ := hB (v ∘ Sum.inr)
  refine ⟨Sum.elim a b, ?_⟩
  simp [fromBlocks_mulVec, ha, hb]

end Surj

/-- A format of quantum ports, with vertical sites.
See module doc. -/
structure PortLayout where
  port : Type
  [fintype : Fintype port]
  [nonempty : Nonempty port]
  net : Layout ℝ port

attribute [instance] PortLayout.fintype PortLayout.nonempty

namespace PortLayout

@[implicit_reducible]
def atom (y : ℝ) (X : Type) [Fintype X] [Nonempty X] : PortLayout where
  port := X
  net := .atom y _

@[implicit_reducible]
def prod (m n : PortLayout) : PortLayout where
  port := m.port × n.port
  net := m.net.prod n.net

/-- The finite sites of a port layout, including zero. -/
def sites (m : PortLayout) : Finset ℝ := insert 0 m.net.finite_supp.toFinset

@[simp] theorem zero_mem_sites (m : PortLayout) : 0 ∈ m.sites := Finset.mem_insert_self ..

theorem mem_sites (m : PortLayout) (y : ℝ) :
    y ∈ m.sites ↔ y = 0 ∨ y ∈ m.net.supp := by simp [sites]

theorem sites_nonempty (m : PortLayout) : m.sites.Nonempty := ⟨0,m.zero_mem_sites⟩

def rad (m : PortLayout) : ℝ := m.sites.sup' m.sites_nonempty abs

theorem rad_le_iff (m : PortLayout) (r : ℝ) :
    m.rad ≤ r ↔ ∀ y ∈ m.sites, |y| ≤ r := Finset.sup'_le_iff _ _

theorem le_rad (m : PortLayout) {y : ℝ} (h : y ∈ m.sites) : |y| ≤ m.rad :=
  (m.rad_le_iff _).1 le_rfl y h

theorem rad_nonneg (m : PortLayout) : 0 ≤ m.rad :=
  (abs_nonneg _).trans (m.le_rad m.zero_mem_sites)

theorem rad_atom_le (y : ℝ) (X : Type) [Fintype X] [Nonempty X] :
    (atom y X).rad ≤ |y| := by
  rw [rad_le_iff]
  intro z hz
  rcases (mem_sites ..).mp hz with rfl | hz
  · rw [abs_zero]; exact abs_nonneg _
  · have : z = y := Layout.supp_atom _ _ hz
    exact this ▸ le_rfl

theorem rad_prod_le (m n : PortLayout) :
    (m.prod n).rad ≤ max m.rad n.rad := by
  rw [rad_le_iff]
  intro z hz
  rcases (mem_sites ..).mp hz with rfl | hz
  · exact le_max_of_le_left (m.le_rad m.zero_mem_sites)
  rcases Layout.supp_prod _ _ hz with h|h
  · exact le_max_of_le_left (m.le_rad ((m.mem_sites z).mpr (.inr h)))
  · exact le_max_of_le_right (n.le_rad ((n.mem_sites z).mpr (.inr h)))

variable [Fintype I] (m : I → PortLayout)

def tagSites : Finset ℝ := Finset.univ.biUnion fun i => (m i).sites

theorem mem_tagSites {y : ℝ} : y ∈ tagSites m ↔ ∃ i, y ∈ (m i).sites := by
  simp [tagSites]

variable [Nonempty I]

theorem zero_mem_tagSites : 0 ∈ tagSites m := (mem_tagSites ..).mpr
  ⟨Classical.ofNonempty, zero_mem_sites _⟩

/-- Tagged direct sum port layout. A convenient implementation puts *all*
ports in parallel (inactive ports set to default) together with selectors at
every site (including zero). -/
@[implicit_reducible]
def sigma : PortLayout where
  port := (∀ i, (m i).port) × (tagSites m → I)
  net := (Layout.pi (fun i => (m i).net)).prod
    (Layout.shared (fun y : tagSites m => (y : ℝ)) I)

theorem sites_sigma_subset : (sigma m).sites ⊆ tagSites m := by
  intro y hy
  rcases (mem_sites ..).mp hy with rfl | hy
  · exact zero_mem_tagSites m
  rcases Layout.supp_prod _ _ hy with h|h
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (Layout.supp_pi _ h)
    exact (mem_tagSites ..).mpr ⟨i,(mem_sites ..).mpr (.inr hi)⟩
  · obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (Layout.supp_pi _ h)
    have : y = (z : ℝ) := Layout.supp_atom _ _ hz
    exact this ▸ z.2

theorem rad_sigma_le {r : ℝ} (h : ∀ i, (m i).rad ≤ r) : (sigma m).rad ≤ r := by
  rw [rad_le_iff]
  intro y hy
  obtain ⟨i,hi⟩ := (mem_tagSites ..).mp (sites_sigma_subset m hy)
  exact ((m i).le_rad hi).trans (h i)

/-- Including an active sector into a tagged sum. -/
def tag (i : I) (p : (m i).port) : (sigma m).port :=
  (Function.update (β := fun j => (m j).port) (fun _ => Classical.ofNonempty) i p,
    fun _ => i)

theorem tag_injective (i : I) : Function.Injective (tag m i) := by
  intro p q h
  have := congrArg (fun r : (sigma m).port => r.1 i) h
  simpa [tag] using this

theorem tag_sector {i j : I} {p : (m i).port} {q : (m j).port} {y : ℝ}
    (hy : y ∈ tagSites m)
    (h : (sigma m).net.rel y (tag m i p) (tag m j q)) : i = j :=
  h.2 ⟨y,hy⟩ rfl

theorem tag_rel (i : I) (p q : (m i).port) (y : ℝ) :
    (sigma m).net.rel y (tag m i p) (tag m i q) ↔ (m i).net.rel y p q := by
  constructor
  · intro h
    simpa [tag] using h.1 i
  · intro h
    refine ⟨fun j => ?_, fun _ _ => rfl⟩
    by_cases hj : j = i
    · subst j
      simpa [tag]
    · simp [tag, hj]

theorem tag_sigma_injective :
    Function.Injective (fun z : Σ i, (m i).port => tag m z.1 z.2) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ h
  change tag m i p = tag m j q at h
  have : i = j := tag_sector m (p := p) (q := q) (zero_mem_tagSites m)
    (by rw [h])
  subst j
  cases tag_injective m i h
  rfl

end PortLayout

/-- Presentation generator. -/
structure Gen (X : Type) where
  portLayout : PortLayout
  mat : Matrix X portLayout.port ℂ
  surj : Surj mat

namespace Gen

/-- Canonical extension of the identity matrix on a single leg to
a generator. -/
@[implicit_reducible]
def wire (y : ℝ) (X : Type) [Fintype X] [Nonempty X] : Gen X where
  portLayout := .atom y X
  mat := (1 : Matrix X X ℂ)
  surj := Surj.one

lemma wire_mat (y : ℝ) (X : Type) [Fintype X] [Nonempty X] [DecidableEq X] :
    (wire y X).mat = (1 : Matrix X X ℂ) := by
  unfold wire
  congr!

@[implicit_reducible]
def prod (g : Gen X) (h : Gen Y) : Gen (X × Y) where
  portLayout := g.portLayout.prod h.portLayout
  mat := g.mat ⊗ₖ h.mat
  surj := g.surj.kron h.surj

@[implicit_reducible]
def push (g : Gen X) [Fintype X] (M : Matrix Y X ℂ) (h : Surj M) : Gen Y where
  portLayout := g.portLayout
  mat := M * g.mat
  surj := h.mul g.surj

@[implicit_reducible]
def rows (g : Gen X) (f : Y → X) (hf : Function.Injective f) : Gen Y where
  portLayout := g.portLayout
  mat := g.mat.submatrix f id
  surj := g.surj.rows hf

variable [Fintype I] [Nonempty I] {A : I → Type} (g : ∀ i, Gen (A i))

def sigmaMat : Matrix (Sigma A) (PortLayout.sigma (fun i => (g i).portLayout)).port ℂ :=
  Matrix.of fun z => Function.extend (PortLayout.tag _ z.1) ((g z.1).mat z.2) 0

theorem sigmaMat_mulVec (v : (PortLayout.sigma (fun i => (g i).portLayout)).port → ℂ)
    (i : I) (x : A i) :
    ((sigmaMat g) *ᵥ v) ⟨i,x⟩ = ((g i).mat *ᵥ (v ∘ PortLayout.tag (fun i => (g i).portLayout) i)) x := by
  unfold sigmaMat mulVec dotProduct
  dsimp
  symm
  apply Fintype.sum_of_injective _ (PortLayout.tag_injective (fun i => (g i).portLayout) i)
  · intro p hp
    rw [Function.extend_apply' _ _ _ hp, Pi.zero_apply, zero_mul]
  · intro p
    rw [(PortLayout.tag_injective ..).extend_apply]

/-- Tagged direct sum. -/
@[implicit_reducible]
def sigma : Gen (Sigma A) where
  portLayout := PortLayout.sigma (fun i => (g i).portLayout)
  mat := sigmaMat g
  surj u := by
    let m := fun i => (g i).portLayout
    choose v hv using fun i => (g i).surj (fun x => u ⟨i,x⟩)
    let w := Function.extend (fun z : Σ i, (m i).port => PortLayout.tag m z.1 z.2)
      (fun z => v z.1 z.2) 0
    refine ⟨w,?_⟩
    ext ⟨i,x⟩
    have e : w ∘ PortLayout.tag m i = v i :=
      funext fun p => (PortLayout.tag_sigma_injective m).extend_apply (fun z => v z.1 z.2) 0 ⟨i,p⟩
    rw [sigmaMat_mulVec, e, hv]

theorem sigma_mat_tag (i : I) (x : A i) (p : (g i).portLayout.port) :
    (sigma g).mat ⟨i,x⟩ (PortLayout.tag (fun i => (g i).portLayout) i p) = (g i).mat x p :=
  (PortLayout.tag_injective (fun i => (g i).portLayout) i).extend_apply ((g i).mat x) 0 p

theorem sigma_mat_eq_zero (i : I) (x : A i) (q : (sigma g).portLayout.port)
    (hq : q ∉ Set.range (PortLayout.tag (fun i => (g i).portLayout) i)) :
    (sigma g).mat ⟨i,x⟩ q = 0 :=
  Function.extend_apply' (f := PortLayout.tag (fun i => (g i).portLayout) i) ((g i).mat x) 0 q hq

end Gen

/-- (Normal form of a) positive primitive presentation. -/
structure PP (X : Type) where
  K : Type
  [fintype : Fintype K]
  gen : Gen (K ⊕ X)

attribute [instance] PP.fintype

/-- Generators are presentations with no equations. -/
@[implicit_reducible]
def Gen.pp (g : Gen X) : PP X where
  K := Empty
  gen := g.rows _ (Equiv.emptySum _ _).injective

namespace PP

abbrev portLayout (p : PP X) := p.gen.portLayout

/-- The conditioning rows. -/
@[implicit_reducible]
def cond (p : PP X) : Gen p.K :=
  p.gen.rows _ Sum.inl_injective

abbrev wire (y : ℝ) (X : Type) [Fintype X] [Nonempty X] : PP X :=
  (Gen.wire y X).pp

/-- Change output index type. -/
@[implicit_reducible]
def reindex (p : PP X) (e : X ≃ Y) : PP Y where
  K := p.K
  gen := p.gen.rows _ ((Equiv.refl _).sumCongr e.symm).injective

/-- Apply independent rows on the output. -/
@[implicit_reducible]
def push (p : PP X) [Fintype X] (M : Matrix Y X ℂ) (h : Surj M) : PP Y where
  K := p.K
  gen := p.gen.push (fromBlocks 1 0 0 M) (Surj.one.blocks h)

/-- Sigma sum with all-site tags. -/
@[implicit_reducible]
def sigma [Fintype I] [Nonempty I] {A : I → Type} (ps : ∀ i, PP (A i)) :
    PP (Sigma A) where
  K := Σ i, (ps i).K
  gen := (Gen.sigma fun i => (ps i).gen).rows _ (Equiv.sigmaSumDistrib _ _).symm.injective

/-- Bookkeeping for sums: false-left, true-right. -/
@[implicit_reducible]
def sides (p : PP X) (q : PP Y) (b : Bool) : PP (bif b then Y else X) :=
  Bool.rec (motive := fun b => PP (bif b then Y else X)) p q b

/-- Tagged sum. -/
@[implicit_reducible]
def sum (p : PP X) (q : PP Y) : PP (X ⊕ Y) :=
  (sigma (sides p q)).reindex (Equiv.sumEquivSigmaBool X Y).symm

/-- Bookkeeping for products. -/
def zip (K X J Y : Type) :
    ((K × (J ⊕ Y) ⊕ X × J) ⊕ X × Y) ≃ (K ⊕ X) × (J ⊕ Y) :=
  (Equiv.sumAssoc ..).trans <|
  ((Equiv.refl _).sumCongr (Equiv.prodSumDistrib ..).symm).trans <|
  (Equiv.sumProdDistrib ..).symm

/-- Canonical product: condition on the union of the two rectangular
strips of rows. This particular choice simplifies interchange laws. -/
@[implicit_reducible]
def prod [Fintype X] [Fintype Y] (p : PP X) (q : PP Y) : PP (X × Y) where
  K := p.K × (q.K ⊕ Y) ⊕ X × q.K
  gen := (p.gen.prod q.gen).rows _ (zip ..).injective

/-- Prepend zeros. -/
def pad (K : Type) (x : X → ℂ) : K ⊕ X → ℂ := Sum.elim (0 : K → ℂ) x

/-- A solution with specified output. -/
def Sol (p : PP X) (v : p.portLayout.port → ℂ) (x : X → ℂ) : Prop :=
  p.gen.mat *ᵥ v = pad p.K x

/-- A column operator between port layouts that maps solutions to solutions
with specified output transformation. -/
def Action (p : PP X) (q : PP Y) [Fintype X] (M : Matrix Y X ℂ)
    (E : Matrix q.portLayout.port p.portLayout.port ℂ) : Prop :=
  ∀ ⦃v x⦄, p.Sol v x → q.Sol (E *ᵥ v) (M *ᵥ x)
