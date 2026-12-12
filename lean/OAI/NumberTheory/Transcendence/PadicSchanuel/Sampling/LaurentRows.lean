module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Laurent.MatrixHeight
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Small
public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Sectors
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Laurent-polynomial row tests

A row test is a matrix over a Laurent ring with columns on a port layout.
Surjectivity of its matrix-vector map ensures full row rank after every
specialization. Validity controls dimension, height and error for
comparison.

Adapts the complex presentation and row-height arguments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open OAI.NumberTheory.Transcendence.Schanuel
open Presentation ModeTests Matrix Classical
open scoped Kronecker

variable {I J X Y Z T : Type}

section
variable {R : Type} [Semiring R]

/-- Surjective as column-vector operator. -/
def Onto [Fintype X] (A : Matrix Y X R) : Prop := Function.Surjective A.mulVec

namespace Onto

private lemma kron_mulVec [Fintype X] [Fintype Z] (A : Matrix Y X R) (B : Matrix T Z R)
    (v : X × Z → R) (y : Y) (t : T) :
    ((A ⊗ₖ B) *ᵥ v) (y,t) = (A *ᵥ (fun x => (B *ᵥ (fun z => v (x,z))) t)) y := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, mul_assoc, Finset.mul_sum]

variable [Fintype X] {A : Matrix Y X R}

lemma one [DecidableEq X] : Onto (1 : Matrix X X R) :=
  fun v => ⟨v, one_mulVec v⟩

lemma mul [Fintype Y] {B : Matrix Z Y R} (hB : Onto B) (hA : Onto A) :
    Onto (B * A) := fun z => by
  obtain ⟨y,rfl⟩ := hB z
  obtain ⟨x,rfl⟩ := hA y
  exact ⟨x, (mulVec_mulVec ..).symm⟩

lemma rows (hA : Onto A) {f : Z → Y} (hf : Function.Injective f) :
    Onto (A.submatrix f id) := fun v => by
  obtain ⟨u,hu⟩ := hA (Function.extend f v 0)
  exact ⟨u, funext fun z => (congrFun hu (f z)).trans (hf.extend_apply ..)⟩

lemma exists_inverse [Finite Y] [DecidableEq Y] (h : Onto A) :
    ∃ B : Matrix X Y R, A * B = 1 :=
  mulVec_surjective_iff_exists_right_inverse.mp h

lemma of_inverse [Finite Y] [DecidableEq Y] (B : Matrix X Y R) (h : A * B = 1) :
    Onto A :=
  mulVec_surjective_iff_exists_right_inverse.mpr ⟨_, h⟩

lemma map [Finite Y] {S : Type} [Semiring S] (h : Onto A) (f : R →+* S) :
    Onto (A.map f) := by
  obtain ⟨B, e⟩ := h.exists_inverse
  apply of_inverse (B.map f)
  rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]

variable [Fintype Z] {B : Matrix T Z R}

lemma kron (hA : Onto A) (hB : Onto B) : Onto (A ⊗ₖ B) := fun v => by
  choose u hu using fun t => hA (fun y => v (y,t))
  choose w hw using fun x => hB (fun t => u t x)
  refine ⟨Function.uncurry w, ?_⟩
  ext ⟨y,t⟩
  rw [kron_mulVec]
  simp [Function.uncurry, hw, hu]

lemma blocks (hA : Onto A) (hB : Onto B) : Onto (fromBlocks A 0 0 B) := fun v => by
  obtain ⟨a,ha⟩ := hA (v ∘ Sum.inl)
  obtain ⟨b,hb⟩ := hB (v ∘ Sum.inr)
  refine ⟨Sum.elim a b, ?_⟩
  simp [fromBlocks_mulVec, ha, hb]

end Onto
end

lemma Onto.run [Fintype X] [Finite Y] [Fintype J] {A : Matrix Y X (Laurent J)}
    (h : Onto A) (σ : ℂ →+* ℂ) (z : J → ℂˣ) : Surj (Laurent.run σ z A) :=
  h.map (Laurent.eval σ z)

/-- A row test; full rank everywhere on the torus. -/
structure Row (J X : Type) where
  portLayout : PortLayout
  mat : Matrix X portLayout.port (Laurent J)
  surj : Onto mat

namespace Row

section data

@[implicit_reducible]
def prod (g : Row J X) (h : Row J Y) : Row J (X × Y) where
  portLayout := g.portLayout.prod h.portLayout
  mat := g.mat ⊗ₖ h.mat
  surj := g.surj.kron h.surj

@[implicit_reducible]
def push (g : Row J X) [Fintype X] (M : Matrix Y X (Laurent J)) (h : Onto M) : Row J Y where
  portLayout := g.portLayout
  mat := M * g.mat
  surj := h.mul g.surj

@[implicit_reducible]
def rows (g : Row J X) (f : Y → X) (hf : Function.Injective f) : Row J Y where
  portLayout := g.portLayout
  mat := g.mat.submatrix f id
  surj := g.surj.rows hf

variable [Fintype I] [Nonempty I] {A : I → Type} (g : ∀ i, Row J (A i))

def sigmaMat : Matrix (Sigma A) (PortLayout.sigma (fun i => (g i).portLayout)).port (Laurent J) :=
  Matrix.of fun z => Function.extend (PortLayout.tag _ z.1) ((g z.1).mat z.2) 0

theorem sigmaMat_mulVec (v : (PortLayout.sigma (fun i => (g i).portLayout)).port → (Laurent J))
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
def sigma : Row J (Sigma A) where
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

end data

variable (t : Row J X)

/-- Volume bridge room certificate. -/
def HasRoom (d : ℝ) : Prop :=
  Room t.portLayout.net d (fun j => ∃ i, t.mat i j ≠ 0)

theorem hasRoom_mono {d e : ℝ} (h : t.HasRoom d) (hle : d ≤ e) : t.HasRoom e :=
  Room.mono h hle (fun _ => id)

theorem hasRoom_port : t.HasRoom (Fintype.card t.portLayout.port) :=
  Room.full _ _

theorem hasRoom_rows (r : Y → X) (hr : Function.Injective r)
    {d : ℝ} (h : t.HasRoom d) : (t.rows r hr).HasRoom d :=
  Room.mono h le_rfl (fun _ ⟨i,hi⟩ => ⟨r i,hi⟩)

section
variable [Fintype X] (M : Matrix Y X (Laurent J)) (hM : Onto M)

theorem hasRoom_push {d : ℝ} (h : t.HasRoom d) :
    (t.push M hM).HasRoom d := by
  apply Room.mono h le_rfl
  rintro j ⟨i,hi⟩
  by_contra! h
  exact hi (show (M * t.mat) i j = 0 by simp [mul_apply, h])

end

section

variable [Fintype I] [Nonempty I] {A : I → Type} (ts : ∀ i, Row J (A i))

private theorem slice (i : I) {d : ℝ} (hd : 0 ≤ d) (h : (ts i).HasRoom d) :
    Room (sigma ts).portLayout.net d (fun q => ∃ x, (sigma ts).mat ⟨i,x⟩ q ≠ 0) := by
  refine Room.push h hd (f := PortLayout.tag (fun i => (ts i).portLayout) i)
    (fun _ _ _ => (PortLayout.tag_rel (fun i => (ts i).portLayout) i _ _ _).mpr) ?_
  rintro q ⟨x,hx⟩
  have hq : q ∈ Set.range (PortLayout.tag (fun i => (ts i).portLayout) i) := by
    by_contra h
    exact hx (sigma_mat_eq_zero ts i x q h)
  obtain ⟨p,rfl⟩ := hq
  exact ⟨p, ⟨x, fun he => hx ((sigma_mat_tag ts i x p).trans he)⟩, rfl⟩

end

theorem hasRoom_sigma_bool {A : Bool → Type} (ts : ∀ i, Row J (A i))
    {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, (ts i).HasRoom d) :
    (sigma ts).HasRoom (d * 2 ^ (sigma ts).portLayout.sites.card) := by
  apply Room.mono (Room.merge _ (fun _ ha => (PortLayout.mem_sites ..).mpr (.inr ha)) hd
    (slice ts false hd (h _)) (slice ts true hd (h _))) le_rfl
  rintro q ⟨⟨i,x⟩,hx⟩
  cases i
  · exact Or.inl ⟨x,hx⟩
  exact Or.inr ⟨x,hx⟩

open Tensor in
theorem hasRoom_prod (u : Row J Y) {d e : ℝ} (h : t.HasRoom d) (k : u.HasRoom e) :
    (t.prod u).HasRoom (d*e) := by
  obtain ⟨p,hp,hp0,hp1,hpm⟩ := h
  obtain ⟨q,hq,hq0,hq1,hqm⟩ := k
  refine ⟨_, hp.tmul hq, fun _ => mul_nonneg (hp0 _) (hq0 _), ?_, ?_⟩
  · change ∑ x : t.portLayout.port × u.portLayout.port, p x.1 * q x.2 = 1
    simp [Fintype.sum_prod_type, ← Finset.mul_sum, hp1, hq1]
  · rintro ⟨a,b⟩ ⟨⟨i,j⟩,hn⟩
    change t.mat i a * u.mat j b ≠ 0 at hn
    change 1 ≤ d*e*(p a * q b)
    rw [mul_mul_mul_comm]
    exact one_le_mul_of_one_le_of_one_le (hpm a ⟨i,left_ne_zero_of_mul hn⟩)
      (hqm b ⟨j,right_ne_zero_of_mul hn⟩)

private theorem gen_congr {m : PortLayout} {A B : Matrix X m.port ℂ}
    {ha : Surj A} {hb : Surj B} (h : ∀ i j, A i j = B i j) :
    Gen.mk m A ha = Gen.mk m B hb := by
  cases Matrix.ext h
  rfl

variable [Fintype J] [Fintype X] [Fintype Y]

/-- Apply σ to the coefficients, then evaluate variables. -/
@[implicit_reducible]
def eval (σ : ℂ →+* ℂ) (z : J → ℂˣ) : Gen X where
  portLayout := t.portLayout
  mat := Laurent.run σ z t.mat
  surj := t.surj.run σ z

theorem eval_mat (σ : ℂ →+* ℂ) (z : J → ℂˣ) :
    (t.eval σ z).mat = Laurent.run σ z t.mat := rfl

theorem eval_rows (r : Y → X) (hr : Function.Injective r) (σ : ℂ →+* ℂ) (z : J → ℂˣ) :
    (t.rows r hr).eval σ z = (t.eval σ z).rows r hr := rfl

theorem eval_prod (s : Row J Y) (σ : ℂ →+* ℂ) (z : J → ℂˣ) :
    (t.prod s).eval σ z = (t.eval σ z).prod (s.eval σ z) := by
  apply gen_congr
  rintro ⟨i,j⟩ ⟨a,b⟩
  exact map_mul (Laurent.eval σ z) (t.mat i a) (s.mat j b)

theorem eval_push (M : Matrix Y X (Laurent J)) (h : Onto M) (σ : ℂ →+* ℂ) (z : J → ℂˣ) :
    (t.push M h).eval σ z = (t.eval σ z).push (Laurent.run σ z M) (h.run σ z) := by
  apply gen_congr
  intro i j
  exact congrFun (congrFun (Laurent.run_mul σ z M t.mat) i) j

theorem eval_sigma [Fintype I] [Nonempty I] {A : I → Type} [∀ i, Fintype (A i)]
    (ts : ∀ i, Row J (A i)) (σ : ℂ →+* ℂ) (z : J → ℂˣ) :
    (sigma ts).eval σ z = Gen.sigma (fun i => (ts i).eval σ z) := by
  apply gen_congr
  rintro ⟨i,x⟩ q
  change Laurent.eval σ z ((sigma ts).mat ⟨i,x⟩ q) =
      (Gen.sigma (fun i => (ts i).eval σ z)).mat ⟨i,x⟩ q
  by_cases hq : q ∈ Set.range (PortLayout.tag (fun i => (ts i).portLayout) i)
  · obtain ⟨p,rfl⟩ := hq
    rw [sigma_mat_tag]
    exact (Gen.sigma_mat_tag (fun i => (ts i).eval σ z) i x p).symm
  rw [sigma_mat_eq_zero _ _ _ _ hq,
      Gen.sigma_mat_eq_zero (fun i => (ts i).eval σ z) _ _ _ hq, map_zero]

/-- Validity of a test with room bound d, price error e and cost c.
Height uses classical decidable equality on the portLayout port. -/
structure Valid (r : Row J X) (μ : Places.Law) (d e c : ℝ) : Prop where
  one : 1 ≤ d
  rad : r.portLayout.rad ≤ e
  room : r.HasRoom d
  paid : Laurent.Paid μ c r.mat
  small (σ z) : (r.eval σ z).Small e d

end Row

end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling
