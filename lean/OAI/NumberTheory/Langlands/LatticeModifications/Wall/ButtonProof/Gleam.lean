module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof.Shimmer
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittDepth
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Button

/-!
# Scaled perturbations of rational transition matrices

Approximations to arbitrary fixed precision by 1 + [α]M where M is
polynomially approximable and reduces to a prescribed tangent.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof
open Tags _root_.OAI.NumberTheory.Langlands.Witt

variable {G : Ground} {F : FieldOver G}
local notation "D" => F.osc.Frame
local notation "A" => F.osc.W
local notation "O" => F.osc.ball
local notation "kL" => Laurent G.p (resField F.K)
local notation "ι" => algebraMap A D
local notation "J" => F.osc.depth
local notation "ρ" => Frame.red G.p F.K
variable {I : Type}
local notation "Ω" => (I → O)
variable {n : ℕ} {E : Type}
local notation "Mat" => MatFamily n E
local notation "Ga" => Gauge n E
open Gauge

lemma shiftMap_smul {X Y : Type} [CommRing X] [CommRing Y] (σ : E ≃ E) (f : X →+* Y)
    (r : X) (v : Mat X) :
    MatFamily.shiftMap σ f (r • v) = f r • MatFamily.shiftMap σ f v := by
  ext e i j
  exact map_mul f r (v (σ.symm e) i j)

lemma mat_map_smul {X Y : Type} [CommRing X] [CommRing Y] (f : X →+* Y)
    (r : X) (v : Mat X) :
    MatFamily.map f (r • v) = f r • MatFamily.map f v :=
  shiftMap_smul _ f r v

variable (F) in
def Glints (x : Ω → Mat D) : Prop :=
  ∀ e i j, (fun z => x z e i j) ∈ shimmer F I

lemma Glints.const (m : Mat D) : Glints F (fun _ : Ω => m) :=
  fun _ _ _ => shimmer_const _ _

lemma Glints.add {x y : Ω → Mat D} (h : Glints F x) (k : Glints F y) :
    Glints F (fun z => x z + y z) :=
  fun _ _ _ => (shimmer ..).add_mem (h _ _ _) (k _ _ _)

lemma Glints.smul {x : Ω → Mat D} (h : Glints F x) (r : D) :
    Glints F (fun z => r • x z) :=
  fun _ _ _ => (shimmer ..).mul_mem (shimmer_const _ _) (h _ _ _)

lemma Glints.mul {x y : Ω → Mat D} (h : Glints F x) (k : Glints F y) :
    Glints F (fun z => x z * y z) := by
  intro e i j
  have : (fun z => (x z * y z) e i j) =
      ∑ l, (fun z => x z e i l) * (fun z => y z e l j) := by
    funext; rw [Finset.sum_apply]; rfl
  rw [this]
  exact sum_mem fun l _ => (shimmer ..).mul_mem (h _ _ _) (k _ _ _)

variable (F) in
structure Prism where
  α : O
  a : ℝ
  pos : 0 < a
  norm : ‖α‖ = Real.exp (-a)

def Prism.depth (b : Prism F) : D := ι (WittVector.teichmuller G.p b.α)

lemma Prism.mem (b : Prism F) : b.depth ∈ J b.a := by
  rw [depth, ← Ideal.mem_comap, F.osc.comap_depth]
  exact F.osc.teich_mem_bracket.mpr b.norm.le


lemma red_zero {a} (ha : 0 < a) (x : D) (h : x ∈ J a) : ρ x = 0 :=
  Frame.red_eq_zero (div_pos ha (Real.log_pos (Nat.one_lt_cast.mpr
    (Nat.Prime.one_lt Fact.out)))) h

lemma Prism.red (b : Prism F) : ρ b.depth = 0 := red_zero b.pos _ b.mem

lemma Prism.frob (b : Prism F) : Frame.frob b.depth = b.depth ^ G.p := by
  change Frame.frob (Frame.of (Laurent.teich _ b.α)) = _
  rw [Frame.frob_of,Laurent.frob_teich,map_pow,map_pow]
  rfl

local notation:max "qt" s:arg => MatFamily.map (Ideal.Quotient.mk (J s))

lemma qt_iff (s) (x y : Mat D) :
    qt s x = qt s y ↔ ∀ e i j, x e i j - y e i j ∈ J s := by
  rw [funext_iff]
  refine forall_congr' fun _ => ?_
  rw [← Matrix.ext_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => Ideal.Quotient.eq

def Gleam (b : Prism F) (s : ℝ) (x : Ω → Ga D) (v : Ω → Mat kL) : Prop :=
  ∃ m : Ω → Mat D, Glints F m ∧
    (∀ z, MatFamily.map ρ (m z) = v z) ∧
    ∀ z, qt s (matrix (x z)) = qt s (1 + b.depth • m z)

variable {b : Prism F} {s t : ℝ}

lemma Gleam.init (x : Ω → Ga D) (h : ∀ z, Congr (J s) (x z) 1) :
    Gleam b s x 0 := by
  refine ⟨(fun _ => 0),Glints.const _,fun z => map_zero _,fun z => ?_⟩
  rw [qt_iff,smul_zero,add_zero,← map_one (matrix (R := D))]
  exact congr_iff.mp (h z)

lemma Gleam.mono {x : Ω → Ga D} {v} (h : Gleam b s x v) (le : t ≤ s) :
    Gleam b t x v := by
  obtain ⟨m,g,r,e⟩ := h
  exact ⟨m,g,r,fun z => (qt_iff ..).mpr fun _ _ _ =>
    F.osc.depth_anti le ((qt_iff ..).mp (e z) _ _ _)⟩

lemma Gleam.mul {x y : Ω → Ga D} {v w} (h : Gleam b s x v) (k : Gleam b s y w) :
    Gleam b s (fun z => x z * y z) (v+w) := by
  obtain ⟨m,g,r,e⟩ := h
  obtain ⟨l,f,d,a⟩ := k
  refine ⟨_,(g.add f).add ((g.mul f).smul b.depth),fun z => ?_,fun z => ?_⟩
  · rw [map_add,map_add,r,d,mat_map_smul,b.red,zero_smul,add_zero]; rfl
  · rw [map_mul,map_mul,e,a,← map_mul]
    simp only [add_mul,mul_add,one_mul,mul_one,smul_add,smul_mul_assoc,mul_smul_comm]
    congr 1
    abel

def turn (c : Ga D) (v : Ω → Mat kL) : Ω → Mat kL :=
  fun z => MatFamily.map ρ (matrix c⁻¹) * v z * MatFamily.map ρ (matrix c)

lemma Gleam.conj {x : Ω → Ga D} {v} (h : Gleam b s x v) (c : Ga D) :
    Gleam b s (fun z => c⁻¹ * x z * c) (turn c v) := by
  obtain ⟨m,g,r,e⟩ := h
  refine ⟨_,((Glints.const (matrix c⁻¹)).mul g).mul (Glints.const (matrix c)),
    fun z => ?_,fun z => ?_⟩
  · rw [map_mul,map_mul,r]; rfl
  · simp only [map_mul]
    rw [e,← map_mul,← map_mul,mul_add,mul_one,add_mul,matrix_inv_mul_matrix,
      mul_smul_comm,smul_mul_assoc]

lemma Gleam.frob {x : Ω → Ga D} {v} (h : Gleam b s x v) (σ : E ≃ E) :
    Gleam b (G.p*s) (fun z => Gauge.shiftMap σ Frame.frob.toRingHom (x z)) 0 := by
  obtain ⟨m,g,r,e⟩ := h
  have f : Glints F (fun z => MatFamily.shiftMap σ Frame.frob.toRingHom (m z)) :=
    fun _ _ _ => shimmer_frob _ _ (g _ _ _)
  have hp : 1 < G.p := Nat.Prime.one_lt Fact.out
  refine ⟨_, f.smul (b.depth ^ (G.p - 1)), fun z => ?_, fun z => ?_⟩
  · rw [mat_map_smul,map_pow,b.red,zero_pow (by omega),zero_smul]; rfl
  rw [smul_smul, ← pow_succ', Nat.sub_add_cancel hp.le,matrix_shiftMap]
  have hb : Frame.frob.toRingHom b.depth = b.depth ^ G.p := b.frob
  let φ : Mat D →+* Mat D := MatFamily.shiftMap σ Frame.frob.toRingHom
  rw [← hb, ← shiftMap_smul, ← map_one φ, ← map_add, qt_iff]
  intro l i j
  change Frame.frob _ - Frame.frob _ ∈ _
  rw [← map_sub]
  exact Tags.frob_mem_depth.mpr ((qt_iff ..).mp (e z) (σ.symm l) i j)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof
