module

public import Mathlib.Topology.Algebra.Group.Matrix

public import OAI.NumberTheory.Langlands.LatticeModifications.Basis
public import Mathlib.Data.Matrix.Composition

/-! The standard, dual and two trivial blocks: representation via any regular coefficient embedding. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Matrix Rep

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

abbrev IdStd := Fin S.n × BI F

variable {R L : Type} [CommRing R] [CommRing L]
  (c : R →+* Matrix (BI F) (BI F) L)

def reg : Matrix (Fin S.n) (Fin S.n) R →+* Matrix S.IdStd S.IdStd L :=
  (compRingEquiv _ _ _).toRingHom.comp c.mapMatrix

lemma reg_apply (x i j) : S.reg c x i j = c (x i.1 j.1) i.2 j.2 := rfl

lemma reg_injective (hc : Function.Injective c) : Function.Injective (S.reg c) := by
  intro x y e
  ext i j
  exact hc (Matrix.ext fun a b => congrArg (fun d => d (i,a) (j,b)) e)

def dispatch : Part → (MGL S.n R →* MGL S.n R)
  | .std => MonoidHom.id _
  | .dual => MGL.contragredient.toMonoidHom
  | .triv | .extra => 1

def triple : MGL S.n R →* GL S.Main L :=
  blocksL.comp <| MonoidHom.pi fun a =>
    (Units.map (S.reg c).toMonoidHom).comp (S.dispatch a)

lemma triple_apply (g a b i j) :
    (S.triple c g).val (a,i) (b,j) =
      if a = b then S.reg c (S.dispatch a g).val i j else 0 :=
  blocksL_apply _ (a,i) (b,j)

/-- Standard block. -/
def front (d : Matrix S.Main S.Main L) : Matrix S.IdStd S.IdStd L :=
  of fun i j => d (.std,i) (.std,j)

/-- Partial-transpose of dual block: inverse of standard block on realized matrices.
This convention makes the polynomial criterion particularly short and avoids
a choice of trace pairing matrix. -/
def rear (d : Matrix S.Main S.Main L) : Matrix S.IdStd S.IdStd L :=
  of fun i j => d (.dual, j.1, i.2) (.dual, i.1, j.2)

def diagonalBlock (a : Part) (d : Matrix S.Main S.Main L) : Matrix S.IdStd S.IdStd L :=
  of fun i j => d (a,i) (a,j)

lemma front_triple (g) : S.front (S.triple c g).val = S.reg c g.val := by
  ext
  simp [front, triple_apply, dispatch]

lemma rear_triple (g) : S.rear (S.triple c g).val = S.reg c (g⁻¹).val := by
  ext
  simp only [rear, of_apply, triple_apply, ↓reduceIte]
  rfl

lemma idle_block_triple (g a) (ha : a ∈ ({.triv, .extra} : Finset Part)) :
    S.diagonalBlock a (S.triple c g).val = 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl <;> ext <;>
    simp [diagonalBlock, triple_apply, dispatch]

lemma triple_iff (hc : Function.Injective c) (d) :
    (∃ g, (S.triple c g).val = d) ↔
      (∀ i j : S.Main, i.1 ≠ j.1 → d i j = 0) ∧
      (∀ a ∈ ({.triv, .extra} : Finset Part), S.diagonalBlock a d = 1) ∧
      S.front d ∈ Set.range (S.reg c) ∧ S.rear d ∈ Set.range (S.reg c) ∧
      S.front d * S.rear d = 1 := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [front_triple, rear_triple, ← map_mul, Units.mul_inv, map_one]
    refine ⟨?_, S.idle_block_triple c g, ⟨_,rfl⟩, ⟨_,rfl⟩, rfl⟩
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    exact (S.triple_apply ..).trans (ite_eq_right h)
  · rintro ⟨hz, ht, ⟨x,hx⟩, ⟨y,hy⟩, hm⟩
    have : x * y = 1 := S.reg_injective c hc (by rw [map_mul, hx, hy, hm, map_one])
    let g : MGL S.n R := ⟨x, y, this, mul_eq_one_comm.mp this⟩
    use g
    ext ⟨a,i,u⟩ ⟨b,j,v⟩
    by_cases h : a ≠ b
    · rw [triple_apply, ite_eq_right h, hz _ _ h]
    obtain rfl := not_ne_iff.mp h
    cases a
    · exact congrArg (fun d => d (i,u) (j,v)) ((S.front_triple c g).trans hx)
    · exact congrArg (fun d => d (j,u) (i,v)) ((S.rear_triple c g).trans hy)
    · exact congrArg (fun d => d (i,u) (j,v))
        ((S.idle_block_triple c g .triv (by simp)).trans (ht .triv (by simp)).symm)
    · exact congrArg (fun d => d (i,u) (j,v))
        ((S.idle_block_triple c g .extra (by simp)).trans (ht .extra (by simp)).symm)

variable {T : Type} [CommRing T]
local notation "mg" => GeneralLinearGroup.map

lemma dispatch_map (f : R →+* T) (g a) :
    S.dispatch a (mg f g) = mg f (S.dispatch a g) := by
  cases a
  · rfl
  · rfl
  · exact (map_one _).symm
  · exact (map_one _).symm

lemma triple_map {R' : Type} [CommRing R'] (f : R →+* R') (h : L →+* T)
    (c' : R' →+* Matrix (BI F) (BI F) T)
    (hc : ∀ x i j, c' (f x) i j = h (c x i j)) (g) :
    S.triple c' (mg f g) = mg h (S.triple c g) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [triple_apply, dispatch_map, reg_apply, hc, apply_ite h]

lemma select_dispatch (x : S.Rows T) (a i) :
    S.select a (x,x) i = S.dispatch a (x i) := by
  cases a <;> rfl

lemma triple_split (e : S.E →+* T) (h : L →+* T) (f : S.Emb → (R →+* T))
    (hc : ∀ (x) (σ : S.Emb) j,
      ∑ k, e (σ (basis F k)) * h (c x k j) = f σ x * e (σ (basis F j))) (g) :
    let x : S.Rows T := fun σ => mg (f σ) g
    mg e S.B * mg h (S.triple c g) = S.splitW (x,x) * mg e S.B := by
  dsimp only
  ext ⟨a,i,u⟩ ⟨b,j,v⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, B_apply, triple_apply, splitW_apply,
    ite_and, apply_ite h, apply_ite e, select_dispatch, dispatch_map, reg_apply, hc]

lemma continuous_dispatch [TopologicalSpace R] [IsTopologicalRing R] (a : Part) :
    Continuous (S.dispatch (R := R) a) := by
  cases a
  · exact continuous_id
  · have h : Continuous (fun g : MGL S.n R => (S.dispatch .dual g).val) :=
      (Units.continuous_val.comp continuous_inv).matrix_transpose
    exact Units.continuous_iff.mpr ⟨h, by simp_rw [← map_inv]; exact h.comp continuous_inv⟩
  · exact continuous_const
  · exact continuous_const

lemma continuous_triple [TopologicalSpace R] [IsTopologicalRing R]
    [TopologicalSpace L] [IsTopologicalRing L] (hc : Continuous c) :
    Continuous (S.triple c) := by
  have h : Continuous (fun g => (S.triple c g).val) := by
    refine continuous_matrix ?_
    rintro ⟨a,i⟩ ⟨b,j⟩
    simp only [triple_apply]
    split
    · simp only [reg_apply]; have := S.continuous_dispatch (R := R) a; fun_prop
    · exact continuous_const
  exact Units.continuous_iff.mpr ⟨h, by simp_rw [← map_inv]; exact h.comp continuous_inv⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
