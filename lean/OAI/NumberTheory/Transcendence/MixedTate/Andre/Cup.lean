module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Tensor
public import OAI.NumberTheory.Transcendence.Geo.Betti.Kunneth
public import Mathlib.LinearAlgebra.Multilinear.Curry
import OAI.NumberTheory.Transcendence.Geo.Betti.Point

/-!
# Tensor powers in cohomology

Encoding by cup products in basis coordinates. Künneth gives
injectivity when the factors are pulled from distinct copies.
-/

@[expose] public section
noncomputable section

open Module Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti

variable {K X Y X' Y' : Type} [Field K]
  [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X'] [TopologicalSpace Y']
  {d : ℕ}

def cupWord (K X : Type) [Field K] [TopologicalSpace X] :
    (d : ℕ) → MultilinearMap K (fun _ : Fin d => cohom K X 1) (cohom K X d)
  | 0 => .constOfIsEmpty _ _ (constClass _ 1)
  | d+1 => LinearMap.uncurryLeft
      { toFun := fun x => (cupH (by omega) x).compMultilinearMap (cupWord K X d)
        map_add' := by intros; rw [map_add]; rfl
        map_smul' := by intros; rw [map_smul]; rfl }

lemma cupWord_zero (v) : cupWord K X 0 v = constClass _ 1 := by
  rw [cupWord]; rfl

lemma cupWord_succ (v) :
    cupWord K X (d+1) v =
      cupH (by omega) (v 0) (cupWord K X d (fun i => v i.succ)) := by
  rw [cupWord]; rfl

lemma map_cupWord
    (φ : ∀ i, cohom K X i →ₗ[K] cohom K Y i)
    (hc : ∀ {i j k} (h : i+j=k) x y, φ k (cupH h x y) = cupH h (φ i x) (φ j y))
    (hu : φ 0 (constClass _ 1) = constClass _ 1)
    (v) :
    φ d (cupWord K X d v) = cupWord K Y d (fun i => φ 1 (v i)) := by
  induction d with
  | zero => rw [cupWord_zero, cupWord_zero]; exact hu
  | succ d ih => rw [cupWord_succ, hc, ih, cupWord_succ (X := Y)]

lemma pullH_cupWord (f : C(Y,X)) (v) :
    pullH K f d (cupWord K X d v) = cupWord K Y d (fun i => pullH K f 1 (v i)) :=
  map_cupWord _ (pullH_cupH _) (pullH_constClass ..) _

section

variable {n m : Type} [Fintype n] [Fintype m]

def cupCode (x : Fin d → n → cohom K X 1) (v : (Fin d → n) → K) :
    cohom K X d :=
  ∑ j, v j • cupWord K X d (fun i => x i (j i))

lemma map_cupCode
    (φ : ∀ i, cohom K X i →ₗ[K] cohom K Y i)
    (hc : ∀ {i j k} (h : i+j=k) x y, φ k (cupH h x y) = cupH h (φ i x) (φ j y))
    (hu : φ 0 (constClass _ 1) = constClass _ 1)
    (x : Fin d → n → cohom K X 1)
    (v) :
    φ d (cupCode x v) = cupCode (fun i j => φ 1 (x i j)) v := by
  simp only [cupCode, map_sum, map_smul, map_cupWord φ hc hu]

lemma cupCode_change
    {x : Fin d → n → cohom K X 1}
    {y : Fin d → m → cohom K X 1}
    {A : Matrix m n K}
    (h : ∀ i j, x i j = ∑ k, A k j • y i k)
    (v) :
    cupCode x v = cupCode y (tp d A *ᵥ v) := by
  simp only [cupCode, h, MultilinearMap.map_sum, MultilinearMap.map_smul_univ,
    mulVec, dotProduct, tp_apply, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [smul_smul, mul_comm]

/-- Tensor of degree-one vectors, in coordinates of a basis on `X`,
encoded as a class on `Y` via chosen projections. -/
def powerCode
    (p : Fin d → C(Y,X)) (b : Basis n K (cohom K X 1)) :
    ((Fin d → n) → K) → cohom K Y d :=
  cupCode (fun i j => pullH K (p i) 1 (b j))

lemma map_powerCode
    (ψ : cohom K X 1 →ₗ[K] cohom K X' 1)
    (φ : ∀ i, cohom K Y i →ₗ[K] cohom K Y' i)
    (hc : ∀ {i j k} (h : i+j=k) x y, φ k (cupH h x y) = cupH h (φ i x) (φ j y))
    (hu : φ 0 (constClass _ 1) = constClass _ 1)
    {p : Fin d → C(Y,X)} {q : Fin d → C(Y',X')}
    (hp : ∀ i x, φ 1 (pullH K (p i) 1 x) = pullH K (q i) 1 (ψ x))
    (b : Basis n K (cohom K X 1)) (b' : Basis m K (cohom K X' 1)) [DecidableEq n]
    (v) :
    φ d (powerCode p b v) =
      powerCode q b' (tp d (LinearMap.toMatrix b b' ψ) *ᵥ v) := by
  unfold powerCode
  rw [map_cupCode φ hc hu]
  refine cupCode_change (fun i j => ?_) _
  simp only [hp, LinearMap.toMatrix_apply, ← map_smul, ← map_sum, b'.sum_repr]

lemma pull_powerCode
    (f : C(X',X)) (g : C(Y',Y))
    {p : Fin d → C(Y,X)} {q : Fin d → C(Y',X')}
    (hp : ∀ i, (p i).comp g = f.comp (q i))
    (b : Basis n K (cohom K X 1)) (b' : Basis m K (cohom K X' 1)) [DecidableEq n]
    (v) :
    pullH K g d (powerCode p b v) =
      powerCode q b' (tp d (LinearMap.toMatrix b b' (pullH K f 1)) *ᵥ v) :=
  map_powerCode _ _ (pullH_cupH _) (pullH_constClass ..)
    (by intros; rw [← pullH_comp_apply, hp, pullH_comp_apply]) b b' v

lemma pull_powerCode_same
    (f : C(X',X)) (g : C(Y',Y))
    {p : Fin d → C(Y,X)} {q : Fin d → C(Y',X')}
    (hp : ∀ i, (p i).comp g = f.comp (q i))
    {b : Basis n K (cohom K X 1)} {b' : Basis n K (cohom K X' 1)}
    (hb : ∀ j, pullH K f 1 (b j) = b' j)
    (v) :
    pullH K g d (powerCode p b v) = powerCode q b' v := by
  unfold powerCode
  rw [map_cupCode _ (pullH_cupH _) (pullH_constClass ..)]
  congr 1
  funext i j
  rw [← pullH_comp_apply, hp, pullH_comp_apply, hb]

end

section

variable {n m : Type}

lemma extCup_li (hf : MVFinite X)
    {i j k : ℤ} (h : i+j=k)
    {x : n → cohom K X i} {y : m → cohom K Y j}
    (hx : LinearIndependent K x) (hy : LinearIndependent K y) :
    LinearIndependent K (fun t : n × m => extCupH h (x t.1) (y t.2)) := by
  simpa only [extCupH_apply, Function.comp_def, Cx.Pairing.kunnethPiece_tmul] using
    ((hx.tmul_of_flat_left hy).map' _ (LinearMap.ker_eq_bot.mpr
      ((hf.kunneth K).kunnethPiece_injective h)))

def finEval (X : Type) [TopologicalSpace X] (i : Fin d) : C(Fin d → X, X) :=
  ContinuousMap.eval i

lemma power_li (hf : MVFinite X)
    {x : n → cohom K X 1} (hx : LinearIndependent K x) (d : ℕ) :
    LinearIndependent K (fun j : Fin d → n =>
      cupWord K _ d (fun i => pullH K (finEval X i) 1 (x (j i)))) := by
  induction d with
  | zero =>
    rw [linearIndependent_unique_iff, cupWord_zero]
    exact (map_ne_zero_iff _ constClass_injective).mpr one_ne_zero
  | succ d ih =>
    have h : (1 : ℤ) + d = (d.succ : ℕ) := by omega
    let c : C(X × (Fin d → X), Fin (d+1) → X) :=
      ⟨_, continuous_fst.finCons (A := fun _ => X) continuous_snd⟩
    have h0 : (finEval X 0).comp c = .fst := rfl
    have hs (i : Fin d) :
        (finEval X i.succ).comp c = (finEval X i).comp .snd := rfl
    apply LinearIndependent.of_comp (pullH K c d.succ)
    convert! (extCup_li hf h hx ih).comp _ (Fin.consEquiv (fun _ => n)).symm.injective using 1
    funext j
    simp only [Function.comp_apply, pullH_cupWord, cupWord_succ, extCupH_eq,
      pullH_cupH, ← pullH_comp_apply, h0, hs]
    rfl

lemma powerCode_injective [Fintype n] (hf : MVFinite X)
    (b : Basis n K (cohom K X 1)) :
    Function.Injective (powerCode (d := d) (finEval X) b) :=
  fun v w h => funext (Fintype.linearIndependent_iffₛ.mp
    (power_li hf b.linearIndependent d) v w h)

end

end OAI.NumberTheory.Transcendence.MixedTate.Andre
