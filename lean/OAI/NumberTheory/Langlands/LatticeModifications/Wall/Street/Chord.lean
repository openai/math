module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Melody
public import OAI.NumberTheory.Langlands.AG.QC.Exterior
import Mathlib.LinearAlgebra.Determinant

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space

variable {k : Type} [Field k] {X Y : Space k} {G : GD X}
    {f : X ⟶ Y} {p : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped Matrix

structure Chord (p : ℕ) (c : G.Coin ι) (M : QC Y)
    (q : G.Map (GD.discrete Y) f) where
  pluck {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :
    (ι → A) →ₗ[A] M.obj (f.app x)
  nat {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B)
    {x : X A} {y} (h : X.map φ x = y) (v) :
    M.map φ (by rw [← f.naturality,h]) (pluck x v) = pluck y (φ ∘ v)
  act {A : CommAlgCat.{0} k} [PerfectRing A p] {x y : X A} {a}
    (h : G.Edge a x y) (v) :
    M.map (𝟙 _) ((Y.map_id _).trans (still (h.push q))) (pluck x v) =
      pluck y (c.mat a *ᵥ v)
  surj {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :
    Function.Surjective (pluck x)

variable {n : ℕ} {c : G.Coin ι} {q : G.Map (GD.discrete Y) f}

private def string (A : Type) [CommRing A] (e : ι ≃ Fin n) :=
  (Pi.basisFun A ι).reindex e

open Module

section
variable {A V W : Type} [CommRing A]
    [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
    (u : V [⋀^Fin n]→ₗ[A] W) (b : (ι → A) →ₗ[A] V)
    (B : Basis (Fin n) A (ι → A))

omit [Fintype ι] [DecidableEq ι] in
private lemma tone (v : Fin n → (ι → A)) :
    u (b ∘ v) = B.det v • u (b ∘ B) := by
  suffices (u.compLinearMap b) = B.det.smulRight ((u.compLinearMap b) B) from
    DFunLike.congr_fun this v
  refine Basis.ext_alternating B (fun i h => ?_)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp h)
  change (u.compLinearMap b) (B ∘ σ) =
    B.det.smulRight ((u.compLinearMap b) B) (B ∘ σ)
  rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
  simp [Basis.det_self]

private lemma dominant (m : Matrix ι ι A) :
    u (fun i => b (m *ᵥ (B i))) = m.det • u (b ∘ B) := by
  simpa [Basis.det_self] using! tone u b B (Matrix.toLin' m ∘ B)

end

omit [Fintype ι] [DecidableEq ι] in
private lemma octaves {M : QC Y} {A : CommAlgCat.{0} k} {y : Y A}
    (b : (ι → A) →ₗ[A] M.obj y) (h : Function.Surjective b)
    (B : Basis (Fin n) A (ι → A)) (v : (M.exterior n).obj y) :
    ∃ r : A, r • (M.wedge (b ∘ B)) = v := by
  induction v using QC.exterior_induction with
  | wedge v =>
    choose a ha using (fun i => h (v i))
    have : b ∘ a = v := funext ha
    exact ⟨_, this ▸ (tone M.wedge b B a).symm⟩
  | zero => exact ⟨0, zero_smul ..⟩
  | add x y h g =>
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,rfl⟩ := g
    exact ⟨_, add_smul a b _⟩
  | smul r x h =>
    obtain ⟨a,rfl⟩ := h
    exact ⟨_, mul_smul r a _⟩

private lemma string_map {A B : CommAlgCat.{0} k} (φ : A ⟶ B) (e : ι ≃ Fin n) (i) :
    φ ∘ (string A e i) = string B e i := by
  simp only [string,Basis.reindex_apply,Pi.basisFun_apply]
  ext j
  simp [Pi.single_apply]

variable [Fact p.Prime] [CharP k p] [PerfectRing k p] [ChartedAPI k]
    (cx : Charted X) (ca : Charted G.arr)
include cx ca

lemma Chord.det {M : QC Y} (d : Chord p c M q)
    (r : M.HasRank n) (h : Fintype.card ι = n) :
    c.line.cls = ((rest r.det).pull q).cls := by
  let e := Fintype.equivFinOfCardEq h
  refine Melody.cls (c := c.det) (p := p)
    ⟨fun x => M.wedge (d.pluck x ∘ string _ e), ?_, ?_,
      fun x => octaves _ (d.surj x) _⟩ cx ca
  · intro A B _ _ φ x y hxy
    change (M.exterior n).map φ _ (M.wedge _) = M.wedge _
    rw [QC.exterior_map_wedge]
    apply congrArg
    funext i
    exact (d.nat φ hxy _).trans (congrArg _ (string_map φ e i))
  · intro A _ x y a hxy
    refine (rest_act r.det (hxy.push q) _).trans ?_
    change (M.exterior n).map _ _ (M.wedge _) = (c.mat a).det • M.wedge _
    rw [QC.exterior_map_wedge]
    refine Eq.trans ?_ (dominant M.wedge (d.pluck y) (string A e) (c.mat a))
    exact congrArg _ (funext fun i => d.act hxy _)

lemma Chord.single {M : QC.Line Y} (d : Chord p c M.sheaf q)
    (h : Fintype.card ι = 1) :
    c.line.cls = ((rest M).pull q).cls := by
  have : Unique ι := Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp h)
  refine Melody.cls (c := c.det) (p := p)
    ⟨fun x => d.pluck x 1, ?_, ?_, ?_⟩ cx ca
  · intro A B _ _ φ x y hxy
    exact (d.nat φ hxy _).trans (congrArg _ (funext fun _ => map_one φ.hom))
  · intro A _ x y a hxy
    refine (rest_act M (hxy.push q) _).trans ((d.act hxy 1).trans ?_)
    change _ = (c.mat a).det • d.pluck y 1
    rw [← map_smul]
    apply congrArg
    ext i
    simp [Matrix.mulVec,dotProduct,Matrix.det_unique,show i = default from Subsingleton.elim ..]
  · intro A _ x v
    obtain ⟨b,rfl⟩ := d.surj x v
    use b default
    refine (map_smul (d.pluck x) (b default) 1).symm.trans ?_
    apply congrArg
    ext i
    simp [show i = default from Subsingleton.elim ..]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
