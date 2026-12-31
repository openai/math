module

public import Mathlib.RingTheory.RingHom.Etale

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Fit

import OAI.NumberTheory.Langlands.AG.Space.PointValues
import Mathlib.RingTheory.Etale.Pi
import OAI.NumberTheory.Langlands.AG.Cartesian
import OAI.NumberTheory.Langlands.PerfectionPullback
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Existence of fitted frames locally -/
public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair
open AG _root_.OAI.NumberTheory.Langlands.Witt Lat _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {b n D : ℕ}
    {A B : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p]
    [CommRing B] [ZeroCast B p] [PerfectRing B p]
    {x : Pair p D n A} {s : Sig b n}

namespace Graph

variable (g : x.Graph s) (hx : x.M = Lat.std p n A)

lemma band_map (d) (φ : A →+* B) {u} (hu : u ∈ g.band hx 1 d) :
    φ ∘ u ∈ (g.map φ).band (std_change hx φ) 1 d := by
  obtain ⟨v,rfl⟩ := hu
  refine ⟨⟨_, vec_mem φ v.property⟩,?_⟩
  have k := coord_map 1 φ ⟨v,g.std_of hx v.property⟩
  rw [map_one] at k
  exact k

private lemma in_of_span {R : Type} [CommRing R] {V : Type} [AddCommGroup V] [Module R V]
    {L : Submodule R V} (M : Submodule R L) {S : Set V}
    (e : L = Submodule.span R S)
    (gen : ∀ v ∈ S, ∀ h, (⟨v,h⟩ : L) ∈ M) (v : L) : v ∈ M := by
  subst L
  obtain ⟨x,h⟩ := v
  induction h using Submodule.span_induction with
  | mem _ hx => exact gen _ hx _
  | zero => exact M.zero_mem
  | add _ _ _ _ i j => exact M.add_mem i j
  | smul _ _ _ i => exact M.smul_mem _ i

lemma band_span (d) (φ : A →+* B) (W : Submodule B (Fin n → B))
    (hw : ∀ u ∈ g.band hx 1 d, φ ∘ u ∈ W) :
    (g.map φ).band (std_change hx φ) 1 d ≤ W := by
  rintro _ ⟨v,rfl⟩
  refine in_of_span (W.comap ((g.map φ).bandMap (std_change hx φ) 1 d))
    (S:=mapVec φ '' (g.R d).sub) rfl ?_ v
  rintro _ ⟨u,hu,rfl⟩ _
  have k := coord_map 1 φ ⟨u,g.std_of hx hu⟩
  rw [map_one] at k
  change coord 1 (changeStd φ ⟨u,g.std_of hx hu⟩) ∈ W
  rw [k]
  exact hw _ ⟨⟨u,hu⟩,rfl⟩

private lemma select {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p]
    (φ : A →+* K) (r : ℕ) (hr : r ≤ n) :
    ∃ v : Fin r → Fin n → A,
      (∀ i, v i ∈ g.band hx 1 (s.idx (i.castLE hr)).hi) ∧
      LinearIndependent K (fun i => φ ∘ v i) := by
  induction r with
  | zero => exact ⟨0,fun i => Fin.elim0 i,linearIndependent_empty_type⟩
  | succ r ih =>
    obtain ⟨v,w,l⟩ := ih (le_of_lt hr)
    let d := (s.idx ⟨r,hr⟩).hi
    let W := Submodule.span K (Set.range (fun i => φ ∘ v i))
    have pick : ∃ u ∈ g.band hx 1 d, φ ∘ u ∉ W := by
      by_contra! h
      have k := Submodule.finrank_mono (g.band_span hx d φ W h)
      unfold W at k

      rw [finrank_span_eq_card l,Fintype.card_fin,
        ((g.map φ).band_rank _ _ _).finrank] at k
      exact (s.in_idx _).2.not_ge k
    obtain ⟨u,a,b⟩ := pick
    refine ⟨Fin.snoc v u, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact a
      | cast i => rw [Fin.snoc_castSucc]; exact w i
    · convert linearIndependent_finSnoc.mpr ⟨l,b⟩ using 1; try rfl
      funext i
      induction i using Fin.lastCases <;> simp



private lemma prime_frame (q : PrimeSpectrum A) :
    ∃ F : Matrix (Fin n) (Fin n) A,
      (∀ i, F.col i ∈ g.band hx 1 (s.idx i).hi) ∧ q ∈ PrimeSpectrum.basicOpen F.det := by
  obtain ⟨K,_,_,_,_,φ,e⟩ :=
    Space.residuePerfect p (A:=CommAlgCat.of A A) q
  let ψ : A →+* K := φ.hom.toRingHom
  change PrimeSpectrum.comap ψ ⊥ = q at e
  obtain ⟨v,w,l⟩ := g.select hx ψ n le_rfl
  let F := Matrix.of fun i j => v j i
  refine ⟨F,w,?_⟩
  rw [← e]
  change ψ F.det ≠ 0
  rw [ψ.map_det]
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_cols_iff_isUnit]
  exact l

lemma fit_band (f : MatUnit n A)
    (w : ∀ i, f.val.col i ∈ g.band hx 1 (s.idx i).hi) : Fit g f := by
  intro d i hi
  apply Lat.le_def.mp (g.R_mono (((s.in_idx i).lt d).mp hi))
  refine (g.band_mem 1 hx _ (col f i)).mp ?_
  rw [show coord 1 (col f i) = col₀ f i by simpa using coord_mul (p:=p) 1 f i]
  exact w i

open _root_.CategoryTheory Space

private lemma perfect_etale {C : Type} [CommRing C] [Algebra A C] [Algebra.Etale A C] :
    PerfectRing C p := by
  let R := CommAlgCat.of A A
  let S := CommAlgCat.of A C
  let φ : R ⟶ S := CommAlgCat.ofHom (Algebra.ofId A C)

  have : PerfectRing R p := inferInstanceAs (PerfectRing A p)
  have et : Etale (Spec.map φ) :=
    locally_spec.mpr (show (algebraMap A C).Etale from RingHom.etale_algebraMap.mpr inferInstance)
  exact (isPerfect_spec p S).mp ⟨(Space.isIso_iff_bijective _).mp
    (et.rootProj p).isIso_snd_of_isIso⟩


private lemma pi_frame {I : Type} [Fintype I] (R : I → Type) [∀ i, CommRing (R i)]
    [∀ i, Algebra A (R i)] [ZeroCast (∀ i, R i) p] [PerfectRing (∀ i, R i) p]
    (F : I → Matrix (Fin n) (Fin n) A)
    (w : ∀ t i, (F t).col i ∈ g.band hx 1 (s.idx i).hi)
    (unit : ∀ t, IsUnit (algebraMap A (R t) (F t).det)) :
    ∃ f, Fit (g.map (algebraMap A (∀ i, R i))) f := by
  classical
  let M : Matrix (Fin n) (Fin n) (∀ i, R i) :=
    Matrix.of fun i j t => algebraMap A (R t) (F t i j)
  have un (t) : IsUnit (M.det t) := by
    change IsUnit (Pi.evalRingHom R t M.det)
    rw [(Pi.evalRingHom R t).map_det]
    specialize unit t
    rw [(algebraMap A (R t)).map_det] at unit
    exact unit
  have u : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact ⟨⟨_,fun t => (un t).unit.inv,
      funext fun t => (un t).unit.val_inv, funext fun t => (un t).unit.inv_val⟩,rfl⟩
  let φ := algebraMap A (∀ i, R i)
  refine ⟨u.unit,(g.map φ).fit_band (std_change hx φ) _ (fun i => ?_)⟩
  change M.col i ∈ _

  let e (t) : ∀ i, R i := fun j => if t = j then 1 else 0
  have col : M.col i = ∑ t, e t • (φ ∘ (F t).col i) := by
    funext j t
    simp [e]
    rfl
  rw [col]
  exact Submodule.sum_mem _ (fun t _ => Submodule.smul_mem _ _ (g.band_map hx _ φ (w t i)))

open PrimeSpectrum

include hx in
lemma tune :
    ∃ (B : Type) (_ : CommRing B) (_ : ZeroCast B p) (_ : PerfectRing B p)
      (φ : A →+* B), φ.Etale ∧ Function.Surjective (PrimeSpectrum.comap φ) ∧
        ∃ z, Fit (g.map φ) z := by
  choose F w h using g.prime_frame hx
  obtain ⟨I,cv⟩ := isCompact_univ.elim_finite_subcover
    (fun t => (basicOpen (F t).det : Set (PrimeSpectrum A)))
    (fun _ => (basicOpen _).isOpen) (fun t _ => Set.mem_iUnion.mpr ⟨t,h t⟩)
  let R (t : I) := Localization.Away (F t).det
  let B := ∀ t, R t
  have inst (t) : Algebra.Etale A (R t) := Algebra.Etale.of_isLocalizationAway (F t).det
  have := ZeroCast.algebra A B p
  have : PerfectRing B p := perfect_etale (A:=A)
  refine ⟨B,inferInstance,inferInstance,inferInstance,algebraMap A B,
    RingHom.etale_algebraMap.mpr inferInstance,?_,
    g.pi_frame hx R (fun t => F t) (fun t => w t)
      (fun _ => IsLocalization.Away.algebraMap_isUnit _)⟩

  intro t
  obtain ⟨i,m⟩ := Set.mem_iUnion.mp (cv (Set.mem_univ t))
  obtain ⟨hi,h⟩ := Set.mem_iUnion.mp m
  let j : I := ⟨i,hi⟩
  have m : t ∈ Set.range (comap (algebraMap A (R j))) := by
    rw [localization_away_comap_range (R j) (F j).det]
    exact h
  obtain ⟨q,e⟩ := m
  refine ⟨comap (Pi.evalRingHom R j) q,?_⟩
  change (comap (algebraMap A B) ∘ _) q = _
  rw [← comap_comp]
  exact e

end Graph
end OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair
