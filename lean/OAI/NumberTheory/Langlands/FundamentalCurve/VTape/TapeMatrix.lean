module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.NullEdge
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Algebra
public import OAI.NumberTheory.Langlands.ModeIrred

/-!
# From tape to block matrix volume

The matrix volume `Model.V` is obtained by realizing the off-diagonal entries by a system
of pure wave profiles. This file also proves the elementary laws for `V`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [Arith.Ambient R]

open Arith hiding width
open scoped Analysis.Langlands.Frobenius

open MatrixVolume
open scoped BlockNorm
variable {ι : Type} {S : Finset ι} {P Q : ι → ι → LProfile G}
  {k w : ι → ℝ}
variable {κ : Type}

section
omit [T2Space G] [SecondCountableTopology G]

/-- Profiles P represent the off-diagonal entries of D on S. -/
structure Presents (p : TimeMode G) (W : LProfile G → Prop) (S : Finset ι)
    (P : ι → ι → LProfile G) (D : Sq p.dim ι) : Prop extends SymEdges S P where
  wave : AllEdges S P W
  coord : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (P i j).coord p = D j i

namespace Presents
variable {p : TimeMode G} {W : LProfile G → Prop} {D E : Sq p.dim ι}
  (h : Presents p W S P D)
include h

lemma mono {T : Finset ι} (hs : T ⊆ S) : Presents p W T P D where
  toSymEdges := h.toSymEdges.mono hs
  wave i hi j hj := h.wave i (hs hi) j (hs hj)
  coord i hi j hj := h.coord i (hs hi) j (hs hj)

lemma of_off (he : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → D i j = E i j) :
    Presents p W S P E :=
  { h with coord := fun _ hi _ hj hn => (h.coord _ hi _ hj hn).trans (he _ hj _ hi hn.symm) }

lemma submatrix {T : Finset κ} {f : κ → ι} (hf : Set.BijOn f T S) :
    Presents p W T (fun i j => P (f i) (f j)) (D.submatrix f f) where
  rev _ hi _ hj := h.rev _ (hf.1 hi) _ (hf.1 hj)
  diag _ hi := h.diag _ (hf.1 hi)
  wave _ hi _ hj := h.wave _ (hf.1 hi) _ (hf.1 hj)
  coord _ hi _ hj hn := h.coord _ (hf.1 hi) _ (hf.1 hj) (hn <| hf.2.1 hi hj ·)

lemma bump (i : ι) (a s : ℝ) : Presents p W S P (bump a D i s) := by
  classical
  refine h.of_off ?_
  intro j _ l _ hne
  simp [MatrixVolume.bump,Matrix.single,show ¬ (i = j ∧ i = l) from fun ⟨e,f⟩ => hne (e.symm.trans f)]

lemma coord_eq (h' : Presents p W S Q D) : ∀ i ∈ S, ∀ j ∈ S,
    (P i j).coord p = (Q i j).coord p := by
  intro i hi j hj
  rcases eq_or_ne i j with rfl|hne
  · rw [h.diag _ hi,h'.diag _ hi]
  · rw [h.coord _ hi _ hj hne,h'.coord _ hi _ hj hne]

omit h in
lemma choose (M : ι → ι → LProfile G → Prop) (hw : ExactWaves p W)
    (hD : Herm p.alg D) (h₀ : ∀ i ∈ S, M i i 0)
    (hex : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∃ F, W F ∧ F.coord p = D j i ∧ M i j F ∧ M j i F.rev) :
    ∃ P, Presents p W S P D ∧ ∀ i ∈ S, ∀ j ∈ S, M i j (P i j) := by
  let A i j (F : LProfile G) := W F ∧ (i ≠ j → F.coord p = D j i) ∧ M i j F
  obtain ⟨P,hP,ha⟩ := choose_edges (S := S) A
    (fun i hi => ⟨hw.zero,fun h => (h rfl).elim,h₀ i hi⟩)
    (fun i hi j hj hn => by
      obtain ⟨F,hf,fc,m,m'⟩ := hex _ hi _ hj hn
      refine ⟨F,⟨hf,fun _ => fc,m⟩,hw.rev hf,fun _ => ?_,m'⟩
      rw [LProfile.coord_rev,fc,hD.1.apply i j])
  exact ⟨P, ⟨hP,fun _ hi _ hj => (ha _ hi _ hj).1,fun _ hi _ hj => (ha _ hi _ hj).2.1⟩,
    fun _ hi _ hj => (ha _ hi _ hj).2.2⟩

end Presents
end

namespace Model

variable {t : VTape R G} {p : TimeMode G} {W : LProfile G → Prop} {a : ℝ}
  (h : Model t p W a)
include h

open Finset Classical
variable {D E : Sq p.dim ι}

lemma present (hD : Herm p.alg D) : ∃ P, Presents p W S P D := by
  obtain ⟨P,hP,_⟩ := Presents.choose (S := S) (fun _ _ _ => True) h.toExactWaves hD
    (fun _ _ => trivial)
    (fun i _ j _ _ => by simpa using h.onto (hD.2 j i))
  exact ⟨P,hP⟩

/-- For nonfinite ι or non-presentable D we can use arbitrary values. -/
def V (_ : Model t p W a) : Volume p.dim where
  v {ι} D :=
    if e : ∃ r, ∃ S : Finset ι, (∀ i, i ∈ S) ∧
        ∃ P, Presents p W S P D ∧ t.vol S (width a D) P = r
      then e.choose else 0

variable [ChargeTensorAPI]

theorem V_eq [Fintype ι] (hp : Presents p W univ P D) :
    h.V.v D = t.vol univ (width a D) P := by
  dsimp only [V]; split
  next e =>
    obtain ⟨T,hT,Q,hq,e'⟩ := e.choose_spec
    obtain rfl : T = univ := eq_univ_of_forall hT
    exact e'.symm.trans (h.vol_invariant _ hq.toSymEdges hp.toSymEdges
      hq.wave hp.wave (hq.coord_eq hp))
  next e => exact (e ⟨_,_,mem_univ,P,hp,rfl⟩).elim

theorem realizes : t.Realizes p W a h.V :=
  fun _ s w c => h.V_eq ⟨s,fun i _ j _ => w i j,fun i _ j _ => c i j⟩

/-- Compute matrix volume on another index space. -/
lemma V_at [Fintype κ] {E : Sq p.dim κ} (hP : SymEdges S P) (hw : AllEdges S P W)
    (f : κ → ι) (hf : Set.BijOn f Set.univ S)
    (hc : ∀ i j, i ≠ j → (P (f i) (f j)).coord p = E j i)
    (hk : ∀ i, k (f i) = width a E i) :
    h.V.v E = t.vol S k P := by
  have mem i : f i ∈ S := hf.1 (Set.mem_univ i)
  have hp : Presents p W univ (fun i j => P (f i) (f j)) E :=
    ⟨⟨fun i _ j _ => hP.rev _ (mem i) _ (mem j),fun i _ => hP.diag _ (mem i)⟩,
      fun i _ j _ => hw _ (mem i) _ (mem j), fun i _ j _ => hc i j⟩
  rw [h.V_eq hp]
  exact vol_reindex (by simpa using hf : Set.BijOn f ↑(univ : Finset κ) S)
    (fun i _ => (hk i).symm) (fun _ _ _ _ => rfl)

lemma V_submatrix [Fintype κ] (hp : Presents p W S P D)
    {f : κ → ι} (hf : Set.BijOn f Set.univ S) :
    h.V.v (D.submatrix f f) = t.vol S (width a D) P :=
  h.V_at hp.toSymEdges hp.wave _ hf
    (fun _ _ hn => hp.coord _ (hf.1 trivial) _ (hf.1 trivial) (hn <| hf.2.1 trivial trivial ·))
    (fun _ => rfl)

lemma empty [IsEmpty ι] (D : Sq p.dim ι) : h.V.v D = 1 := by
  let := Fintype.ofFinite ι
  have hp : Presents p W univ 0 D := ⟨⟨isEmptyElim,isEmptyElim⟩,isEmptyElim,isEmptyElim⟩
  rw [h.V_eq hp, univ_eq_empty, h.vol_empty]

variable [Fintype ι]

lemma perm (e : κ ≃ ι) (hD : Herm p.alg D) : h.V.v (D.submatrix e e) = h.V.v D := by
  let := Fintype.ofEquiv ι e.symm
  obtain ⟨P,hp⟩ := h.present (S := univ) hD
  rw [h.V_eq hp,h.V_submatrix hp]
  simp

lemma congr_matrix (hD : Herm p.alg D) (hs : Same D E) : h.V.v D = h.V.v E := by
  obtain ⟨P,hp⟩ := h.present (S := univ) hD
  rw [h.V_eq hp,h.V_eq (hp.of_off (fun i _ j _ => hs.2 i j))]
  have hw : width a D = width a E := funext fun i => by simp [width,hs.1]
  rw [hw]

lemma range (hD : Herm p.alg D) : 0 ≤ h.V.v D ∧ h.V.v D ≤ ∏ i, max (width a D i) 0 := by
  obtain ⟨P,hp⟩ := h.present (S := univ) hD
  rw [h.V_eq hp]
  exact ⟨h.vol_nonneg,h.vol_le_prod hp.toSymEdges⟩

omit [ChargeTensorAPI] [Fintype ι] in
lemma width_bump (D : Sq p.dim ι) (i j : ι) (s : ℝ) :
    width a (bump a D i s) j = width a D j + if j = i then s else 0 := by
  by_cases he : i = j
  · subst j
    simp [width,bump,mul_add,width_diag p.dim_pos h.pos.ne']
  · simp [width,bump,Matrix.single,he, Ne.symm he]

omit h [ChargeTensorAPI] in
lemma erase_bij (i : ι) :
    Set.BijOn (fun j : Without i => j.val) Set.univ (univ.erase i) := by
  refine ⟨fun j _ => mem_erase.mpr ⟨j.2,mem_univ _⟩,
    fun _ _ _ _ => Subtype.ext, fun j hj =>
      ⟨⟨j,(mem_erase.mp hj).1⟩,trivial,rfl⟩⟩

lemma V_delete (hp : Presents p W univ P D) (i : ι) :
    h.V.v (delete D i) = t.vol (univ.erase i) (width a D) P :=
  h.V_submatrix (hp.mono (subset_univ _)) (erase_bij i)

lemma width_diff (hD : Herm p.alg D) (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    h.V.delta a D i s ≤ s * h.V.v (delete D i) := by
  obtain ⟨P,hp⟩ := h.present (S := univ) hD
  have he (j : ι) (hj : j ∈ univ.erase i) :
      width a D j = width a (bump a D i s) j := by simp [h.width_bump,(mem_erase.mp hj).1]
  have hs' : SymEdges (insert i (univ.erase i)) P := hp.toSymEdges.mono (subset_univ _)
  have b := h.vol_width (notMem_erase i _ ) hs' he
  rw [insert_erase (mem_univ _), h.width_bump, ite_eq_left rfl, add_sub_cancel_left, max_eq_left hs] at b
  rw [Volume.delta,h.V_eq hp,h.V_eq (hp.bump ..),h.V_delete hp,
    vol_congr he (fun _ _ _ _ => rfl)]
  exact b

end Model

section
omit [T2Space G] [SecondCountableTopology G]

def probe (P : ι → ι → LProfile G) (A : ι → LProfile G) :
    ι ⊕ Unit → ι ⊕ Unit → LProfile G
  | .inl i, .inl j => P i j
  | .inr _, .inl j => A j
  | .inl i, .inr _ => (A i).rev
  | .inr _, .inr _ => 0

variable [Fintype ι] {A : ι → LProfile G}
open Finset

lemma SymEdges.probe (h : SymEdges univ P) (A : ι → LProfile G) :
    SymEdges univ (probe P A) where
  rev := by
    rintro (i|_) _ (j|_) _ <;> simp [VTape.probe]
    exact h.rev i (mem_univ _) j (mem_univ _)
  diag := by
    rintro (i|_) _
    · exact h.diag i (mem_univ _)
    · rfl

lemma Presents.probe {p : TimeMode G} {W : LProfile G → Prop} {D : Sq p.dim ι}
    (h : Presents p W univ P D) (hw : ExactWaves p W) (hwa : ∀ i, W (A i))
    {x : ι → Mat p.dim} (hc : ∀ i, (A i).coord p = x i) (a r : ℝ) :
    Presents p W univ (probe P A) (augment a D x r) where
  toSymEdges := h.toSymEdges.probe A
  wave := by
    rintro (i|_) _ (j|_) _
    · exact h.wave i (mem_univ _) j (mem_univ _)
    · exact hw.rev (hwa i)
    · exact hwa j
    · exact hw.zero

  coord := by
    rintro (i|_) _ (j|_) _ hn
    · exact h.coord i (mem_univ _) j (mem_univ _) (fun e => hn (congrArg Sum.inl e))
    · rw [VTape.probe,LProfile.coord_rev,hc]; rfl
    · exact hc j
    · exact (hn rfl).elim

open Classical in
lemma inl_bij :
    Set.BijOn (Sum.inl : ι → ι ⊕ Unit) (Set.univ : Set ι) ((univ : Finset (ι ⊕ Unit)).erase (.inr ())) := by
  refine ⟨fun _ _ => ?_, fun _ _ _ _ => Sum.inl.inj, ?_⟩
  · simp
  · rintro (i|⟨⟩) hi
    · exact ⟨i,trivial,rfl⟩
    · exact ((mem_erase.mp hi).1 rfl).elim

end

namespace Model

variable {t : VTape R G} {p : TimeMode G} {W : LProfile G → Prop} {a : ℝ}
  (h : Model t p W a)
include h

open Finset Classical

lemma probe_width {D : Sq p.dim ι} {x : ι → Mat p.dim} {r : ℝ} :
    width a (augment a D x r) = Sum.elim (width a D) (fun _ => r) := by
  funext j
  rcases j with _|_
  · rfl
  · exact width_diag p.dim_pos h.pos.ne' r

variable [ChargeTensorAPI] [Fintype ι] {D : Sq p.dim ι}

lemma V_probe (hp : Presents p W univ P D)
    {A : ι → LProfile G} (hwa : ∀ i, W (A i))
    {x : ι → Mat p.dim} (hc : ∀ i, (A i).coord p = x i) (r : ℝ) :
    h.V.v (augment a D x r) =
      t.vol univ (Sum.elim (width a D) (fun _ => r)) (probe P A) := by
  rw [h.V_eq (hp.probe h.toExactWaves hwa hc ..),h.probe_width]

lemma split (hD : Herm p.alg D) {r : ℝ} (hr : 0 ≤ r) :
    h.V.v (augment a D 0 r) = r * h.V.v D := by
  obtain ⟨P,hp⟩ := h.present (S := univ) hD
  rw [h.V_probe hp (A := fun _ => 0) (fun _ => h.zero) (by simp), h.V_eq hp]
  let k : ι ⊕ Unit → ℝ := Sum.elim (width a D) (fun _ => r)
  let i : ι ⊕ Unit := .inr ()
  have hsp := hp.toSymEdges.probe (fun _ => 0)
  have split := h.vol_split (w := k) (notMem_erase i univ) (hsp.mono (subset_univ _))
    (by rintro (_|_) _ <;> rfl)
  rw [insert_erase (mem_univ _),show k i = r from rfl,max_eq_left hr] at split
  exact split.trans (congrArg _ (vol_reindex (f := Sum.inl) (by simpa using inl_bij)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)).symm)

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Model
