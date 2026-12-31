module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Layer

/-! Relaying increments along a layer. The rectangle test can route a
possibly smaller increment; a pure target and a null slack suffice. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [Arith.Ambient R]

open Ctx
open Arith hiding width
open scoped Analysis.Langlands.Frobenius

open MatrixVolume
open scoped BlockNorm
variable {ι : Type} {S : Finset ι} {P Q : ι → ι → LProfile G}
  {k w : ι → ℝ}
variable {κ : Type}

open Finset Classical
variable [Fintype ι] {i : ι} {A B : ι → LProfile G} {F F' : LProfile G}
variable {u δ : ℝ} {b : Batch ℝ}

section
omit [T2Space G] [SecondCountableTopology G]

structure Relays (p : TimeMode G) (W : LProfile G → Prop)
    (F F' A B N : LProfile G) : Prop where
  wave : W B
  slack : W N
  null : N.coord p = 0
  route : ∃ C, Routes F F' A C ∧ B ≤ C + N

/-- Insert a row of increments. -/
def row (i : ι) (B : ι → LProfile G) (j l : ι) : LProfile G :=
  if j = i then (if l = i then 0 else B l)
  else if l = i then (B j).rev
  else 0

lemma symEdges_row (i : ι) (B : ι → LProfile G) :
    SymEdges univ (row i B) where
  rev := by
    intro j _ l _
    by_cases hj : j = i <;> by_cases hl : l = i <;> simp [row,hj,hl]
  diag j _ := by by_cases h : j = i <;> simp [row,h]

lemma cost_add (P Q : ι → ι → LProfile G) (j : ι) :
    cost univ (P + Q) j = cost univ P j + cost univ Q j := by
  simp [cost,LProfile.moment_add,sum_add_distrib]

lemma cost_row (i : ι) (B : ι → LProfile G) (j : ι) :
    cost univ (row i B) j =
      if j = i then ∑ l ∈ univ.erase i, (B l).moment else (B j).mass := by
  unfold cost
  split_ifs with hj
  · rw [← add_sum_erase _ _ (mem_univ i)]
    simp only [row, ite_eq_left hj, ↓reduceIte, LProfile.moment_zero, zero_add]
    exact sum_congr rfl fun l hl => by rw [ite_eq_right (mem_erase.mp hl).1]
  · rw [sum_eq_single i]
    · simp [row,hj]
    · intro l _ hl
      simp [row,hj,hl]
    · simp

variable {n : ℕ}

abbrev Border (n : ℕ) (ι : Type) := (ι → ℝ) × (ι → Mat n)

def border (a : ℝ) (i : ι) : Border n ι →L[ℝ] Sq n ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun d => Matrix.of fun j l =>
      if j = l then diagVal a (d.1 j)
      else if l = i then d.2 j else if j = i then star (d.2 l) else 0
    map_add' := by
      intro _ _
      ext j l : 2
      simp only [Matrix.of_apply, Matrix.add_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply]
      split_ifs <;> simp [diagVal,add_div,add_smul]
    map_smul' := by
      intro _ _
      ext j l : 2
      simp only [Matrix.of_apply, Matrix.smul_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
      split_ifs <;> simp [diagVal,mul_div_assoc,mul_smul]
  }

lemma border_apply (a : ℝ) (i : ι) (d : Border n ι) (j l : ι) :
    border a i d j l =
      if j = l then diagVal a (d.1 j)
      else if l = i then d.2 j else if j = i then star (d.2 l) else 0 := rfl

lemma herm_border {alg : StarSubalgebra ℝ (Mat n)} (a : ℝ)
    (d : Border n ι) (hd : ∀ j, d.2 j ∈ alg) : Herm alg (border a i d) := by
  constructor
  · apply Matrix.IsHermitian.ext
    intro j l
    by_cases e : j = l
    · simp [e,border_apply,diagVal]
    rw [border_apply,border_apply, ite_eq_right (Ne.symm e), ite_eq_right e]
    by_cases hj : j = i
    · simp [ite_eq_left hj, ite_eq_right (hj ▸ (Ne.symm e))]
    · by_cases hl : l = i <;> simp [hj,hl]
  · intro j l
    rw [border_apply]
    split_ifs
    · exact alg.smul_mem (alg.one_mem) _
    · exact hd _
    · exact star_mem (hd _)
    · exact alg.zero_mem

def kick (p : TimeMode G) (i : ι) (A B N : ι → LProfile G) : Border p.dim ι :=
  (fun j => (A j).mass + cost univ (row i N) j - cost univ (row i B) j,
   fun j => (B j).coord p)

/-- Unit width. -/
def dir (n : ℕ) (i : ι) : Border n ι := (fun j => if j = i then 1 else 0, 0)

end

namespace Model

variable {t : VTape R G} {p : TimeMode G} {W : LProfile G → Prop} {a : ℝ}
  (h : Model t p W a)
include h
variable {N : ι → LProfile G} {D : Sq p.dim ι}


lemma width_border (d : Border p.dim ι) (j : ι) :
    width a (D + border a i d) j = width a D j + d.1 j := by
  unfold width
  rw [Matrix.add_apply, border_apply, ite_eq_left rfl, theta_add, mul_add,
    width_diag p.dim_pos h.pos.ne']

private lemma present_plus (hp : Presents p W univ P D) (hb : ∀ j, W (B j))
    (d : Border p.dim ι) (hd : ∀ j, (B j).coord p = d.2 j) :
    Presents p W univ (P + row i B) (D + border a i d) where
  toSymEdges := hp.toSymEdges.add (symEdges_row ..)
  wave := by
    intro j hj l hl
    refine h.add (hp.wave j hj l hl) ?_
    unfold row
    split_ifs <;> first | exact h.zero | exact hb _ | exact h.rev (hb _)
  coord := by
    intro j hj l hl hne
    rw [Pi.add_apply, Pi.add_apply, LProfile.coord_add, hp.coord j hj l hl hne,
      Matrix.add_apply,border_apply, ite_eq_right hne.symm]
    unfold row
    split_ifs with hj hl
    · exact (hne (hj.trans hl.symm)).elim
    · rw [hd]
    · rw [LProfile.coord_rev,hd]
    · rw [LProfile.coord_zero]

variable [ChargeTensorAPI]

/-- Raw rank after insertion of null edges. -/
lemma rank_add_null (w : ι → ℝ)
    (hp : SymEdges univ P) (hq : SymEdges univ Q)
    (hno : ∀ j l, W (Q j l) ∧ (Q j l).coord p = 0) :
    t.rank univ w P ≤ t.rank univ (w + cost univ Q) (P + Q) := by
  let k := w - cost univ P
  have e := (h.add_null k hp (hp.add hq) (fun j _ l _ =>
    ⟨Q j l,(hno j l).1,(hno j l).2,rfl⟩)).1
  unfold vol k at e
  rwa [show cost univ (P + Q) = cost univ P + cost univ Q from funext (cost_add P Q),
    ← add_assoc, sub_add_cancel] at e

private lemma rank_relay {C : ι → LProfile G}
    (hp : Presents p W univ P D)
    (hw : ∀ j, w j = width a D j + (A j).mass + cost univ P j)
    (hr : ∀ j, Relays p W F F' (A j) (B j) (N j))
    (hc : ∀ j, B j ≤ C j + N j) (s : ℝ) :
    t.rank univ (Function.update w i (w i + s)) (P + row i C) ≤
      h.V.v (D + border a i (kick p i A B N + s • dir p.dim i)) := by
  refine (h.rank_add_null _ (hp.toSymEdges.add (symEdges_row ..))
    (symEdges_row i N) ?_).trans ?_
  · intro j l
    unfold row
    split_ifs
    · exact ⟨h.zero, LProfile.coord_zero _⟩
    · exact ⟨(hr l).slack,(hr l).null⟩
    · exact ⟨h.rev (hr j).slack, by rw [LProfile.coord_rev,(hr j).null,star_zero]⟩
    · exact ⟨h.zero, LProfile.coord_zero _⟩
  · rw [h.V_eq (h.present_plus hp (fun j => (hr j).wave) _ (by simp [kick,dir]))]
    refine (h.rank_antitone (Q := P + row i B) ?_).trans_eq (rank_eq_vol ?_)
    · intro j _ l _
      simp only [Pi.add_apply, add_assoc]
      suffices row i B j l ≤ row i C j l + row i N j l from
        fun x => add_le_add le_rfl (this x)
      unfold row
      split_ifs
      · simp
      · exact hc l
      · rw [← LProfile.rev_add]
        exact LProfile.rev_mono (hc j)
      · simp
    · intro j _
      rw [Pi.add_apply, h.width_border, cost_add]
      by_cases hj : j = i
      · simp [hj,hw,kick,dir]
        ring
      · simp [hj,hw,kick,dir]
        ring

end Model

def plus (A : ι → LProfile G) (k : ι → ℝ) (j : ι) := k j + (A j).mass

def errorProduct (i : ι) (A : ι → LProfile G) (k : ι → ℝ) :=
  ∏ j ∈ univ.erase i, max (plus A k j) 0

def score (t : VTape R G) (k : ι → ℝ) (u : ℝ)
    (P : ι → ι → LProfile G) (i : ι) (A : ι → LProfile G) (F : LProfile G) :=
  t.price (plus A k + cost univ P) u P i A F

namespace Model

variable {t : VTape R G} {p : TimeMode G} {W : LProfile G → Prop} {a : ℝ}
  (h : Model t p W a)
include h

variable [ChargeTensorAPI]
variable {D E : Sq p.dim ι}

theorem relay_layer (hp : Presents p W univ P D) (hk : ∀ j, 0 ≤ width a D j)
    (hu : 0 ≤ u) (hf : F ≤ F') {N : ι → LProfile G}
    (hr : ∀ j, Relays p W F F' (A j) (B j) (N j)) (hd : 0 ≤ δ)
    (hb : Exit (t.k.T u) (t.kernel u F) (t.kernel u F') δ t.k.mult b) :
    t.score (width a D) u P i A F - t.score (width a D) u P i A F' ≤
      ∑ j, b.w j * h.V.v (D + border a i (kick p i A B N + b.val j • dir p.dim i)) +
        δ * b.mass * errorProduct i A (width a D) := by
  choose C hc hc' using fun j => (hr j).route
  apply (h.raw_layer hp.toSymEdges hu hf (fun j _ => hc j)
    (hp.toSymEdges.add (symEdges_row i C)) _ _ rfl _ hd hb).trans
  · exact add_le_add (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (h.rank_relay hp (fun _ => rfl) hr hc' _) (hb.nonneg _)) le_rfl
  · intro j hj l hl
    simp [row,hj,hl]
  · intro j hj
    simp [row,hj]
  · intro j
    exact add_nonneg (add_nonneg (hk j) (A j).mass_nonneg) cost_nonneg

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Model
