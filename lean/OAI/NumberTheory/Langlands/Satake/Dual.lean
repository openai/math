module

public import OAI.NumberTheory.Langlands.Satake.Sum
public import OAI.NumberTheory.Langlands.SatakeDefs
import OAI.NumberTheory.Langlands.Newton

/-!
# Duality for minuscule operators

Inverse transpose takes minuscule right cosets to complementary ones after
a central scaling. We deduce adjunction and transformation of eigenvalues.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace OAI.NumberTheory.Langlands.Satake

open Extensions

open MGL (maxK diag fromIntegers contragredient)

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]
  [IsUltrametricDist K] {r s : ℕ}

lemma colLattice_mem (a : MGL n K) (ha : a ∈ maxK n K) :
    colLattice a ⊆ colLattice 1 := by
  rw [← MGL.range_fromIntegers] at ha
  obtain ⟨a,rfl⟩ := ha
  rintro _ ⟨v,rfl⟩
  refine ⟨a.val *ᵥ v, ?_⟩
  simp only [Units.val_one, Matrix.one_mulVec]
  ext i
  simp [Matrix.mulVec, dotProduct, MGL.val_fromIntegers_apply]

lemma colLattice_of_mem {g g' : MGL n K} (h : g⁻¹ * g' ∈ maxK n K) :
    colLattice g = colLattice g' := by
  have aux {x y : MGL n K} (h : x⁻¹ * y ∈ maxK n K) : colLattice y ⊆ colLattice x := by
    have := Set.image_mono (f := (x.val *ᵥ ·)) (colLattice_mem _ h)
    rwa [← colLattice_mul, ← colLattice_mul, mul_inv_cancel_left, mul_one] at this
  exact (aux (by simpa using (maxK n K).inv_mem h)).antisymm (aux h)

open IsLocalRing in
omit [LocalFld K] in
lemma lattice_injective : Function.Injective (Cell.lattice (n:=n) (K:=K) (r:=r)) := by
  intro c d he
  apply Cell.ext
  apply Submodule.ext
  intro v
  choose x hx using fun i => residue_surjective (v i)
  have h (s : Cell n K r) :
      v ∈ s.sub ↔ (fun i => (x i : K)) ∈ s.lattice := by
    rw [← (show (fun i => residue (integers K) (x i)) = v from funext hx)]
    constructor
    · exact fun hx => ⟨x,hx,rfl⟩
    · rintro ⟨y,hy,he⟩
      have : y = x := funext fun i => Subtype.ext (congrFun he i)
      subst y
      exact hy
  rw [h, h, he]

omit [LocalFld K] in
lemma contragredient_mem {g : MGL n K} (h : g ∈ maxK n K) :
    contragredient g ∈ maxK n K :=
  MGL.transpose_mem_maxK_ultra ((maxK _ _).inv_mem h)

local notation "z₀" => MGL.scalar (Fin n) (uniformizer K)

/-- Central scaled inverse transpose. -/
def cellFlip (g : MGL n K) := z₀ * contragredient g

omit [LocalFld K] [IsUltrametricDist K] in
lemma contragredient_diag (a : Fin n → Kˣ) :
    contragredient (diag a) = (diag a)⁻¹ := by
  rw [MGL.contragredient_apply, ← map_inv]
  exact Units.ext (Matrix.diagonal_transpose _)

lemma flip_flip (g : MGL n K) : cellFlip (cellFlip g) = g := by
  have he : contragredient z₀ = z₀⁻¹ := contragredient_diag (fun _ => _)
  rw [cellFlip, cellFlip, map_mul, he, MGL.contragredient_contragredient, mul_inv_cancel_left]

lemma flip_step (J : Finset (Fin n)) : cellFlip (step K J) = step K Jᶜ := by
  change diag (fun _ => uniformizer K) * contragredient _ = _
  rw [step, step, contragredient_diag, ← map_inv, ← map_mul]
  congr 1
  funext i
  by_cases h : i ∈ J <;> simp [h]

lemma flip_lattice {g g' : MGL n K} (h : colLattice g = colLattice g') :
    colLattice (cellFlip g) = colLattice (cellFlip g') := by
  apply colLattice_of_mem
  rw [cellFlip, cellFlip, mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← map_inv, ← map_mul]
  exact contragredient_mem (inv_mul_mem h)

private lemma flip_cell (hrs : r+s=n) (c : Cell n K r) :
    ∃ d : Cell n K s, colLattice (cellFlip c.rep) = d.lattice := by
  obtain ⟨p,rfl⟩ := param.surjective c
  have hk := contragredient_mem (echU_mem_maxK p)
  rw [← MGL.range_fromIntegers] at hk
  obtain ⟨a,ha⟩ := hk
  let J : subsets n s := ⟨p.1.valᶜ, mem_subsets.mpr (by
    rw [Finset.card_compl, Fintype.card_fin, mem_subsets.mp p.1.prop]
    omega)⟩
  have he : cellFlip (triangular p) = fromIntegers n K a * step K J.val := by
    rw [cellFlip, triangular, map_mul, ← mul_assoc,
      Matrix.GeneralLinearGroup.scalar_commute, mul_assoc, ← ha]
    rw [← cellFlip, flip_step]
  refine ⟨mover a (coordinate J), (flip_lattice
    ((param p).colLattice_rep.trans (lattice_triangular p).symm)).trans ?_⟩
  rw [he, colLattice_mul, lattice_step J, lattice_mover]

lemma RightK.hecke_flip {F : MGL n K → ℂ} (hF : RightK F) (hrs : r+s=n) :
    hecke r (fun g => F (cellFlip g)) = hecke s F := by
  choose d hd using flip_cell (K:=K) hrs
  have he c := (hd c).trans (d c).colLattice_rep.symm
  have hbij : Function.Bijective d := by
    constructor
    · intro c c' h
      have := flip_lattice ((hd c).trans (by rw [h]; exact (hd c').symm))
      rw [flip_flip, flip_flip, Cell.colLattice_rep, Cell.colLattice_rep] at this
      exact lattice_injective this
    · intro b
      obtain ⟨c,hc⟩ := flip_cell (show s+r=n by omega) b
      refine ⟨c, lattice_injective ?_⟩
      have e := flip_lattice (hc.trans c.colLattice_rep.symm)
      rw [flip_flip, b.colLattice_rep, hd] at e
      exact e.symm
  exact Fintype.sum_equiv (Equiv.ofBijective d hbij) _ _ fun c => hF.eq_of_lattice (he c)

variable {A : Multiset ℂ} {W : MGL n K → ℂ}

omit [LocalFld K] in
lemma eigen_compl (ha : A.card = n) (hn : 0 ∉ A) (hrs : r+s=n) :
    A.prod * eigen n K (A.map (·⁻¹)) r = eigen n K A s := by
  rw [eigen, mul_left_comm, Multiset.prod_mul_esymm_inv A hn (by omega), eigen, ha,
    show n-r=s by omega, show n-s=r by omega, Nat.mul_comm]

lemma HasEigen.rightK (h : HasEigen A W) (g) : RightK (fun k => W (g*k)) :=
  fun k _ hk => (congrArg W (mul_assoc ..).symm).trans (h.right (g*k) hk)

lemma HasEigen.center (h : HasEigen A W) (g) :
    W (g*z₀) = A.prod * W g := by
  have hc : A.esymm n = A.prod := by simpa only [h.card] using A.esymm_card
  have e := ((h.rightK g).hecke_top).symm.trans (h.hecke n le_rfl g)
  simpa [eigen, hc] using e

lemma HasEigen.zero_notMem (h : HasEigen A W) (hne : W ≠ 0) : 0 ∉ A := by
  intro h0
  apply hne
  ext g
  simpa [Multiset.prod_eq_zero_iff.mpr h0] using h.center (g*z₀⁻¹)

lemma HasEigen.dual (h : HasEigen A W) (g₀) :
    HasEigen (A.map (·⁻¹)) (fun g => W (g₀ * contragredient g)) where
  card := by rw [Multiset.card_map, h.card]
  right g k hk := by rw [map_mul, ← mul_assoc, h.right _ (contragredient_mem hk)]
  hecke r hr g := by
    by_cases hn : W = 0
    · simp [hn]
    have ha := h.zero_notMem hn
    have hrs : r + (n-r) = n := by omega
    apply mul_left_cancel₀ (show A.prod ≠ 0 from mt Multiset.prod_eq_zero_iff.mp ha)
    rw [Finset.mul_sum, ← mul_assoc A.prod (eigen ..), eigen_compl h.card ha hrs]
    have e := ((h.rightK (g₀ * contragredient g)).hecke_flip hrs).trans
      (h.hecke _ (Nat.sub_le ..) _)
    refine Eq.trans ?_ e
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only
    rw [← h.center, map_mul, ← mul_assoc g₀, cellFlip, Matrix.GeneralLinearGroup.scalar_commute,
      mul_assoc]

end OAI.NumberTheory.Langlands.Satake
