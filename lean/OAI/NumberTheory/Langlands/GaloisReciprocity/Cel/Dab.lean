module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Scale

/-!
# Real grid data
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


structure RealGrid (Y : Grid L) : Prop where
  finite : (support Y).Finite
  facet (p : Spot L) : p.1.facet (Y p) = Y p
  symmetry (p : Spot L) : Y (mate p) = star (Y p)

def pip (p : Spot L) (f : Frame L) : Grid L :=
  fun q => if q=p then f else 0

def dab (p : Spot L) (f : Frame L) : Grid L :=
  pip p f + pip (mate p) (star f)

lemma mate_swap (p q : Spot L) : mate p = q ↔ p = mate q :=
  ⟨fun h => by rw [←h,mate_mate],fun h => by rw [h,mate_mate]⟩

variable {p : Spot L} {f : Frame L}

lemma mate_facet (h : p.1.facet f = f) :
    (mate p).1.facet (star f) = star f := by
  simp only [mate,Mode.twin_facet,h]

lemma pip_facet (h : p.1.facet f = f) (q : Spot L) :
    q.1.facet (pip p f q) = pip p f q := by
  by_cases e : q=p
  · simpa [pip,e]
  · simp [pip,e]

lemma dab_zero {q} (h : q ≠ p) (k : q ≠ mate p) : dab p f q = 0 := by
  simp [dab,pip,h,k]

lemma real_dab (h : p.1.facet f = f) : RealGrid (dab p f) where
  finite := (finite_singleton (mate p) |>.insert p).subset (by
    intro q hq
    by_contra! e
    rw [mem_insert_iff,mem_singleton_iff,not_or] at e
    exact hq (dab_zero e.1 e.2))
  facet q := by rw [dab,Pi.add_apply,map_add,pip_facet h,pip_facet (mate_facet h)]
  symmetry q := by
    simp only [dab,Pi.add_apply,pip,star_add,apply_ite star,star_zero,star_star]
    simp only [mate_swap q p,mate_swap q (mate p),mate_mate,add_comm]

lemma RealGrid.decompose {Y : Grid L} (h : RealGrid Y) :
    ∑ p ∈ h.finite.toFinset, dab p ((2:ℂ)⁻¹ • Y p) = Y := by
  funext q
  have main (r) :
      (∑ p ∈ h.finite.toFinset, pip p ((2:ℂ)⁻¹ • Y p) r) = (2:ℂ)⁻¹ • Y r := by
    simp [pip]; intro he; rw [he,smul_zero]
  have e p : pip (mate p) (star ((2:ℂ)⁻¹ • Y p)) q =
      star (pip p ((2:ℂ)⁻¹ • Y p) (mate q)) := by
    simp only [pip, mate_swap q p,apply_ite star,star_zero]
  simp only [Finset.sum_apply,dab,Pi.add_apply,Finset.sum_add_distrib,e,← star_sum,main]
  rw [star_smul,h.symmetry,star_star, ←add_smul]
  norm_num

lemma TileSet.real {Y : Tiles L} (h : TileSet Y) :
    ∃ Z : Grid L, RealGrid Z ∧ Y = unroll Z := by
  choose Z hf he using fun p : Spot L => p.1.slot_ex (h.slot p)
  refine ⟨Z,⟨?_,hf,?_⟩,(funext he).symm⟩
  · exact h.finite.subset fun p hp e =>
      hp (DFunLike.coe_injective ((he p).trans e))
  · rintro ⟨i,t⟩
    apply DFunLike.coe_injective
    rw [Reading.coe_star,he,he]
    exact h.reflect ((i.partner _).mpr rfl) t

lemma unroll_injective : Injective (unroll (L := L)) :=
  fun _ _ h => funext fun p => DFunLike.coe_injective (congrFun h p)

lemma unroll_mul (Y Z : Grid L) : unroll (Y*Z) = tileMul (unroll Y) (unroll Z) := rfl

namespace Corona

variable (s : Corona L) {Y Z : Grid L}

lemma atoms_grid (h : RealGrid Z) : Summable (s.atom Y Z) :=
  summable_of_hasFiniteSupport (h.finite.subset fun _ hp e => hp (by simp [atom,e]))

lemma scale_grid (h : RealGrid Z) : s.scale Z = ENNReal.ofReal (s.ratio Z Z) :=
  s.scale_eq (s.atoms_grid h)

end Corona

lemma RealGrid.mul {Y Z : Grid L} (h : RealGrid Y) (k : RealGrid Z) :
    RealGrid (Y*Z) where
  finite := h.finite.subset fun _ hp e => hp (by simp [e])
  facet p := by rw [Pi.mul_apply,Mode.facet_mul,h.facet,k.facet]
  symmetry p := by rw [Pi.mul_apply,Pi.mul_apply,h.symmetry,k.symmetry,Reading.conj_mul]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
