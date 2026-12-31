module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Zoom.Pool
public import OAI.NumberTheory.Langlands.RankHom

/-!
# Rank preservers in zoom
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

/-- A rank-preserving lattice embedding in probability units. -/
structure Beam (L M : Type)
    [Lattice L] [BoundedOrder L] [Ranked L] [Lattice M] [BoundedOrder M] [Ranked M]
    extends BoundedLatticeHom L M where
  rank' (x) : rk (toFun x) = rk x

namespace Beam

variable {L M : Type} [Lattice L] [BoundedOrder L] [Ranked L] [Lattice M] [BoundedOrder M] [Ranked M]

instance : FunLike (Beam L M) L M where
  coe f := f.toFun
  coe_injective := by
    rintro ⟨f,_⟩ ⟨g,_⟩ h
    cases DFunLike.coe_injective (show ⇑f = ⇑g from h)
    rfl

instance : BoundedLatticeHomClass (Beam L M) L M where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'

variable (f : Beam L M)

@[simp] lemma toBounded_apply (x) : f.toBoundedLatticeHom x = f x := rfl

@[simp] lemma rank (x) : rk (f x) = rk x := f.rank' x

@[simp] lemma gap_eq (x y) : gap (f x) (f y) = gap x y := by
  simp only [gap, ← map_inf, rank]

@[simp] lemma rdist_eq (x y) : rdist (f x) (f y) = rdist x y := by simp [rdist]

@[simp] lemma le {x y} : f x ≤ f y ↔ x ≤ y := by rw [← gap_eq_zero, gap_eq, gap_eq_zero]

lemma inj : Function.Injective f :=
  fun _ _ e => le_antisymm ((f.le).mp e.le) ((f.le).mp e.ge)

def hom : RankHom L M where
  toBoundedLatticeHom := f.toBoundedLatticeHom
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := (f.rank x).trans (one_mul _).symm

@[simp] lemma hom_scale : f.hom.scale = 1 := rfl
@[simp] lemma hom_apply (x) : f.hom x = f x := rfl

end Beam

namespace Zoom

variable (z : Zoom) {L M : ℕ → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  [∀ i, CompleteLattice (M i)] [∀ i, Ranked (M i)] (f : ∀ i, Beam (L i) (M i))

def beamFn : z.View L → z.View M :=
  Quotient.map (fun x i => f i (x i)) fun x y h => by
    change z.Null (fun i => rdist (f i (x i)) (f i (y i)))
    simp only [Beam.rdist_eq]
    exact h

def beam : BoundedLatticeHom (z.View L) (z.View M) where
  toFun := z.beamFn f
  map_sup' x y := Quotient.inductionOn₂ x y fun a b =>
    congrArg z.see (funext (fun i => map_sup (f i) (a i) (b i)))
  map_inf' x y := Quotient.inductionOn₂ x y fun a b =>
    congrArg z.see (funext (fun i => map_inf (f i) (a i) (b i)))
  map_top' := congrArg z.see (funext (fun i => map_top (f i)))
  map_bot' := congrArg z.see (funext (fun i => map_bot (f i)))

lemma beam_see (x) : z.beam f (z.see x) = z.see (fun i => f i (x i)) := rfl

lemma beam_le {x y} : z.beam f x ≤ z.beam f y ↔ x ≤ y := by
  obtain ⟨a,rfl⟩ := z.exists_rep x
  obtain ⟨b,rfl⟩ := z.exists_rep y
  simp only [beam_see, see_le, Beam.gap_eq]

lemma beam_inj : Function.Injective (z.beam f) :=
  fun _ _ e => le_antisymm ((z.beam_le f).mp e.le) ((z.beam_le f).mp e.ge)

variable {z} {u : z.View L} {v : z.View M}

@[simp] lemma weighs_beam {c} : Weighs (z.beam f u) c ↔ Weighs u c := by
  obtain ⟨x,rfl⟩ := z.exists_rep u
  simp only [beam_see, weighs_iff, Beam.rank]

lemma Modest.beam (h : Modest u) : Modest (z.beam f u) :=
  ((weighs_beam f).mpr h.mass).modest

variable [∀ i, CutOK (L i)] [∀ i, CutOK (M i)] [Modest u] [Modest v]

def shine (h : z.beam f u = v) : Beam (Set.Iic u) (Set.Iic v) where
  toFun x := ⟨z.beam f x.val, ((z.beam_le f).mpr x.2).trans_eq h⟩
  map_sup' _ _ := Subtype.ext (map_sup _ _ _)
  map_inf' _ _ := Subtype.ext (map_inf _ _ _)
  map_top' := Subtype.ext h
  map_bot' := Subtype.ext (map_bot _)
  rank' x := ((weighs_beam f).mpr (weighs_rk u x)).mass_eq

@[simp] lemma shine_val (h : z.beam f u = v) (x) :
    (shine f h x).val = z.beam f x.val := rfl

end Zoom

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
