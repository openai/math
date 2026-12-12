module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.CellCorrespondence
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.ResultBasic
public import OAI.NumberTheory.Transcendence.Groups.Affine.Locus
import OAI.NumberTheory.Transcendence.Groups.Affine.Independence

/-!
# Extracting the pure steps

Given compatible rational cell coordinates (even over ℂ), descent supplies the required
transcendence generators over the algebraic numbers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Cell

open Groups Set IntermediateField

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable {E F G : IntermediateField k K}

private def td (h : E ≤ F) : Cardinal := Algebra.trdeg E (extendScalars h)

private theorem field_trdeg (A B C : Type) [Field A] [Field B] [Field C]
    [Algebra A B] [Algebra B C] [Algebra A C]
    (h : ∀ x, algebraMap A C x = algebraMap B C (algebraMap A B x)) :
    Algebra.trdeg A B + Algebra.trdeg B C = Algebra.trdeg A C := by
  have : IsScalarTower A B C := .of_algebraMap_eq h
  exact trdeg_add_eq A B

private theorem td_add (h : E ≤ F) (h' : F ≤ G) :
    td h + td h' = td (h.trans h') := by
  let W := extendScalars h
  let V := extendScalars (h.trans h')
  let V' := extendScalars (show W ≤ V from h')
  exact field_trdeg E W V' (fun _ => rfl)

private theorem td_sup {s : Set K} (h : E ≤ F) (he : F = E ⊔ adjoin k s) :
    td h = Algebra.trdeg E (adjoin E s) := by
  have e : extendScalars h = adjoin E s :=
    restrictScalars_injective k <| by
      rwa [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup]
  rw [td, e]

end

variable {E F G : IntermediateField qbar ℂ}

theorem adjoin_le_iff_rat {ι : Type} {z : ι → ℂ} :
    adjoin qbar (range z) ≤ E ↔ IsRationalPoint E z := by
  rw [adjoin_le_iff, range_subset_iff, isRationalPoint_pi_iff]
  refine forall_congr' fun i => ?_
  rw [isRationalPoint_iff]
  exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, by rintro ⟨x, h⟩; rw [← h]; exact x.prop⟩

variable {X Y Z : Type} [Preaffine X] [Preaffine Y] [Preaffine Z]
    [HasSigma X] [HasSigma Y]

/-- A generic point with its field over qbar. -/
structure Generic (E : IntermediateField qbar ℂ) (s : Set X) (x : X)
    (F : IntermediateField qbar ℂ) : Prop where
  defn : DefinedOver qbar s
  mem : x ∈ s
  dense : s ⊆ zClosureOver E {x}
  rat : ∀ L : IntermediateField qbar ℂ, F ≤ L ↔ IsRationalPoint L x

variable {s : Set X} {t : Set Y} {x : X} {y : Y} {n : ℕ}

theorem generic_zero (E : IntermediateField qbar ℂ) :
    Generic E {0} (0 : ℂ) ⊥ :=
  ⟨fun _ _ z hz => by obtain rfl : z = 0 := hz; simp,
    mem_singleton _, subset_zClosureOver,
    fun _ => ⟨fun _ σ _ => map_zero σ, fun _ => bot_le⟩⟩

theorem Corr.rat_iff {r : Set (X × Y)} (h : Corr s t r) (hd : DefinedOver E r)
    (hp : (x, y) ∈ r) :
    IsRationalPoint E x ↔ IsRationalPoint E y :=
  forall₂_congr fun σ g => h.eq (hd σ g hp) hp

variable [Affine X] [RationalFrame X] [Affine Y] [RationalFrame Y]

private theorem Generic.td (g : Generic E s x F) :
    td (le_sup_left : E ≤ E ⊔ F) = zdim s := by
  obtain ⟨m, f, hf, hr⟩ := exists_zInducing_fin_rat (Affine.fg X)
  have hF : F = adjoin qbar (range (f x)) := by
    apply eq_of_forall_ge_iff
    intro L
    rw [g.rat, adjoin_le_iff_rat]
    refine forall₂_congr fun σ h => ?_
    rw [hr σ (Fixes.rat σ), hf.injective.eq_iff]
  have hd : zClosureOver E {x} = zClosure s :=
    Subset.antisymm (zClosureOver_minimal
      (singleton_subset_iff.mpr (subset_zClosure g.mem)) zClosed_zClosure
      (g.defn.mono E).zClosure)
      (zClosure_minimal g.dense zClosed_zClosureOver)
  rw [td_sup _ (congrArg (E ⊔ ·) hF),
    hf.trdeg_zClosureOver_singleton (hr.of_rat E), hd, zdim_zClosure]

private theorem step_of_zvar (g : Generic E s x F) (j : Generic E t y G)
    (hd : zdim s = zdim t + n) (z : Fin n → ℂ) (hz : F = G ⊔ adjoin qbar (range z)) :
    PureStep (E ⊔ G) (E ⊔ F) F n := by
  have he : E ⊔ F = E ⊔ G ⊔ adjoin qbar (range z) := by rw [hz, sup_assoc]
  refine ⟨z, ?_, he, fun i => ?_⟩
  · let L := E ⊔ G
    have hle : L ≤ E ⊔ F := he ▸ le_sup_left
    have e := td_add (le_sup_left : E ≤ E ⊔ G) hle
    rw [g.td, j.td, td_sup _ he] at e
    have ez := zInducing_id.trdeg_zClosureOver_singleton (K := L) equivariantOver_id z
    simp only [id_eq] at ez
    erw [ez] at e
    rw [hd, ← Nat.cast_add, Nat.cast_inj] at e
    rw [ai_iff_zClosureOver]
    exact zIrreducible_univ_pi_complex.eq_of_zdim_le zClosed_zClosureOver
      ⟨_, subset_zClosureOver (mem_singleton z)⟩ (subset_univ _)
      (by rw [zdim_Aff, Nat.add_left_cancel e])
  · rw [hz]
    exact (le_sup_right (a := G)) (subset_adjoin qbar _ (mem_range_self i))

theorem Generic.step (g : Generic E s x F) (jt : Piece t)
    {f : X → Y} (j : Generic E t (f x) G)
    (hf : Regular f) (he : EquivariantOver qbar f)
    {r : Set (X × Y × (Fin n → ℂ))}
    (h : Corr s (t ×ˢ Aff n) r) (hr : ∀ p ∈ r, f p.1 = p.2.1) :
    PureStep (E ⊔ G) (E ⊔ F) F n := by
  have hw : DefinedOver qbar {p : X × Y × (Fin n → ℂ) | f p.1 = p.2.1} :=
    fun σ h p hp => show f (twist σ p.1) = twist σ p.2.1 from
      (he σ h p.1).symm.trans (congrArg _ hp)
  obtain ⟨r', h', hd', hr'⟩ := h.descend g.defn (j.defn.prod definedOver_univ)
    (((hf.comp' regular_fst).zClosed_eq regular_snd.fst).zConstructible) hw
    (fun p hp => hr p hp)
  obtain ⟨⟨x, y, z⟩, hp, rfl⟩ := mem_dense (h'.con.image regular_fst)
    ((hd'.mono E).image (fun _ _ _ => rfl)) h'.subLeft h'.denseLeft (g.defn.mono E) g.mem g.dense
  obtain rfl : f x = y := hr' hp
  have heq := h'.zdim_eq
  rw [zdim_prod jt.nonempty univ_nonempty, zdim_Aff] at heq
  refine step_of_zvar g j heq z (eq_of_forall_ge_iff fun L => ?_)
  rw [sup_le_iff, g.rat, j.rat, adjoin_le_iff_rat]
  exact (h'.rat_iff (hd'.mono L) hp).trans isRationalPoint_prod_iff

theorem Generic.step_of_rational [Affine Z] (g : Generic E s x F) (jt : Piece t)
    {f : X → Y} (j : Generic E t (f x) G)
    (hf : Regular f) (he : EquivariantOver qbar f)
    {u : Set Z} (hu : Rational u) (hn : zdim u = n)
    {r : Set (X × Y × Z)}
    (h : Corr s (t ×ˢ u) r) (hr : ∀ p ∈ r, f p.1 = p.2.1) :
    PureStep (E ⊔ G) (E ⊔ F) F n := by
  subst n
  apply g.step jt j hf he (h.trans ((Corr.refl jt).prod hu.choose_spec))
  rintro ⟨x, q⟩ ⟨p, hp, ⟨⟨a, b⟩, ⟨⟨y, _, rfl⟩, _⟩, e⟩⟩
  obtain ⟨rfl, rfl⟩ : (y, b.1) = p ∧ (y, b.2) = q := Prod.mk.inj e
  exact hr _ hp

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Cell
