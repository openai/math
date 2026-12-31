module

public import OAI.NumberTheory.Langlands.LField.Basic
public import OAI.NumberTheory.Langlands.OpenNumberField
public import OAI.NumberTheory.Langlands.ClosureHom.Factor

/-!
# Closure maps and located fields

A located field `F` has its canonical closure map `F.base` over ℚ and therefore a
canonical subgroup `F.U` of the absolute Galois group of ℚ. Order on located fields
is exactly reverse order on these subgroups. See `LFieldGroup` for surjectivity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LField

/-- Structure map. -/
def base (F : LField) : ClosureHom ℚ F :=
  ClosureHom.ofEmb (algebraMap ℚ F) F.emb F.emb.toRatAlgHom.commutes

@[simp] lemma base_base (F : LField) : F.base.base = algebraMap ℚ F := rfl

@[simp] lemma base_emb (F : LField) (h : F.base.base.Finite) : F.base.emb h = F.emb :=
  ClosureHom.ofEmb_emb ..

/-- Open subgroup fixing the located field. -/
def U (F : LField) : OpenSubgroup (AbsGal ℚ) := F.base.openRange F.base.finite

lemma range_base (F : LField) : F.base.range = F.U := rfl

lemma mem_U {F : LField} {σ : AbsGal ℚ} :
    σ ∈ F.U ↔ ∀ x : F, σ (F.emb x) = F.emb x := by
  change σ ∈ F.base.range ↔ _
  simpa only [base_emb] using F.base.mem_range_iff F.base.finite (σ := σ)

variable {K M : Type} [Field K] [Field M] [NumberField K] [NumberField M]
variable {F E : LField}

/-- Located field associated to a number field with chosen closure map over ℚ. -/
def of (ι : ClosureHom ℚ K) : LField := ofEmb (ι.emb ι.finite)

@[simp] lemma of_base (F : LField) : of F.base = F := by
  rw [of, base_emb, ofEmb_emb]

def ofEquiv (ι : ClosureHom ℚ K) : K ≃+* of ι := ofEmbEquiv _

@[simp] lemma emb_ofEquiv (ι : ClosureHom ℚ K) (x) :
    (of ι).emb (ofEquiv ι x) = ι.emb ι.finite x :=
  emb_ofEmbEquiv _ _

lemma of_le_of (ι : ClosureHom ℚ K) (κ : ClosureHom ℚ M) :
    of ι ≤ of κ ↔ κ.range ≤ ι.range := by
  constructor
  · intro h σ hσ
    rw [κ.mem_range_iff κ.finite] at hσ
    rw [ι.mem_range_iff ι.finite]
    intro x
    have hx : ι.emb ι.finite x ∈ (of ι).subfield := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ := mem_subfield_ofEmb.mp (subfield_le.mpr h hx)
    rw [← hy]
    exact hσ y
  · intro h
    obtain ⟨a, ha⟩ := ι.exists_factor ι.finite κ h
    apply subfield_le.mp
    intro x hx
    obtain ⟨x, rfl⟩ := mem_subfield_ofEmb.mp hx
    exact ⟨_, ι.emb_of_comp ι.finite κ κ.finite a ha x⟩

@[simp] lemma U_le : F.U ≤ E.U ↔ E ≤ F := by
  change F.base.range ≤ E.base.range ↔ _
  simpa only [of_base] using (of_le_of E.base F.base).symm

lemma U_injective : Function.Injective U :=
  fun _ _ h => le_antisymm (U_le.mp h.ge) (U_le.mp h.le)

@[simp] lemma U_of (ι : ClosureHom ℚ K) : (of ι).U = ι.openRange ι.finite := by
  exact le_antisymm ((of_le_of ι (of ι).base).mp (of_base _).ge)
    ((of_le_of (of ι).base ι).mp (of_base _).le)

/-- Inclusion, with its canonical extension to closures. -/
def inclClosure (h : F ≤ E) : ClosureHom F E where
  base := incl h
  bar := E.base.bar.comp (F.base.barEquiv F.base.finite).symm.toRingHom
  commutes x := by
    change E.base.bar (F.base.emb F.base.finite x) = _
    rw [base_emb, ← emb_incl h, ← E.base_emb E.base.finite, E.base.bar_emb]

@[simp] lemma inclClosure_base (h : F ≤ E) : (inclClosure h).base = incl h := rfl

@[simp] lemma inclClosure_comp_base (h : F ≤ E) : (inclClosure h).comp F.base = E.base := by
  ext x
  change E.base.bar ((F.base.barEquiv F.base.finite).symm (F.base.bar x)) = _
  rw [F.base.barEquiv_symm_bar]

@[simp] lemma inclClosure_refl (h : F ≤ F) : inclClosure h = ClosureHom.id F :=
  F.base.comp_right_cancel F.base.finite (inclClosure_comp_base _)

lemma inclClosure_comp {D : LField} (h : F ≤ E) (h' : E ≤ D) :
    (inclClosure h').comp (inclClosure h) = inclClosure (h.trans h') := by
  apply F.base.comp_right_cancel F.base.finite
  rw [ClosureHom.comp_assoc]
  simp

/-- The compatible embedding into a containing located field. -/
def map {ι : ClosureHom ℚ K} (h : of ι ≤ F) : ClosureHom K F :=
  ι.factor ι.finite F.base ((of_le_of _ _).mp (h.trans (of_base _).ge))

@[simp] lemma map_comp {ι : ClosureHom ℚ K} (h : of ι ≤ F) :
    (map h).comp ι = F.base :=
  ι.factor_comp _ _ _

@[simp] lemma emb_map {ι : ClosureHom ℚ K} (h : of ι ≤ F) (x) :
    F.emb ((map h).base x) = ι.emb ι.finite x := by
  rw [← F.base_emb F.base.finite]
  exact ι.emb_of_comp _ _ _ _ (map_comp h) x

lemma map_le {ι : ClosureHom ℚ K} (h : of ι ≤ F) (h' : F ≤ E) :
    map (h.trans h') = (inclClosure h').comp (map h) :=
  ι.comp_right_cancel ι.finite (by rw [ClosureHom.comp_assoc]; simp)

end OAI.NumberTheory.Langlands.LField
