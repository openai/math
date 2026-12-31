module

public import OAI.NumberTheory.Langlands.Reel.ChorusHub
import OAI.NumberTheory.Langlands.FRepMatrix
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective

/-!
# Matrix colors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel

open ArithmeticGeometry.Langlands RepresentationTheory.Langlands
open _root_.Filter

variable [PeriodRings] {ℓ : ℕ} [Fact ℓ.Prime] {D : Hub}
    {ι : QpBar ℓ ≃+* ℂ} {j : Port D ι}


abbrev Band (D : Hub) (I : Type) [Fintype I] [DecidableEq I] :=
  MatRep (integers D.K) (AbsGal ℚ) I

def green (X : FRep (QpBar ℓ) (AbsGal ℚ)) : Prop := X.Geometric ∧ X.Effective

variable {I : Type} [Fintype I] [DecidableEq I]

def Green (j : Port D ι) (M : Band D I) : Prop := green (M.map j.int).rep

abbrev tint (D : Hub) (n : ℕ) := D.cyc.toMonoidHom ^ n

variable [GeoAPI] {X Y : FRep (QpBar ℓ) (AbsGal ℚ)}

lemma green.iso (g : green X) (i : X.Iso Y) : green Y :=
  ⟨i.geometric_iff.mp g.1, by unfold FRep.Effective; rw [← i.ht]; exact g.2⟩

lemma green.map (g : green X) (σ : Gp ℓ) : green (X.map σ.toRingHom) := by
  refine ⟨g.1.map _,fun τ t ht => g.2 τ t ?_⟩
  rwa [← g.1.ht_map σ τ, Subsingleton.elim (σ.toRingHom.comp τ) τ]


lemma green.pi {A : Type} [Finite A] {V : A → FRep (QpBar ℓ) (AbsGal ℚ)}
    (g : ∀ a, green (V a)) : green (FRep.pi V) := by
  let := Fintype.ofFinite A
  have h := fun a => (g a).1
  refine ⟨FRep.geometric_pi_iff.mpr h,fun τ t ht => ?_⟩
  rw [FRep.ht_pi h] at ht
  obtain ⟨a,_,ha⟩ := Multiset.mem_sum.mp ht
  exact (g a).2 τ t ha

lemma green.line (n : ℕ) : green (FRep.tateLine ℚ ℓ n) := by
  refine ⟨FRep.geometric_tateLine _,fun τ t ht => ?_⟩
  rw [FRep.ht_tateLine,Multiset.mem_singleton] at ht; omega

lemma green.tate (h : X.Geometric) : ∀ᶠ n : ℕ in atTop, green (X.tate n) := by
  let τ := algebraMap ℚ (QpBar ℓ)
  have t : ∀ᶠ n : ℕ in atTop, ∀ a ∈ X.ht τ, 0 ≤ a + n :=
    (eventually_all_finite (X.ht τ).finite_toSet).mpr fun a _ => by
      filter_upwards [eventually_ge_atTop a.natAbs] with n hn; omega
  filter_upwards [t] with n hn
  refine ⟨h.tate _,fun τ' i hi => ?_⟩
  rw [h.ht_tate, Subsingleton.elim τ' τ] at hi
  obtain ⟨a,m,rfl⟩ := Multiset.mem_map.mp hi
  exact hn a m

omit [PeriodRings] [GeoAPI] in
lemma tint_eq (j : Port D ι) (n : ℕ) :
    j.int.toMonoidHom.comp (tint D n) = cycloPow ℚ ℓ n := by
  obtain rfl := j.res
  let := resAlgebra D.K
  let σ := PEmbedding.algHomEquiv ⟨j.loc,j.isometry⟩
  ext g
  rw [cycloPowOver_apply',zpow_natCast]
  change j.int ((D.cyc g)^n) = _
  rw [map_pow]
  exact congrArg (· ^ n) (σ.commutes _)

variable {M : Band D I}

lemma Green.line (j : Port D ι) (n) : Green j (MatRep.line (tint D n)) := by
  rw [Green,MatRep.map_line,tint_eq]
  exact (green.line n).iso (MatRep.rep_line _).symm

lemma Green.pi {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {P : ∀ i, Band D (J i)} (g : ∀ i, Green j (P i)) :
    Green j (MatRep.pi P) := by
  rw [Green,MatRep.map_pi]
  exact (green.pi g).iso (MatRep.rep_pi _).symm

lemma Captured.dual (h : Captured j M) : Captured j M.dual := by
  rw [Captured, MatRep.map_dual]
  exact (MatRep.rep_dual _).geometric_iff.mpr (FRep.Geometric.dual h)

lemma Captured.twist (h : Captured j M) :
    ∀ᶠ n in atTop, Green j (M.twist (tint D n)) := by
  filter_upwards [green.tate h] with n g
  rw [Green,MatRep.map_twist,tint_eq]
  exact g.iso (MatRep.rep_twist _ _).symm

lemma Green.any (g : Green j M) (τ : D.K →+* QpBar ℓ) (i : Isometry τ) :
    green (M.map (τ.comp (integers D.K).toSubring.subtype)).rep := by
  obtain ⟨σ,e⟩ := PEmbedding.exists_map_eq ⟨j.loc,j.isometry⟩ ⟨τ,i⟩
  rw [← show σ.toRingHom.comp j.loc = τ from congrArg Subtype.val e, RingHom.comp_assoc]
  change green (M.map (σ.toRingHom.comp j.int)).rep
  rw [← MatRep.map_map]
  exact (green.map g σ).iso (FRep.map_ofMatrix_iso ..)

end OAI.NumberTheory.Langlands.Reel
