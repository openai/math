module

public import OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom
public import OAI.NumberTheory.Transcendence.Geo.Topos.SkySplit

/-!
# Acyclicity and column exactness

Bridge between `AbSh.AcyclicOn` and `ExactOn`, and immediate consequences.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Function

variable {S : Site} {T : Site}

namespace CxSh.AsSingle
variable {X : CxSh S} {m i : ℤ} {A : AbSh S}
variable (a : X.AsSingle m A)

lemma bdry_iff (U : Sh S) (n : ℕ) (h : ((n+1 : ℕ) : ℤ) + m = i)
    (x : (X.cochains U).E i) :
    (X.cochains U).Bdry x ↔ ∃ y, A.δ U n y = a.col U (n+1) h x := by
  have g : (n : ℤ) + m + 1 = i := by omega
  rw [Cx.bdry_iff g]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_, (a.col_d n rfl g y).symm⟩
  · rintro ⟨y,e⟩
    obtain ⟨y,rfl⟩ := (a.col U n rfl).surjective y
    exact ⟨y,(a.col U (n+1) h).injective ((a.col_d n rfl g y).trans e)⟩

include a in
lemma vanishes_iff (U : Sh S) (n : ℕ) (h : ((n+1 : ℕ) : ℤ) + m = i) :
    Subsingleton ((X.cochains U).H i) ↔ Exact (A.δ U n) (A.δ U (n+1)) := by
  rw [Cx.exact_iff]
  constructor
  · intro hvan y
    constructor
    · obtain ⟨x,rfl⟩ := (a.col U (n+1) h).surjective y
      exact fun hx => (a.bdry_iff U n h x).mp (hvan x ((a.cycle_iff _ h x).mpr hx))
    · rintro ⟨z,rfl⟩
      exact A.δ_δ ..
  · exact fun he x hx => (a.bdry_iff U n h x).mpr ((he _).mp ((a.cycle_iff _ h x).mp hx))

end CxSh.AsSingle
namespace AbSh

lemma acyclicOn_iff_exactOn (A : AbSh S) (U : Sh S) :
    A.AcyclicOn U ↔ A.ExactOn U := by
  constructor
  · intro ha n
    exact ((A.asSingle 0).vanishes_iff U n (add_zero _)).mp (ha _ (by omega))
  · intro he i hi
    exact ((A.asSingle 0).vanishes_iff U (i.toNat-1) (i := i) (by omega)).mpr (he _)

variable {A : AbSh S} {U : Sh S}

lemma AcyclicOn.exactOn (h : A.AcyclicOn U) : A.ExactOn U :=
  (acyclicOn_iff_exactOn A U).mp h

lemma ExactOn.acyclicOn (h : A.ExactOn U) : A.AcyclicOn U :=
  (acyclicOn_iff_exactOn A U).mpr h

lemma SkySplit.acyclicOn (h : A.SkySplit) (U : Sh S) : A.AcyclicOn U :=
  (h.exactOn U).acyclicOn

lemma SkySplit.acyclic (h : A.SkySplit) : A.Acyclic :=
  h.acyclicOn _

end AbSh

lemma CxSh.intoCochains_qiso_of_acyclicOn (A : CxSh S) (hb : A.BoundedBelow)
    (U : Sh S) (h : ∀ i, (A.term i).AcyclicOn U) :
    (A.intoCochains U).Qiso :=
  A.intoCochains_qiso hb U (fun i => (h i).exactOn)

lemma CxSh.intoRsections_qiso_of_acyclic (A : CxSh S) (hb : A.BoundedBelow)
    (h : ∀ i, (A.term i).Acyclic) :
    A.intoRsections.Qiso :=
  A.intoCochains_qiso_of_acyclicOn hb _ h

lemma Geom.pushToR_qiso_of_acyclicOn (f : Geom S T) {A : CxSh S} (hb : A.BoundedBelow)
    (h : ∀ U i, (A.term i).AcyclicOn (f.overSh U)) :
    (f.pushToR A).Qiso :=
  f.pushToR_qiso_of_exactOn hb (fun U i => (h U i).exactOn)

end OAI.NumberTheory.Transcendence
