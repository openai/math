module

public import OAI.NumberTheory.Langlands.Law.Basic
import OAI.NumberTheory.Langlands.AcBasic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Operations on tests

The `Fmt` API transports each slot separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac

variable {A B C D E : Ac.{0}}
variable {ι κ : Type}

namespace Fmt

/-- Intertwining of two tuples by maps on source and target. -/
def Intertwine (p q : Fmt C ι) (s : Mor p.src q.src) (t : Mor p.tgt q.tgt) : Prop :=
  ∀ i, p.arr i ≫ₐ t = s ≫ₐ q.arr i

structure Iso (p q : Fmt C ι) where
  src : IsoA p.src q.src
  tgt : IsoA p.tgt q.tgt
  intertwine : Intertwine p q src.hom tgt.hom

namespace Intertwine

variable {p q r : Fmt C ι}

theorem refl (p : Fmt C ι) : Intertwine p p (aid _) (aid _) := by intro; simp

theorem trans {s t s' t'} (h : Intertwine p q s t) (h' : Intertwine q r s' t') :
    Intertwine p r (s ≫ₐ s') (t ≫ₐ t') := by
  intro i
  rw [← Mor.seq_assoc, h i, Mor.seq_assoc, h' i, Mor.seq_assoc]

theorem symm {s : IsoA p.src q.src} {t : IsoA p.tgt q.tgt}
    (h : Intertwine p q s.hom t.hom) : Intertwine q p s.inv t.inv := by
  intro i
  rw [← s.hom_seq_eq_iff, ← Mor.seq_assoc, ← h i]
  simp

theorem map {s t} (h : Intertwine p q s t) (F : AF C D) :
    Intertwine (p.map F) (q.map F) (F.map s) (F.map t) := by
  intro i
  simpa only [AF.map_seq] using! congrArg F.map (h i)

end Intertwine

namespace Iso

variable {p q r : Fmt C ι}

def refl (p : Fmt C ι) : Iso p p :=
  ⟨.refl _, .refl _, .refl _⟩

def trans (e : Iso p q) (e' : Iso q r) : Iso p r :=
  ⟨e.src.trans e'.src, e.tgt.trans e'.tgt, e.intertwine.trans e'.intertwine⟩

def symm (e : Iso p q) : Iso q p :=
  ⟨e.src.symm, e.tgt.symm, e.intertwine.symm⟩

def map (e : Iso p q) (F : AF C D) : Iso (p.map F) (q.map F) :=
  ⟨F.iso e.src, F.iso e.tgt, e.intertwine.map F⟩

def ofAI (p : Fmt C ι) {F G : AF C D} (e : AI F G) : Iso (p.map F) (p.map G) :=
  ⟨e.app _, e.app _, fun _ => e.natural _⟩

end Iso

variable [Fintype ι]

theorem pair_one (H : BiAF C A B) {X Y : C} {a b : A} (f : Mor X Y) (g : Mor a b) :
    pair H (one f) (one g) = H.map f g := by
  change (∑ _ : Fin 1, H.map f g) = H.map f g
  simp
  exact one_nsmul _

theorem map_pair (F : AF B D) (H : BiAF C A B) (p : Fmt C ι) (q : Fmt A ι) :
    F.map (pair H p q) = pair (H.post F) p q :=
  map_sum (F.mapHom _ _) _ _


/-- A sum of commuting squares is commuting. -/
private theorem sq_sum {X Y X' Y' : C} {f : ι → Mor X Y} {g : ι → Mor X' Y'}
    {s : Mor X X'} {t : Mor Y Y'} (h : ∀ i, f i ≫ₐ t = s ≫ₐ g i) :
    (∑ i, f i) ≫ₐ t = s ≫ₐ ∑ i, g i := by
  change t.postHom (∑ i, f i) = s.preHom (∑ i, g i)
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => h i

theorem Intertwine.pair (H : BiAF C A B) {p p' : Fmt C ι} {q q' : Fmt A ι} {s t s' t'}
    (hp : Intertwine p p' s t) (hq : Intertwine q q' s' t') :
    Fmt.pair H p q ≫ₐ H.map t t' = H.map s s' ≫ₐ Fmt.pair H p' q' :=
  sq_sum fun i => by rw [← H.map_seq, hp i, hq i, H.map_seq]

theorem pair_iso (H : BiAF C A B) {p p' : Fmt C ι} {q q' : Fmt A ι}
    (e : Iso p p') (d : Iso q q') :
    pair H p q ≫ₐ (H.iso e.tgt d.tgt).hom =
      (H.iso e.src d.src).hom ≫ₐ pair H p' q' :=
  e.intertwine.pair H d.intertwine


theorem pair_nat {H K : BiAF C A B} (t : BiAT H K) (p : Fmt C ι) (q : Fmt A ι) :
    pair H p q ≫ₐ t.app _ _ = t.app _ _ ≫ₐ pair K p q :=
  sq_sum fun _ => t.natural _ _

theorem pair_biAI {H K : BiAF C A B} (e : BiAI H K) (p : Fmt C ι) (q : Fmt A ι) :
    pair H p q ≫ₐ (e.app _ _).hom = (e.app _ _).hom ≫ₐ pair K p q :=
  sq_sum fun _ => e.natural _ _

theorem pair_reindex [Fintype κ] (H : BiAF C A B) (p : Fmt C ι) (q : Fmt A ι)
    (e : κ ≃ ι) :
    pair H (p.reindex e) (q.reindex e) = pair H p q :=
  e.sum_comp (fun i => H.map (p.arr i) (q.arr i))

end Fmt

theorem Test.pair_one (H : BiAF C A B) {X Y : C} {a b : A}
    (f : Mor X Y) (g : Mor a b) :
    (Test.one f g).pair H = H.map f g :=
  Fmt.pair_one H f g

end OAI.NumberTheory.Langlands.Law

