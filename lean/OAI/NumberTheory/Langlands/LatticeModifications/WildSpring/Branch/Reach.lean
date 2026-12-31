module

public import OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch
public import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-!
# Open where branch is usable
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch

open _root_.CategoryTheory AG Space Wall
open Polynomial

variable {G : Ground} {A B : G.Alg} (b : Branch G)

def drop (t : G.line A) : A := (core.proj G.p A).hom t

lemma drop_zero : drop (G:=G) (0 : G.Coord A) = 0 := map_zero _

lemma drop_map (φ : A ⟶ B) (t : G.line A) :
    drop (G.line.map φ t) = φ.hom (drop t) :=
  ConcreteCategory.congr_hom (core.map_proj G.p φ) t

lemma reduced_coord : IsReduced (G.Coord A) := by
  rw [isReduced_iff_pow_one_lt G.p G.prime.out.one_lt]
  intro x hx
  exact (pfrobEquiv _ G.p).injective (hx.trans (map_zero _).symm)

def run : G.line ⟶ G.line where
  app {A} t := aeval (A:=G.Coord A) t b.f
  naturality φ t := aeval_algHom_apply (A:=G.Coord _) (core.map G.p φ).hom t b.f

lemma drop_run (t : G.line A) : drop (b.run.app t) = aeval (drop t) b.f :=
  (aeval_algHom_apply (core.proj G.p A).hom _ _).symm

lemma f_eval {C : Type} [Semiring C] [Algebra G.k C] (t : C) :
    aeval t b.f = t ^ b.e.val * aeval t b.u := by rw [f,map_mul,map_pow,aeval_X]

lemma run_zero : b.run.app (0 : G.Coord A) = (0 : G.Coord A) := by
  change aeval (0 : G.Coord A) _ = 0
  rw [f_eval,zero_pow b.e.pos.ne',zero_mul]

lemma u_zero {C : Type} [Semiring C] [Algebra G.k C] : IsUnit (aeval (0 : C) b.u) := by
  rw [← coeff_zero_eq_aeval_zero',coeff_zero_eq_eval_zero]
  exact (isUnit_iff_ne_zero.mpr b.start).map _

lemma u_not_mem {p : PrimeSpectrum A} {t : A} (h : t ∈ p.asIdeal) :
    aeval t b.u ∉ p.asIdeal := by
  let φ := Ideal.Quotient.mkₐ G.k p.asIdeal
  intro hn
  have ht : φ t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
  have hu : φ (aeval t b.u) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hn
  rw [← aeval_algHom_apply,ht] at hu
  exact b.u_zero.ne_zero hu

def Clear (t : G.line A) := IsUnit (aeval (drop t) b.u)

lemma clear_zero : b.Clear (0 : G.Coord A) := by erw [Clear,drop_zero]; exact b.u_zero

lemma clear_local [IsLocalRing A] {t : G.line A} (h : ¬ IsUnit (drop t)) :
    b.Clear t :=
  not_not.mp fun hn => b.u_not_mem (p:=IsLocalRing.closedPoint A) h hn

variable {b} {t : G.line A}

lemma Clear.map (h : b.Clear t) (φ : A ⟶ B) : b.Clear (G.line.map φ t) := by
  rw [Clear,drop_map,aeval_algHom_apply]
  exact IsUnit.map φ.hom h

lemma Clear.up (h : b.Clear t) : IsUnit (aeval (A:=G.Coord A) t b.u) := by
  apply core.isUnit_of_proj G.p
  exact aeval_algHom_apply (core.proj G.p A).hom _ b.u ▸ h

lemma Clear.run (h : b.Clear t) (hz : b.run.app t = (0 : G.Coord A)) :
    t = (0 : G.Coord A) := by
  change aeval (A:=G.Coord A) t _ = 0 at hz
  erw [f_eval,h.up.mul_left_eq_zero] at hz
  exact reduced_coord.1 _ ⟨_,hz⟩

lemma Clear.away (h : b.Clear t) (ht : IsUnit (drop t)) : IsUnit (drop (b.run.app t)) := by
  rw [drop_run,f_eval]
  exact (ht.pow _).mul h

variable (b) {X : Space G.k} (s : X ⟶ G.line)

def reach : Subsp X where
  mem x := b.Clear (s.app x)
  map φ x h := by rw [s.naturality]; exact h.map φ

abbrev Reach := (b.reach s).space
def enter : b.Reach s ⟶ X := (b.reach s).ι

lemma clear (x : b.Reach s A) : b.Clear (s.app x.val) := x.2

private def patch : Set X.Pt :=
  Pt.lift (fun x p => aeval (drop (s.app x)) b.u ∉ p.asIdeal) (by
    intro A B φ x p
    rw [s.naturality,drop_map,aeval_algHom_apply]; rfl)

lemma open_enter : OpenImm (b.enter s) := by
  unfold enter
  refine OpenImm.of_open _ (U:=b.patch s) ?_ ?_
  · intro A x
    exact (PrimeSpectrum.basicOpen (aeval (drop (s.app x)) b.u)).isOpen
  · intro A x
    refine ⟨?_, fun h => ⟨⟨x, isUnit_iff_primes.mpr h⟩,rfl⟩⟩
    rintro ⟨y,rfl⟩
    exact isUnit_iff_primes.mp (b.clear s y)

end OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch
