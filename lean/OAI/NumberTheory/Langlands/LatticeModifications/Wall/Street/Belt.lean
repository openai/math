module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Param
public import OAI.NumberTheory.Langlands.AG.SpaceRed
public import OAI.NumberTheory.Langlands.AG.EStamp.StampOps
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Through
import OAI.NumberTheory.Langlands.AG.RedCore

/-!
# Vanishing pool
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

variable {A : R.Alg} {O : Layer S} {T : Trait S} {M : Model O T} {u : EStamp M.gd}

private lemma stamp_red {k : Type} [CommRing k] {X : Space k} {G : GD X}
    (s : EStamp G) {A : CommAlgCat.{0} k} [IsReduced A] (x : X A) :
    (X.red s.supp).mem x ↔ s.ideal.val x = ⊥ := by
  rw [mem_red_iff, EStamp.supp, QIdeal.good, compl_compl]
  simp only [QIdeal.mem_vanishing]
  refine ⟨fun h => bot_unique fun a ha => ?_, fun h p => h ▸ bot_le⟩
  have hn : IsNilpotent a := by
    rw [←mem_nilradical,PrimeSpectrum.nilradical_eq_iInf,Ideal.mem_iInf]
    exact fun p => h p ha
  exact hn.eq_zero

abbrev belt (M : Model O T) (u : EStamp M.gd) := (u.pull M.gdSp).supp

abbrev pool (M : Model O T) (u : EStamp M.gd) := M.special.space.red (belt M u)

abbrev includePool (M : Model O T) (u : EStamp M.gd) :=
  (pool M u).ι ≫ M.spIncl

lemma spIncl_inj {x y : M.special.space A}
    (h : M.spIncl.app x = M.spIncl.app y) : x = y :=
  Subtype.ext (Prod.ext h (Subtype.ext (x.prop.symm.trans
    ((congrArg (M.map.app) h).trans y.prop))))

lemma includePool_inj {x y : (pool M u).space A}
    (h : (includePool M u).app x = (includePool M u).app y) : x = y :=
  Subtype.ext (spIncl_inj h)

variable [PerfectRing A R.p]

lemma mem_pool (x : M.special.space A) :
    (pool M u).mem x ↔ u.ideal.val (M.spIncl.app x) = ⊥ := by
  have := isReduced_of_pfrob_bij R.p A
  exact stamp_red (u.pull M.gdSp) _

lemma pool_vanish (x : (pool M u).space A) :
    u.ideal.val ((includePool M u).app x) = ⊥ :=
  (mem_pool x.val).mp x.prop

lemma join_pool {k : ℕ} (cap : Clip.Cap M.param u k)
    (x : M.space A) (h : u.ideal.val x = ⊥) :
    ∃ y, (includePool M u).app y = x := by
  have := isReduced_of_pfrob_bij R.p A
  have hn : IsNilpotent (M.param.val x) := ⟨k, show _ ∈ (⊥ : Ideal A) from h ▸ cap x⟩
  have inj : Function.Injective (core.proj R.p A) :=
    ((forget (CommAlgCat R.k)).mapIso (asIso (core.proj R.p A))).toEquiv.injective
  have ht : O.t.app (M.map.app x) = (0 : R.Coord A) :=
    inj (hn.eq_zero.trans (map_zero (core.proj R.p A).hom).symm)
  let y : M.special.space A := ⟨(x, ⟨_,ht⟩), rfl⟩
  exact ⟨⟨y,(mem_pool _).mpr h⟩,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
