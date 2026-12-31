module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Rally
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Metal
import OAI.NumberTheory.Langlands.BUP.UltraHom
import OAI.NumberTheory.Langlands.DSeries.DSeriesBasic
import OAI.NumberTheory.Langlands.Price.RCost
import OAI.NumberTheory.Langlands.Price.Display

/-!
# A Rally of bounded-ultraproduct type

First we display the actual coefficients M into an intermediate Metal N;
then we make the BUP of N over the years.

Instead of a heart as positive part (phases in a nonclosed interval),
we pass just phase zero through the coefficient changes. This is the
appropriate positive part for integral Metals.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees

open _root_.CategoryTheory Limits DG

open Filter Topology

namespace Loop

variable {T : Type} {U : UFrame T} {M N : Metal}

def ZeroPhase (M : Metal) (X : M.C.Obj) : Prop :=
  M.price.Ge 0 X ∧ M.price.Low 0 X

@[instance_reducible]
def turf (M : Metal) : Turf where
  D := M.C
  ok := ZeroPhase M

lemma ZeroPhase.iso {X Y : M.C.Obj} (h : ZeroPhase M X) (e : X ≅ Y) : ZeroPhase M Y :=
  ⟨fun _ a => M.price.high_iso (h.1 a) e, M.price.low_iso h.2 e⟩

lemma turf_sound (M : Metal) : (turf M).Sound := by
  intro X Y hx hy
  refine M.C.noNeg_shift.mpr fun n hn => ?_
  have shift := TriCat.shift_ind (p := fun i =>
    M.price.Low i (M.C.triCat.shift Y i)) (by simpa using hy.2)
    (fun i => by
      rw [Int.cast_add, Int.cast_one]
      exact (M.price.low_susp (M.C.triCat.susp_shift Y i)).symm) n
  have o := M.price.orth (hx.1 (by exact_mod_cast hn)) shift
  exact ⟨fun f g => (o f).trans (o g).symm⟩


lemma cooks_display {F : Enh M.C N.C} (h : M.price.Display N.price F.h) :
    Cooks (a := turf M) (b := turf N) F :=
  fun _ p => ⟨h.ge_iff.mpr p.1, h.low_iff.mpr p.2⟩

variable {K : BUP U (fun _ => N.C)}
  (k : K.MatchesNow (fun _ => N.price))

@[instance_reducible]
def apex (k : K.MatchesNow (fun _ => N.price)) : Metal where
  C := K.cat
  price := K.nowPrice (fun _ => N.price) k.priced

variable [BUP.Law] [U.CI]

lemma ranks (y : K.pre.Obj) (p : ℝ) :
    Tendsto (fun t => N.price.r p (y.1 t)) U.f (𝓝 ((apex k).price.r p (K.ob y))) := by
  change Tendsto _ _ (𝓝 ((K.price _ k.priced).r p (K.ob y)))
  rw [k.r]
  exact (k.bulk.mp y.2).tendsto_r _

lemma apex_zero (y : K.pre.Obj) (h : ∀ t, ZeroPhase N (y.1 t)) :
    ZeroPhase (apex k) (K.ob y) := by
  have z (p : ℝ) (e : ∀ t, N.price.r p (y.1 t) = 0) :
      (apex k).price.r p (K.ob y) = 0 :=
    tendsto_nhds_unique (ranks k y p) (by simp [e])
  constructor
  · exact (apex k).price.ge_iff_r.mpr fun _ hp =>
      z _ fun t => N.price.ge_iff_r.mp (h t).1 _ hp
  · exact (apex k).price.low_iff_r.mpr fun _ hp =>
      z _ fun t => N.price.low_iff_r.mp (h t).2 _ hp

@[instance_reducible]
def pre (k : K.MatchesNow (fun _ => N.price)) : Turf where
  D := K.pre
  stable := k.valid.pre_stable
  ok y := ∀ t, ZeroPhase N (y.1 t)

lemma pre_sound : (pre k).Sound := by
  have := k.valid.pre_stable
  intro X Y hx hy
  refine K.pre.noNeg_shift.mpr fun n hn => ⟨fun f g => ?_⟩
  apply K.pre_hom_ext
  intro t
  obtain ⟨i⟩ := TriCat.Exact.shift (K.eval t).exact Y n
  apply (cancel_mono i.hom).mp
  exact (N.C.noNeg_shift.mp (turf_sound N _ _ (hx t) (hy t)) n hn).allEq _ _

/-- Display and then take the BUP over years. -/
@[instance_reducible]
def rally (k : K.MatchesNow (fun _ => N.price)) (F : Enh M.C N.C) :
    Rally (turf M) (turf (apex k)) where
  part := turf N
  pre := pre k
  I := T
  route := ↑U.f
  stair := F
  spot t := (K.eval t).enh
  top := K.q

lemma sound {F : Enh M.C N.C} (h : M.price.Display N.price F.h) :
    (rally k F).Sound where
  src_pos := turf_sound _
  dst_pos := turf_sound _
  part_pos := turf_sound _
  pre_pos := pre_sound k
  stair := cooks_display h
  spot t _ y := y t
  top y := apex_zero k y
  ne := by
    change (U.f : Filter T).NeBot
    infer_instance
  test hc := (IsZero.iff_id_eq_zero _).mpr (K.pre_hom_ext (fun t => (hc t).eq_of_src _ _))
  toll := by
    refine ⟨N.price, fun X Y z b => ?_⟩
    refine h.isZero_iff.mp (N.price.isZero_iff_r.mpr fun p => ?_)
    change IsZero (K.ob Y) at z
    have m := ranks k Y p
    rw [(apex k).price.isZero_iff_r.mp z] at m
    exact le_antisymm (ge_of_tendsto' m (fun t => b t p)) (N.price.r_nonneg _ _)


end Loop
end OAI.NumberTheory.Langlands.LatticeModifications.Rees
