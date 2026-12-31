module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sample
public import OAI.NumberTheory.Langlands.SplitFinite
import Mathlib.Algebra.Group.Pi.Units

/-! Assembly of frames on finite decompositions. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open scoped Ac Space
set_option autoImplicit false

namespace ArrayMerge

variable {n Λ : Type} [Fintype Λ]

section
variable [Phases] [Division] [TorsionData]

variable {R S : Type} [Ring R] [Ring S] [Algebra K0 R] [Algebra K0 S]

lemma map (g : R →ₐ[K0] S) {F : (n → ℤ) → P → R} (h : Coordinates F) :
    Coordinates (fun p x => g (F p x)) where
  commute hp hq x y := (h.commute hp hq x y).map _
  pair hp := {
    commute := fun x y => (h.commute hp hp x y).map _
    deck := by intros; rw [(h.pair hp).deck, map_smul]; assumption
    relation := fun u L => by
      simpa using (h.pair hp).relation u (L.comp g.toLinearMap)
  }
  norm hp := by rw [h.norm hp,map_one]
  neg hp x := by rw [h.neg hp]
  add hp hq hn a b x y z := by
    simpa only [map_smul,map_mul,fayDiff,map_sub] using
      congrArg g (h.add hp hq hn a b x y z)

variable {T : Λ → Type} [∀ i, Ring (T i)] [∀ i, Algebra K0 (T i)]


lemma tuple {F : (i : Λ) → (n → ℤ) → P → T i} (h : ∀ i, Coordinates (F i)) :
    Coordinates (fun p x i => F i p x) where
  commute hp hq x y := funext fun i => (h i).commute hp hq x y
  pair {p} hp := {
    commute := fun x y => funext fun i => (h i).commute hp hp x y
    deck := fun x _ hl => funext fun i => ((h i).pair hp).deck x hl
    relation := fun u L => by
      classical
      convert (code 2 (-u)).sum_mem (t:=Finset.univ) (fun i _ =>
        ((h i).pair hp).relation u (L.comp (LinearMap.single K0 T i))) using 1
      funext x
      simp only [Finset.sum_apply, LinearMap.comp_apply, ← map_sum]
      exact congrArg L (Finset.univ_sum_single _).symm
  }
  norm hp := funext fun i => (h i).norm hp
  neg hp x := funext fun i => (h i).neg hp x
  add hp hq hn a b x y z := funext fun i => (h i).add hp hq hn a b x y z

end

variable {C : Ac.{0}} [Abel C] {X : C} (S : Split X Λ)

lemma ext {Y : C} {f g : Mor X Y}
    (h : ∀ l, (S.block l).incl ≫ₐ f = (S.block l).incl ≫ₐ g) : f = g := by
  apply S.ext_mor_block
  intro l x hx
  obtain ⟨x,rfl⟩ := Sb.mem_iff.mp hx
  rw [←Mor.seq_apply, h,Mor.seq_apply]

abbrev Ends := ∀ l, Mor (S.block l).obj (S.block l).obj


lemma glue (y : Ends S) :
    ∃ f, ∀ l, (S.block l).incl ≫ₐ f = y l ≫ₐ (S.block l).incl := by
  choose e he using fun l =>
    (S.block l).incl_monic.exists_lift (S.proj {l}) (by rw [Sb.range_incl]; exact le_rfl)
  refine ⟨∑ l, e l ≫ₐ y l ≫ₐ (S.block l).incl, fun l => ?_⟩
  rw [Mor.seq_sum,Finset.sum_eq_single l]
  · have h : (S.block l).incl ≫ₐ e l = aid _ := by
      apply (S.block l).incl_monic.cancel.mp
      rw [Mor.seq_assoc,he,Mor.aid_seq]
      exact Mor.ext fun x => (Mor.seq_apply ..).trans
        (S.proj_of_block (Set.mem_singleton l) (Sb.mem_iff.mpr ⟨x,rfl⟩))
    rw [←Mor.seq_assoc,h,Mor.aid_seq]
  · intro j _ h
    have d : (S.block l).incl ≫ₐ e j = 0 := by
      apply (S.block j).incl_monic.cancel.mp
      rw [Mor.seq_assoc,he,Mor.zero_seq]
      exact Mor.ext fun x => (Mor.seq_apply ..).trans
        ((S.proj_of_block_notMem (i:=l) h.symm (Sb.mem_iff.mpr ⟨x,rfl⟩)).trans
          (Mor.zero_apply ..).symm)
    rw [← Mor.seq_assoc,d,Mor.zero_seq]
  · simp

variable [Space C]
open Space

def diag : Ends S →ₐ[K0] Mor X X where
  toFun y := (glue S y).choose
  map_zero' := ext S (fun l => by rw [(glue S 0).choose_spec]; simp)
  map_one' := ext S (fun l => by
    rw [(glue S 1).choose_spec]
    exact (Mor.aid_seq ..).trans (Mor.seq_aid ..).symm)

  map_add' x y := ext S (fun l => by
    rw [(glue S _).choose_spec,Mor.seq_add,(glue S x).choose_spec,(glue S y).choose_spec,
      ←Mor.add_seq]
    rfl)
  map_mul' x y := ext S (fun l => by
    rw [(glue S _).choose_spec]
    change (y l ≫ₐ x l) ≫ₐ _ = _ ≫ₐ (glue S y).choose ≫ₐ _
    rw [←Mor.seq_assoc (S.block l).incl,(glue S y).choose_spec,
      Mor.seq_assoc,Mor.seq_assoc,(glue S x).choose_spec])
  commutes' a := ext S (fun l => by
    rw [(glue S _).choose_spec]
    exact Space.nat a _)


lemma frames [Phases] [Division] [TorsionData]
    (F : (l : Λ) → Marker.Frames n (S.block l).obj)
    (h : ∀ l, Coordinates (F l))
    (hi : ∀ l, ∀ p ≠ 0, ∀ t, (F l p t).IsIso)
    (hz : ∀ l t, F l 0 t = 0) :
    ∃ G : Marker.Frames n X, Coordinates G ∧
      (∀ p ≠ 0, ∀ t, (G p t).IsIso) ∧
      (∀ t, G 0 t = 0) ∧
      ∀ l p t, (S.block l).incl ≫ₐ G p t = F l p t ≫ₐ (S.block l).incl := by
  refine ⟨fun p t => diag S (fun l => F l p t),map _ (tuple h),?_,?_,
    fun l p t => (glue S (fun l => F l p t)).choose_spec _⟩
  · intro p hp t
    rw [←Mor.isUnit_iff]
    apply IsUnit.map
    exact Pi.isUnit_iff.mpr (fun l => (Mor.isUnit_iff _).mpr (hi l p hp t))
  · intro t
    dsimp only
    rw [show (fun l => F l 0 t) = 0 from funext (fun l => hz l t), map_zero]

end ArrayMerge

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
