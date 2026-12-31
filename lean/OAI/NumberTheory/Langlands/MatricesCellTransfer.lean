module

public import OAI.NumberTheory.Langlands.MatricesCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Panorama
import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-! # Transferring cell generators through the approximation range -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op

variable {C : Type 1} [Category.{1} C] [Limits.HasPullbacks C] [BM C] [Biv C]
  {X Y : C} {I : Type} [Fintype I] {b : ℤ} {f : Y ⟶ X}

public lemma base_scale (hf : BRep f) {T U : C} {u : T ⟶ X} {v : U ⟶ Y}
    {p : U ⟶ T} (s : IsPullback v p f u) (r : A X) (a : Op f) :
    (scale r a).base s = scale (r.base (.id_vert u)) (a.base s) :=
  thenAs_base _ _ (.id _) hf (.id_vert _) s (Category.comp_id _) _

public lemma HasDegree.scaled {a : A X} {g : Op f} {i j n : ℤ}
    (ha : a.HasDegree i) (hg : g.HasDegree j) (hn : i+j = n) :
    (scale a g).HasDegree n := hn ▸ ha.thenAs hg _

def Generated (g : I → Op f) (d : I → ℤ) (n : ℤ) : Prop :=
  ∀ a : Op f, a.HasDegree n → ∃ c : I → A X,
    (∀ i, (c i).HasDegree (n-d i)) ∧ (∑ i, scale (c i) (g i)) = a

def RangeGen (b : ℤ) (I : Type) [Fintype I] (f : Y ⟶ X) (M : ℤ) : Prop :=
  ∃ (g : I → Op f) (d : I → ℤ), (∀ i, (g i).HasDegree (d i)) ∧
    (∀ i, d i ∈ Set.Icc (-b) 0) ∧ ∀ n ≤ M, Generated g d n


lemma RangeGen.full (hf : BRep f) (h : ∀ M, 0 ≤ M → RangeGen b I f M) :
    Generates b I f := by
  obtain ⟨g,d,hg,hd,lo⟩ := h 0 le_rfl
  refine ⟨g,d,hg,hd,fun a n ha => ?_⟩
  obtain ⟨t,e,ht,he,hi⟩ := h (max n 0) (le_max_right ..)
  obtain ⟨c,hc,rfl⟩ := hi n (le_max_left ..) a ha
  choose u hu eu using fun i => lo _ (he i).2 _ (ht i)
  refine ⟨fun j => ∑ i, c i * u i j, fun j => mem_graded.mp
    ((graded _ _).sum_mem (fun i _ => ?_)),?_⟩
  · rw [← scale_coh]
    exact mem_graded.mpr ((hc i).scaled (hu i j) (by omega))
  · simp only [map_sum, LinearMap.sum_apply, scale_mul hf]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← map_sum, eu]

omit [Limits.HasPullbacks C] in
lemma liftOne {T U : C} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}
    {s : IsPullback v p f u} {n} (hb : BijBase s {n}) {a : Op p}
    (ha : a.HasDegree n) : ∃ g : Op f, g.HasDegree n ∧ g.base s = a := by
  obtain ⟨g,hg,h⟩ := hb.2.2 (mem_piece_singleton.mpr ha)
  exact ⟨g,mem_piece_singleton.mp hg,h⟩

lemma rangeGen_of_base (hf : BRep f) {T U : C} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}
    (s : IsPullback v p f u) {M} (hm : 0 ≤ M) (hb : ∀ n ≤ M, BijBase s {n})
    (hr : ∀ n ≤ M+b, BijBase (.id_vert u) {n})
    (h : Generates b I p) : RangeGen b I f M := by
  obtain ⟨g,d,hg,hd,gen⟩ := h
  choose t ht et using fun i => liftOne (hb _ ((hd i).2.trans hm)) (hg i)
  refine ⟨t,d,ht,hd,fun n hn a ha => ?_⟩
  obtain ⟨c,hc,ec⟩ := gen _ n (ha.base s)
  choose r dr er using fun i => liftOne (hr (n-d i)
    (by have := (hd i).1; omega)) (hc i)
  refine ⟨r,dr,(hb n hn).2.1 (mem_piece_singleton.mpr (mem_graded.mp ((graded _ _).sum_mem
    (fun i _ => mem_graded.mpr ((dr i).scaled (ht i) (by omega)))))) (mem_piece_singleton.mpr ha) ?_⟩
  rw [map_sum]
  simp only [baseₗ_apply,base_scale hf,er,et,ec]

end OAI.NumberTheory.Langlands.AG.Op

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fix
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [Finite E]
  [BM (Space k)] [Biv (Space k)] [CellCount p k n E]
  [Panorama p k 1 (E × Fin n)] [Framing p k n E]


variable [Framing p k 1 (E × Fin n)]

public lemma theater_generated (u v : List (Step n E)) :
    Op.Generates (wordDim u + (wordDim v : ℤ)) (Matches u v) (theater p k u v) := by
  let b := wordDim u + (wordDim v : ℤ)
  have hf : Framed (theater p k u v) b := (Framing.pair u v).split
  refine Op.RangeGen.full hf.rep (fun M hm => ?_)
  obtain ⟨D,-,hi⟩ := Panorama.rich (p := p) (k := k) (n := 1) (E := E × Fin n) 1
    (by decide) (M+b+1)
  obtain ⟨t,h⟩ := Panorama.lift D
  obtain ⟨_,x,hx⟩ := Panorama.duality D
  have hw := Panorama.view D hi h
  have := D.qp
  obtain ⟨A,⟨e⟩⟩ := D.affine.perfection p
  have := (isPerfect_spec p A).mp ((OpenImm.of_isIso e.hom).isPerfect p)
  obtain ⟨_,_,hd⟩ := BHomotopy.iso e.hom
  have := hd.rep.source
  obtain ⟨_,_,q,s⟩ := obtain_pb (theater p k u v) t
  obtain ⟨_,_,_,r⟩ := obtain_pb q e.hom
  refine Op.rangeGen_of_base hf.rep (r.paste_horiz s) hm
    (fun _ hn => (Op.bijBase_of_iso r _).hcomp (Panorama.bij hw hf (by omega) s)) (fun _ hn =>
      (Op.bijBase_of_iso (.id_vert e.hom) _).hcomp (Panorama.bij hw Framing.unit
        (by omega) (.id_vert t))) ?_
  exact CellCount.generates (hx.strong hd.toStrong)
    ((r.paste_horiz s).paste_horiz (pb.isPullback ..))

end OAI.NumberTheory.Langlands.LatticeModifications.Fix
