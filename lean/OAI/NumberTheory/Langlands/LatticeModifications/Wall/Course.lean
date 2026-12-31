module

public import OAI.NumberTheory.Langlands.AG.Wet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Breeze.Draft
public import OAI.NumberTheory.Langlands.AG.EulerPositive

/-!
Wet course geometry
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
variable {X Y Z U V : Space k} {f : Y ⟶ X}

structure Course (α : Op f) (d : ℤ) : Prop where
  rep : PQPRep f
  cover : FpqcSurj f
  degree : α.HasDegree (-d)
  stays {U V : Space k} {u : U ⟶ X} {v : V ⟶ Y} {g : V ⟶ U}
    (s : IsPullback v g f u) (hx : Charted U) : Charted V
  gust {U V : Space k} {u : U ⟶ X} {v : V ⟶ Y} {g : V ⟶ U}
    (s : IsPullback v g f u) : Breeze g
  wet {U V : Space k} {u : U ⟶ X} {v : V ⟶ Y} {g : V ⟶ U}
    (s : IsPullback v g f u) (hx : PerfectQP U) : Wet (α.base s) d

namespace Course

open Langlands

variable {α : Op f} {d : ℤ} (c : Course α d)
include c

lemma base {u : U ⟶ X} {v : V ⟶ Y} {g : V ⟶ U} (s : IsPullback v g f u) :
    Course (α.base s) d where
  rep := c.rep.base s
  cover := c.cover.base s
  degree := c.degree.base _
  stays r := c.stays (r.paste_horiz s)
  gust r := c.gust (r.paste_horiz s)
  wet r h := by rw [Op.base_base]; exact c.wet _ h

lemma breeze : Breeze f := c.gust (.id_horiz _)
lemma surj : Function.Surjective (ptMap f) := c.cover.pt

lemma charted (hx : Charted X) : Charted Y := c.stays (.id_horiz _) hx
lemma irred [IrreducibleSpace X.Pt] : IrreducibleSpace Y.Pt := by
  have : Nonempty Y.Pt := (c.surj (Classical.ofNonempty)).nonempty
  exact IrreducibleSpace.mk (toPreirreducibleSpace := ⟨c.breeze.preimage PreirreducibleSpace.isPreirreducible_univ⟩) this

variable [ChartDimAPI k]

section
omit c [ChowBM k] [Biv (Space k)]
lemma iDim_eq (hx : Charted X) (hy : Charted Y) {j : Y ⟶ X} (hj : Etale j) (y : Y.Pt) :
    iDim (ptMap j y) = iDim y := iDim_eq_of_dimCl (hy.dimCl_etale hx hj y)

omit [ChartDimAPI k] in
lemma eq_atlas (hx : Charted X) (y : Y.Pt) :
    ∃ U, ∃ u : U ⟶ X, PQPChart u ∧ y ∈ Set.range (ptMap (pb.fst f u)) := by
  obtain ⟨U,u,p,q⟩ := hx.atlas
  refine ⟨_,_,p,?_⟩
  rw [(pb.isPullback f u).range_ptMap]
  exact q _

lemma dim_iff (hx : Charted X) (n : ℤ) : DimLE X n ↔ ∀ x : X.Pt, iDim x ≤ n := by
  obtain ⟨m,hm⟩ := hx.exists_dimLE
  refine ⟨fun h => h.iDim_le, fun h => dim_le_iff.mpr fun x => ?_⟩
  exact ((hm.hasDim_iff ..).mpr rfl).le.trans (dimBound_mono (h x))

end

lemma top_le (hx : Charted X) (y : Y.Pt) : iDim y ≤ iDim (ptMap f y) + d := by
  obtain ⟨U,u,p,v,rfl⟩ := eq_atlas (f:=f) hx y
  let r := pb.isPullback f u
  rw [iDim_eq (c.charted hx) (c.stays r p.charted) (p.base c.rep r).etale,← ptMap_comp,
    r.w, ptMap_comp, iDim_eq hx p.charted p.etale]
  exact (c.wet r p.domain).dim v

lemma top_lift (hx : Charted X) (x : X.Pt) :
    ∃ y, ptMap f y = x ∧ iDim y = iDim x + d := by
  obtain ⟨U,u,p,q⟩ := hx.atlas
  obtain ⟨z,rfl⟩ := q x
  let r := pb.isPullback f u
  obtain ⟨v,e⟩ := (c.base r).surj z
  obtain ⟨w,_,h,dw⟩ := (c.wet r p.domain).lift v e.ge
  refine ⟨ptMap (pb.fst ..) w,by rw [← ptMap_comp,r.w,ptMap_comp,h],?_⟩
  rw [iDim_eq (c.charted hx) (c.stays r p.charted) (p.base c.rep r).etale,dw,
    iDim_eq hx p.charted p.etale]

lemma dim (hx : Charted X) {n m : ℤ} (e : m = n+d) : DimLE Y m ↔ DimLE X n := by
  rw [dim_iff hx,dim_iff (c.charted hx)]

  constructor
  · intro h x
    obtain ⟨y,rfl,dy⟩ := c.top_lift hx x
    have := h y; omega
  · intro h y
    have := h (ptMap f y); have := c.top_le hx y; omega

lemma top_maps (hx : Charted X) {n m : ℤ} (hd : DimLE X n) (e : m = n+d)
    {y : Y.Pt} (dy : HasDim y m) : HasDim (ptMap f y) n := by
  rw [hd.hasDim_iff]
  have := hd.iDim_le (ptMap f y); have := c.top_le hx y; have := dy.iDim_eq; omega

lemma top_inj (hx : Charted X) {m : ℤ} (h : DimLE Y m)
    {y z : Y.Pt} (dy : HasDim y m) (dz : HasDim z m) (e : ptMap f y = ptMap f z) : y = z := by
  have := (c.charted hx).quasiSober
  have := (c.charted hx).t0
  have a : IsIrreducible (ptMap f ⁻¹' {ptMap f z}) := ⟨⟨z,rfl⟩,c.breeze.fiber _⟩
  let p := a.closure.genericPoint
  have q : AG.dim Y ≠ ⊤ := ne_top_of_le_ne_top (by
    cases m <;> simp [dimBound]
    exact (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)).ne) h
  have eq (x : Y.Pt) (d : HasDim x m) (f' : ptMap f x = ptMap f z) : p = x := by
    have l : p ≤ x := (a.closure.isGenericPoint_genericPoint isClosed_closure).specializes (subset_closure f')
    by_contra hn
    have := iDim_lt q (lt_of_le_of_ne l hn)
    rw [d.iDim_eq] at this
    exact this.not_ge (h.iDim_le p)
  exact (eq y dy e).symm.trans (eq z dz rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Course
