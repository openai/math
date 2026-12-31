module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Basket.AtBase
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed
import OAI.NumberTheory.Langlands.AG.Cup.Factor
import OAI.NumberTheory.Langlands.AG.Cup.Slim
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.Separated

/-! # Stocking a shelf -/

public noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Basket

open Langlands
open Wall Langlands.AG Space Cup GD

variable {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O}
variable {m : ℤ} {f : M.space ⟶ O.space} {s : Stroke M.gd}

/-- Screen and coordinate geometry. -/
structure Yard (O : Layer S) : Prop where
  valid : O.Valid
  charted : Charted O.sp
  airy : O.spAct.gd.Airy
  atlas : PerfectQP (S.atlas O.level)
  line : PerfectQP R.line
  meadow (ι : Type) [Finite ι] : PerfectQP (R.meadow ι)

lemma residue (O : Layer S) :
    IsPullback O.spIncl (toPt _) O.t R.origin :=
  isPullback_of_app (hom_ext fun _ x => x.2) (fun _ _ _ h _ => Subtype.ext h)
    (fun _ x _ h => ⟨⟨x, h⟩, rfl, rfl⟩)

lemma closed_site {k : Type} [Field k] [ChartedAPI k] {X : Space k}
    (h : PerfectQP X) (x : pt k ⟶ X) : ClosedImm x := by
  apply ClosedImm.of_comp _ h.qcSepScheme.separated
  rw [Subsingleton.elim (x ≫ _) (𝟙 _)]
  exact .of_isIso _

namespace Yard

variable [ChartDimAPI R.k] (a : Yard O)
include a

lemma closed : ClosedImm O.spIncl :=
  (closed_site a.line R.origin).base (residue O).flip

lemma stage (h : LiesOver M f m) :
    Cup.Stage O.spAct.gd M.special.gd M.special.map :=
  ⟨h.charted.pullback a.charted a.valid.charted h.special,
    h.proper.base h.special, _, M.special.equivariant.actor_cart⟩

lemma dim_forget (x : O.space.Pt) :
    dimCl (ptMap O.forget x) = dimCl x := by
  obtain ⟨U, u, hu, surj⟩ := a.valid.charted.atlas
  obtain ⟨y, rfl⟩ := surj x
  rw [← ptMap_comp, hu.charted.dimCl_etale (a.line.prod a.atlas).charted (a.valid.etale hu),
    hu.charted.dimCl_etale a.valid.charted hu.etale]

lemma dim_spBase (x : O.sp.Pt) :
    dimCl (ptMap O.spBase x) = dimCl x := by
  refine (a.charted.dimCl_map_le a.atlas.charted O.spBase x).antisymm ?_
  let z := prod.lift (toPt _ ≫ R.origin) (𝟙 (S.atlas O.level))
  have e : O.spBase ≫ z = O.spIncl ≫ O.forget :=
    hom_ext fun _ y => Prod.ext y.2.symm rfl
  have h := a.atlas.charted.dimCl_map_le (a.line.prod a.atlas).charted z (ptMap O.spBase x)
  rw [← ptMap_comp, e, ptMap_comp, a.dim_forget, a.charted.dimCl_immersion a.valid.charted
    (ChartDimAPI.closed_immersion a.closed)] at h
  exact h

end Yard

variable {I : Type} {b : I → Badge S (baseAlg R.k)}

lemma closed_canopy (b : Badge S (baseAlg R.k)) (l : ℕ) :
    IsClosed (b.canopy l) := isClosed_hull _ _

lemma mem_canopy (b : Badge S (baseAlg R.k)) (l : ℕ) :
    bpt (here (b.low l)) ∈ b.canopy l := mem_hull_singleton _ _

@[expose] def crowns (O : Layer S) (b : I → Badge S (baseAlg R.k)) : Set O.sp.Pt :=
  ptMap O.spBase ⁻¹' (⋃ i, (b i).canopy O.level)

lemma crowns_closed [Finite I] : IsClosed (crowns O b) :=
  (isClosed_iUnion_of_finite (fun _ => closed_canopy ..)).preimage (continuous_ptMap O.spBase)

variable [ChartDimAPI R.k] (a : Yard O)
include a

lemma crowns_slim (hb : Orchard b O.level) {x : O.sp.Pt} (hx : x ∈ crowns O b) :
    (dimCl x : WithBot ℕ∞) ≤ dimBound (S.overhead O.level) := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  have c := a.atlas.charted
  rw [← a.dim_spBase]
  exact dimSet_le_iff.mp
    (Slim.range (c.red (closed_canopy _ _).isLocallyClosed) c (hb.dim i)
      ((S.atlas O.level).red _).ι) _ ((range_red _).ge hi)

lemma crowns_thin [Finite I] (hb : Orchard b O.level) :
    Thin O.spAct.gd (S.overhead O.level) (O.sp.red (crowns O b)).ι := by
  have slim : Slim (crowns O b) (S.overhead O.level) :=
    dimSet_le_iff.mpr fun _ => crowns_slim a hb
  refine ⟨a.charted.red crowns_closed.isLocallyClosed, slim.dim_red a.charted crowns_closed,
    a.charted.red_closed crowns_closed, ?_⟩
  rw [range_red]
  exact (Stable.iUnion fun _ => stable_hull _ _).preimage O.spBaseMap

lemma exists_stock [Finite I] (h : LiesOver M f m) (hs : Planted M s b) :
    ∃ H : Shelf M, H.Stock f s m ∧ Set.range (ptMap H.map) = crowns O b := by
  let i := (O.sp.red (crowns O b)).ι
  have thin := crowns_thin a hs.orchard
  have g := a.stage h
  let j := pb.fst M.special.map i
  let H : Shelf M := ⟨_, i, _, pb.snd .., j, _, M.special.gd.restrictMap j⟩
  have w := pb.isPullback M.special.map i
  have ch := g.charted.pullback thin.charted a.charted w
  have cl := thin.closed.base w.flip
  have cart := M.special.equivariant.actor_cart
  have st : M.special.gd.Stable (Set.range (ptMap j)) := by
    rw [w.range_ptMap]
    exact thin.stable.preimage M.special.equivariant.map
  have ca := cart_restrict ch (cart.airy a.airy) cl st
  refine ⟨H, ⟨h, g, a.closed.base h.special.flip, w,
    ⟨ch, .of_closedImm ch g.charted cl, _, ca⟩, thin, ca,
    ch.dimLE_immersion g.charted (ChartDimAPI.closed_immersion cl) h.dim, cl, ?_⟩,
    range_red _⟩
  intro x hx
  obtain ⟨y, rfl⟩ := hs.vertical hx
  have hy : y ∈ Set.range (ptMap j) := by
    rw [w.range_ptMap]
    apply (range_red _).ge
    rw [crowns, Set.mem_preimage, ← ptMap_comp]
    exact hs.contains hx
  obtain ⟨z, rfl⟩ := hy
  exact ⟨z, ptMap_comp ..⟩

omit a

lemma here_comp {k : Type} [Field k] {X Y : Space k}
    (x : X (baseAlg k)) (u : X ⟶ Y) : here x ≫ u = here (u.app x) :=
  hom_ext fun _ _ => u.naturality ..

variable [NeZero O.level]
  {x : S.atlas O.level (baseAlg R.k)} {c : Comb x} {y : O.sp (baseAlg R.k)}
  {p : Pocket O c} {B : Booth M p} {H : Shelf M}

omit [ChartDimAPI R.k] in
lemma exists_booth (h : LiesOver M f m) (hp : p.Fit (O.spIncl.app y)) :
    ∃ B : Booth M p, B.Fit f := by
  let l := pb.fst f p.layer
  let r := pb.snd f p.layer
  let u := pb.fst r p.cut
  let v := pb.snd r p.cut
  let w := pb.fst v (here p.site)
  have i := pb.isPullback f p.layer
  have j := pb.isPullback r p.cut
  have k := pb.isPullback v (here p.site)
  have t : IsPullback (u ≫ l) v f p.base := j.paste_horiz i
  have e : (w ≫ u ≫ l) ≫ f = (toPt _ ≫ here y) ≫ O.spIncl := by
    rw [Category.assoc, t.w, ← Category.assoc, k.w, Category.assoc, Category.assoc,
      here_comp, here_comp, hp.at_layer]
    rfl
  let B : Booth M p := ⟨_, l, r, _, u, v, _, w, h.special.lift _ _ e⟩
  exact ⟨B, i, j, j.flip.paste_horiz hp.cuts, k.flip, h.special.lift_fst ..⟩

omit [ChartDimAPI R.k] in
lemma localized (h : H.Stock f s m) {t : Tag H p} (ht : t.Fit y) (hb : B.Fit f) :
    B.Localized s := by
  obtain ⟨Z, u, v, l, b, _, i, _, j, _⟩ := tray h ht hb
  intro x hx
  rw [(j.paste_horiz i).flip.range_ptMap]
  exact h.zeros hx

lemma booth_qp (h : LiesOver M f m) (hp : p.Fit (O.spIncl.app y)) (hb : B.Fit f) :
    PQPChart B.showM ∧ PerfectQP B.P ∧ PerfectQP B.F :=
  ⟨hp.chart.base h.proper.rep hb.ambient,
    h.proper.rep hb.pb hp.tChart.domain,
    h.proper.rep (hb.at_site.flip.paste_horiz hb.pb) (PerfectQP.pt R.p)⟩

/-- Raw coordinates allow no excess dimension over a region of the comb. -/
@[expose] def Reach (M : Farm O) (c : Comb x) (U : Set c.X.Pt) (d : ℤ) : Prop :=
  ∀ v ∈ U, ptMap c.time v ∈ Set.range (ptMap R.origin) →
    ptMap c.W v ∈ Set.range (ptMap (earth _ _)) →
    ∀ z : M.special.space.Pt, ptMap M.special.base z = ptMap c.base v →
    (dimCl z : WithBot ℕ∞) ≤ dimBound d

include a

lemma short (h : LiesOver M f m) (hp : p.Fit (O.spIncl.app y)) (hb : B.Fit f)
    {U : Set c.X.Pt} {d} (hr : Reach M c U d) (hu : Set.range (ptMap p.localize) ⊆ U) :
    B.Short d := by
  obtain ⟨bi, qp, _⟩ := booth_qp h hp hb
  have j := pb.isPullback B.time R.origin
  let i := pb.fst B.time R.origin
  let v := (i ≫ B.cut) ≫ B.chart ≫ p.localize
  let z := (i ≫ B.cut) ≫ B.showM
  have e : v ≫ c.inc = z ≫ f ≫ O.forget := by
    simp only [v, z, Category.assoc, hp.localizes, hb.ambient.w_assoc]
  have vt : v ≫ c.time = i ≫ B.time := by
    rw [Comb.time, ← Category.assoc, e, Category.assoc]
    change z ≫ f ≫ O.t = _
    rw [h.time]
    rfl
  have s := h.special.paste_vert (residue O)
  have c₀ : ClosedImm (i ≫ B.cut) :=
    ((closed_site a.line R.origin).base j.flip).comp
      ((closed_site (a.meadow _) _).base hb.wing)
  have chart := qp.charted.pullback (PerfectQP.pt R.p).charted a.line.charted j
  apply dim_le_iff.mpr
  intro x
  obtain ⟨u, eu, _⟩ := s.exists_pt (ptMap z x) (ptMap (pb.snd ..) x) (by
    rw [← ptMap_comp, h.time, ← ptMap_comp, ← j.w]; rfl)
  have eq : dimCl x ≤ dimCl u := by
    rw [← chart.dimCl_immersion bi.charted (ChartDimAPI.closed_immersion c₀),
      ← bi.charted.dimCl_etale h.charted bi.etale,
      ← ptMap_comp, ← eu]
    exact (a.stage h).charted.dimCl_map_le h.charted _ _

  refine (WithBot.coe_le_coe.mpr eq).trans (hr (ptMap v x) ?_ ?_ ?_ u ?_)
  · simp only [v, ptMap_comp]; exact hu ⟨_, rfl⟩
  · rw [← ptMap_comp, vt, j.w, ptMap_comp]; exact ⟨_, rfl⟩
  · have e' : v ≫ c.W = i ≫ B.cut ≫ B.chart ≫ p.W := by
      simp only [v, Category.assoc, Pocket.W]
    rw [← ptMap_comp, e', ← hb.wing.w, ptMap_comp, ptMap_comp]
    exact ⟨_, rfl⟩
  · rw [← ptMap_comp, Comb.base, ← Category.assoc, e, Category.assoc]
    change _ = ptMap (z ≫ f ≫ O.base) x
    rw [ptMap_comp, ← eu, ← ptMap_comp, ← Category.assoc, h.special.w]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Basket
