module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Outfit
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Reroute

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

/-!
## Outfit for product grains
-/

public section

open PIT Supply Filter

variable {I : Type} {U : UFrame I} {M : Machine I}

/-- An eventual rib yields a wrap. See also `Rib.Guarded.hom`. -/
def Wrap.patch {a b : PIT.Batch M.N}
    (e : ∀ᶠ i in U.f, Nonempty (PktPerm (a i) (b i))) : Wrap (M := M) U a b := by
  classical
  let f : MX M a b := fun i _ => if h : Nonempty _ then PktPerm.hom _ _ h.some else 0
  let g : MX M b a := fun i _ => if h : Nonempty _ then PktPerm.inv _ _ h.some else 0
  have F i (h : Nonempty (PktPerm (a i) (b i))) j : f.val i j = h.some.hom _ _ := dite_eq_left h
  have G i (h : Nonempty (PktPerm (a i) (b i))) j : g.val i j = h.some.inv _ _ := dite_eq_left h
  refine ⟨f, g, ?_, ?_, ?_, ?_⟩
  · filter_upwards [e] with i h j
    change (f.val i j).seq _ = _
    rw [F i h, G i h]
    exact h.some.hom_inv _ _
  · filter_upwards [e] with i h j
    change (g.val i j).seq _ = _
    rw [G i h, F i h]
    exact h.some.inv_hom _ _
  · intro r
    filter_upwards [e, Guard.good_ofRegion (U := U) r] with i h c j k l
    rw [F i h]
    unfold PktPerm.hom
    by_cases w : h.some.reindex k = l
    · subst l; rw [Mat.rows_same]
      exact (Guard.ofRegion_clear r (h.some.iso k)).1.ofEq _
    · rw [Mat.rows_ne _ _ w]; exact c.zero ..
  · intro r
    filter_upwards [e, Guard.good_ofRegion (U := U) r] with i h c j k l
    rw [G i h]
    unfold PktPerm.inv
    by_cases w : h.some.reindex l = k
    · subst k; rw [Mat.cols_same]
      exact (Guard.ofRegion_clear r (h.some.iso l)).2.ofEq _
    · rw [Mat.cols_ne _ _ w]; exact c.zero ..

namespace Dress

variable {a b : Grain M.N}

def unpack (e : ∀ᶠ i in U.f, Disjoint (a.w i) (b.w i)) :
    Wrap (M := M) U (a*b).box (a.box.mul b.box) :=
  .patch (e.mono fun _ h => ⟨{
    reindex := ⟨fun _ => ((),()), fun _ => (), fun _ => rfl, fun _ => rfl⟩
    degree _ := deg_union h
    iso _ := .refl _
  }⟩)

lemma year (e : ∀ᶠ i in U.f, Disjoint (a.w i) (b.w i)) :
    ∀ᶠ i in U.f, (a*b).year i = a.year i + b.year i :=
  e.mono fun _ h => Tokens.width_union h

variable {H : Hedge M} {s : Lot H} {v : Viewer M}

lemma grown (g : H.Grown a) (h : H.Grown b)
    (e : ∀ᶠ i in H.st.U.f, Disjoint (a.w i) (b.w i)) :
    H.Grown (a*b) where
  usage := g.usage.union h.usage
  width := g.width.union h.width e
  bound := by
    obtain ⟨c,l⟩ := g.bound
    obtain ⟨d,r⟩ := h.bound
    use c*d
    filter_upwards [l,r] with i l r
    exact ((M.bench i).rank_tensor ..).le.trans (mul_le_mul l r
      ((M.bench i).rank_nonneg _) (((M.bench i).rank_nonneg _).trans l))

/-- Fresh extension grain; will use to dress lot. -/
structure Fits (s : Lot H) (b : Grain M.N) : Prop where
  good : H.Grown b
  fresh : ∀ x ∈ s.goods, ∀ᶠ i in H.st.U.f, Disjoint (x.w i) (b.w i)

/-- Translate cells by a grain with a prescribed batch. -/
@[expose] def Fits.dress (g : Fits s b) (v : Viewer M) {t : PIT.Batch M.N}
    (w : Wrap (M := M) H.st.U b.box t) : Outfit s v where
  batch := t
  obj x := ⟨x.grain*b, grown (s.grown x.grown) g.good (g.fresh _ x.grown)⟩
  belt x := (unpack (g.fresh _ x.grown)).trans (w.wl _)
  mono {x y} f := by
    filter_upwards [f, year (g.fresh _ x.grown), year (g.fresh _ y.grown)] with i h hx hy
    exact hx.le.trans ((add_le_add_left h _).trans hy.ge)

end Dress

end

/-!
## Lot lift of a launch
-/

@[expose] public section

open _root_.CategoryTheory DG Cube PIT Supply Filter Parking

namespace Gantry

lemma level_le {n} {x y : Vtx n} (h : x ≤ y) : level x ≤ level y := by
  have := level_add_codim x
  have := level_add_codim y
  have := codim_anti h
  omega

lemma one_le {n} {x : Vtx n} (h : x ≠ ⊥) : 1 ≤ level x := by
  have := level_add_codim x
  have := level_add_codim (⊥ : Vtx n)
  have := codim_anti (show ⊥ ≤ x from bot_le)
  by_contra!
  exact h (eq_of_codim bot_le (by omega)).symm

variable {I D : Type} {M : Machine I} {H : Hedge M}
    [AddCommGroup D] {v : Viewer M}

variable (l : PIT.Launch M D) (s : Lot H) (p : Spot H.st.U H.region)

/-- Launch suitable for given lot. -/
structure Ready : Prop where
  sound : ∀ᶠ i in H.st.U.f, (l.q i).Sound ∧ (l.q i).HasWidth (l.fee.year i)
  width : Approaches H.st.U H.st.F l.fee.year l.fee.width
  usage : Usage H.st.U H.st.K H.st.F H.roles l.all
  support {x y} (h : x ≤ y) : (l.board.map h).Uses H.st.U p.spare
  pos : ∀ᶠ i in H.st.U.f, 0 ≤ l.fee.year i
  fresh : ∀ a ∈ s.goods, ∀ᶠ i in H.st.U.f, Disjoint (a.w i) (l.all i)

def grain (x : Vtx l.n) : Grain M.N where
  w i := undeg ((l.q i).gain x)
  width := level x • l.fee.width
  aux i := (l.q i).ped

omit [AddCommGroup D] in
lemma sub (x) (i) : (grain l x).w i ⊆ l.all i :=
  fun _ h => Finset.mem_biUnion.2 ⟨x, Finset.mem_univ _, h⟩

namespace Ready
variable {l s p} (r : Ready l s p)
include r

lemma year (x) :
    ∀ᶠ i in H.st.U.f, (grain l x).year i = level x • l.fee.year i :=
  r.sound.mono fun _ h => (h.2 x).2

def pack (x) : Wrap (M := M) H.st.U (grain l x).box (l.obj x).box :=
  .patch (r.sound.mono fun _ h => ⟨{
    reindex := .refl _
    degree _ := (h.2 x).1
    iso _ := .refl _
  }⟩)

lemma multiples (n : ℕ) :
    Approaches H.st.U H.st.F (fun i => n • l.fee.year i) (n • l.fee.width) := by
  induction n with
  | zero =>
    simp only [zero_smul]
    exact .const (fun _ _ => rfl)
  | succ n hn =>
    simp only [succ_nsmul]
    exact hn.add r.width

lemma fits (x) : Dress.Fits s (grain l x) where
  good := {
    usage := r.usage.mono (.of_forall (sub l x))
    width := (r.multiples _).congr ((r.year x).mono fun _ h => h.symm)
    bound := ⟨1, r.sound.mono fun _ h => h.1.rank.le⟩
  }
  fresh a ha := (r.fresh a ha).mono fun i h => h.mono_right (sub l x i)

def dress (v : Viewer M) (x) := (r.fits x).dress v (r.pack x)

lemma ticks (a : s.yard v) (x) :
    ∀ᶠ i in H.st.U.f,
      ((r.dress v x).obj a).grain.year i = a.grain.year i + level x • l.fee.year i := by
  filter_upwards [Dress.year ((r.fits x).fresh _ a.grown), r.year x] with i t e
  rw [← e]
  exact t

lemma tagged (v : Viewer M) {x y} (h : x ≤ y) :
    (r.dress v x).Tagged p (r.dress v y) (l.board.map h) where
  uses := r.support h
  forward a := by
    filter_upwards [r.pos, r.ticks a x, r.ticks a y] with i u X Y
    rw [X, Y]
    exact add_le_add_right (nsmul_le_nsmul_left u (level_le h)) _

lemma id (x) :
    (l.board.map (le_refl x)).Same H.st.U (MX.id _ _) := by
  filter_upwards [r.sound] with i u j
  apply Mat.ext
  rintro ⟨⟩ ⟨⟩
  exact (u.1.id j x).trans (Mat.id_same (M.R i) (M.bench i).A
    ((l.obj x).box i) ()).symm

lemma seq {x y z} (h : x ≤ y) (k : y ≤ z) :
    ((l.board.map h).seq (l.board.map k)).Same H.st.U (l.board.map (h.trans k)) := by
  filter_upwards [r.sound] with i u j
  change Mat.seq ((l.board.map h).val i j) _ = _
  apply Mat.ext
  intro a b
  rw [Mat.seq_at]
  refine (Fintype.sum_eq_single (α := ((l.board.obj y).box i).idx.el) () ?_).trans
    (u.1.seq j h k)
  rintro ⟨⟩ n
  exact (n rfl).elim

variable (h : Hinged H v)

def diagram : Vtx l.n ⥤ (s.yard v ⥤ Raw H v) where
  obj x := (r.dress v x).lift h p
  map e := (r.tagged v (Cube.le e)).trans h
  map_id x := NatTrans.ext (funext fun a =>
    (r.tagged v (le_refl x)).edge_id (r.id x) a)
  map_comp e f := NatTrans.ext (funext fun a =>
    ((r.tagged v (Cube.le e)).edge_seq (r.tagged v (Cube.le f))
      (r.tagged v (Cube.le (e ≫ f))) (r.seq _ _) a).symm)

def cube (a : s.yard v) : Vtx l.n ⥤ Raw H v :=
  r.diagram h ⋙ (evaluation _ _).obj a

variable {C : DGCat.{0}} (j : Enh (cpx (Raw H v)) C)

lemma boosts {w}
    (pos : 0 ≤ l.fee.width) (height : ∀ a ∈ s.goods, w ≤ a.width + l.fee.width)
    (re : Reboard j (s.visit v p) ((r.dress v ⊥).lift h p))
    (null : ∀ a, Limits.IsZero (j.h.obj (Cube.tot (r.cube h a)))) :
    Booster j (s.visit v p) (fun a => w ≤ a.grain.width) := by
  refine ⟨l.n, r.diagram h, fun x => inferInstanceAs ((r.dress v x).lift h p).Additive,
    re, null, fun x hx a => (height _ a.grown).trans ?_⟩
  exact add_le_add_right ((one_nsmul l.fee.width).ge.trans
    (nsmul_le_nsmul_left pos (one_le hx))) _

end Ready

end Gantry

end

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
