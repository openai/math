module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Shade
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveLeaves.GameAlbum
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.LambdaRules
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.PatternLaws.PullExists

/-!
# Complement of the union of marker supports
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Marks

open Sites HeckeLFunctions CompactlySupported

variable {k : Type} [CommRing k] {D : Display k} {Y : Type} [TopologicalSpace Y]

/-- Off a profile's support at a mark. -/
def far (M : Marks Y D) (X : D.Test) (f : C_c(Y, ℝ)) : Prop :=
  (M.patch (ccSupport f)).on X = ⊤

namespace Law

variable {M : Marks Y D} (h : M.Law) {X : D.Test} {f g : C_c(Y, ℝ)}
include h

lemma far_of_le {s} (i : ccSupport f ≤ s) (hs : (M.patch s).on X = ⊤) :
    M.far X f :=
  top_unique (hs.ge.trans (h.patch_anti i _))

lemma far_zero : M.far X 0 := by
  have hs : ccSupport (0 : C_c(Y, ℝ)) ≤ ⊥ := by
    change tsupport (0 : Y → ℝ) ⊆ ∅
    rw [tsupport_zero]
  exact h.far_of_le hs (by rw [h.patch_bot]; rfl)

lemma far_add (hf : M.far X f) (hg : M.far X g) :
    M.far X (f+g) := by
  refine h.far_of_le (s := ccSupport f ⊔ ccSupport g) (tsupport_add _ _) ?_
  rw [h.patch_sup,Display.Patch.inf_on,hf,hg,inf_idem]

end Law
end OAI.NumberTheory.Langlands.FundamentalCurve.Marks

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Permission.Marking

open FundamentalCurve Sites CompactlySupported

variable {k : Type} [CommRing k] {D : Display k}
  {Z Y : Type} [TopologicalSpace Z] [TopologicalSpace Y]
  {P : Permission Z} (M : P.Marking Y D)

/-- Off all supports. -/
def out (X : D.Test) (p : P.Dvs Y) : Prop :=
  ∀ i, (M i).far X (i.proj Y p).val

lemma patch_top_iff (X p) :
    (M.orders.patch (M.orders.support p)).on X = ⊤ ↔ M.out X p := by
  change (Finset.univ.inf fun i => (M i).patch (ccSupport (i.proj Y p).val)).on X = ⊤ ↔ _
  rw [Orders.patch_on_inf,← top_le_iff, Finset.le_inf_iff]
  simp only [Finset.mem_univ, forall_true_left, top_le_iff]
  rfl

variable {M} (h : ∀ i, (M i).Law) {X : D.Test} {p q : P.Dvs Y}
include h

lemma out_zero : M.out X 0 := by
  intro i
  rw [map_zero]
  exact (h i).far_zero

lemma out_add (hp : M.out X p) (hq : M.out X q) :
    M.out X (p+q) := by
  intro i
  rw [map_add]
  exact (h i).far_add (hp i) (hq i)

lemma out_sum {ι} (s : Finset ι) (f : ι → P.Dvs Y) (hf : ∀ i ∈ s, M.out X (f i)) :
    M.out X (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => out_add h) (out_zero h) hf

lemma out_incl (i : P.Marker) (f) :
    M.out X (i.incl Y f) ↔ (M i).far X f.val := by
  constructor
  · intro h'
    simpa only [Marker.proj_incl] using h' i
  · intro hf j
    obtain rfl|ne := eq_or_ne j i
    · rwa [Marker.proj_incl]
    · rw [Marker.proj_incl_of_ne ne]
      exact (h j).far_zero

end OAI.NumberTheory.Langlands.HeckeLFunctions.Permission.Marking

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.PatternLaws

open Context HeckeLFunctions Permission CompactlySupported CategoryTheory
variable {k : Type} [Field k] {G : Ground} [ContinuousConstSMul G.Z G.Pt]
  {F : Frame k G.Z} {sep : Bool}
  {M : Marks G.Pt (F.stage sep (free G.Z 1))}
  {N : Marks G.Z (F.stage sep (free G.Z 2))}
  (h : F.PatternLaws sep M N)
  {P Q : Permission G.Z}

include h


lemma powerLaw (P i) : (F.powerMarking sep M N P i).Law := by
  cases i
  · exact h.unary.toLaw.restrict _
  · exact h.binary.toLaw.restrict _

lemma out_unary (X i f) :
    (F.powerMarking sep M N P).out X (P.unary G.Pt i f) ↔
      M.far ((F.sub sep (coord _ i).toOne).obj X) f :=
  Marking.out_incl (X := X) (h.powerLaw P) (.unary i) (ccFull G.Pt f)

lemma out_graph (X i f) :
    (F.powerMarking sep M N P).out X (P.graph G.Pt i f) ↔
      N.far ((F.sub sep (pair (coord _ i.i) (coord _ i.j))).obj X) f.val :=
  Marking.out_incl (X := X) (h.powerLaw P) (.graph i) f

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.PatternLaws

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveLeaves

open CategoryTheory Sites Context Forms HeckeLFunctions Lift CompactlySupported
variable {k : Type} [Field k] [Points k] {G : Ground} [ContinuousConstSMul G.Z G.Pt]
  {g : Game G k} {A : Arena G} {s : Scores A g.R} {o : G.Retained}
  {H : Harmonic G.K} {y : (g.cSetup true s o).Leaf (Legs 1 H)}
  {p : (P : Permission G.Z) → (g.powerSetup true s o P).Leaf (Legs P.n H)}
  (l : g.CurveLeaves s o H y p)
  (rules : g.CurveRules s) {P : Permission G.Z}


lemma away_iff (X d) :
    (l.album.away (P := P) d).ok X ↔
      (g.powerMarking true s true P).out X d :=
  Permission.Marking.patch_top_iff _ X d

include rules

lemma away_add {X a b} (ha : (l.album.away (P := P) a).ok X)
    (hb : (l.album.away b).ok X) :
    (l.album.away (a+b)).ok X := by
  rw [away_iff] at *
  exact Permission.Marking.out_add ((rules.laws true true).powerLaw P) ha hb

lemma away_unary (X i f) :
    (l.album.away (P.unary G.Pt i f)).ok X ↔
      (g.line true s true).far (((g.curve true).sub true (coord _ i).toOne).obj X) f :=
  (l.away_iff ..).trans ((rules.laws true true).out_unary X i f)

lemma away_graph (X i f) :
    (l.album.away (P.graph G.Pt i f)).ok X ↔
      (g.plane true true).far
        (((g.curve true).sub true (pair (coord _ i.i) (coord _ i.j))).obj X) f.val :=
  (l.away_iff ..).trans ((rules.laws true true).out_graph X i f)

end OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveLeaves

/-! ## Transporting opens via the marker pullback -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Marks

open Sites HeckeLFunctions CompactlySupported
variable {k : Type} [CommRing k] {D E : Display k}
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {U : Set X} {V : Set Y} {M : Marks X D} {N : Marks Y E}
  {f : DisplayMap E D} {φ : CcOn U →ₗ[ℝ] CcOn V}

private lemma smaller {p q : CcOn U} (h : |p| ≤ |q|) :
    ccSupportOn p ≤ ccSupportOn q :=
  closure_mono fun x hx => abs_pos.mp ((abs_pos.mpr hx).trans_le (h x))

private lemma Transforms.far (h : M.Transforms N f φ) (a : M.Law) (b : N.Law)
    {T : E.Test} {p : CcOn U} (hp : M.far (f.obj T) p.val) :
    N.far T (φ p).val := by
  obtain ⟨t,h'⟩ := h.bulge (ccSupportOn p)
  have hs := smaller (abs_abs p).le
  obtain ⟨ht,e⟩ := h' |p| (abs_nonneg p) hs
  have hi : |φ p| ≤ φ |p| :=
    abs_le'.mpr ⟨h.mono (le_abs_self p),by rw [← map_neg]; exact h.mono (neg_le_abs p)⟩
  have hs' := (smaller (hi.trans (le_abs_self (φ |p|)))).trans ht
  refine b.far_of_le (s := t.val) hs' ?_
  rw [← Pattern.foot_bulge ht, ← b.patch, ← e]
  change ((M.ord _).patch).on (f.obj T) = ⊤
  rw [a.patch, Pattern.foot_bulge hs]
  exact hp

end OAI.NumberTheory.Langlands.FundamentalCurve.Marks

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.PatternLaws

open Context HeckeLFunctions Permission CompactlySupported CategoryTheory
variable {k : Type} [Field k] {G : Ground} [ContinuousConstSMul G.Z G.Pt]
  {F : Frame k G.Z} {sep : Bool}
  {M : Marks G.Pt (F.stage sep (free G.Z 1))}
  {N : Marks G.Z (F.stage sep (free G.Z 2))}
  (h : F.PatternLaws sep M N)
  {P Q : Permission G.Z}

include h


variable [G.Places] [G.IntersectionRules] [T2Space G.Pt]

lemma out_move (f : P ⟶ Q) (X) {p}
    (hp : (F.powerMarking sep M N Q).out ((F.sub sep f.sub).obj X) p) :
    (F.powerMarking sep M N P).out X (G.divPull f p) := by
  rw [← Marker.sum_incl_proj p, map_sum]
  refine Marking.out_sum (h.powerLaw _) _ _ ?_
  intro i _
  obtain ⟨j,φ,-,m,e⟩ := (h.divPull_ok f).1 i
  rw [← LinearMap.comp_apply, e, Marking.out_incl (h.powerLaw _)]
  exact m.far (h.powerLaw _ _) (h.powerLaw _ _) (hp i)

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.PatternLaws

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveLeaves

open CategoryTheory Sites Context Forms HeckeLFunctions Lift CompactlySupported
variable {k : Type} [Field k] [Points k] {G : Ground} [ContinuousConstSMul G.Z G.Pt]
  {g : Game G k} {A : Arena G} {s : Scores A g.R} {o : G.Retained}
  {H : Harmonic G.K} {y : (g.cSetup true s o).Leaf (Legs 1 H)}
  {p : (P : Permission G.Z) → (g.powerSetup true s o P).Leaf (Legs P.n H)}
  (l : g.CurveLeaves s o H y p)
  (rules : g.CurveRules s) {P : Permission G.Z}


include rules in
theorem shade [G.Places] [G.IntersectionRules] [T2Space G.Pt] :
    l.album.Shade where
  add := l.away_add rules
  move f X _ h := (l.away_iff ..).mpr
    ((rules.laws true true).out_move f X ((l.away_iff ..).mp h))

end OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveLeaves

/-! ## The diagonal example -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveLeaves

open CategoryTheory Sites Context Forms HeckeLFunctions Lift CompactlySupported
variable {k : Type} [Field k] [Points k] {G : Ground} [ContinuousConstSMul G.Z G.Pt]
  {g : Game G k} {A : Arena G} {s : Scores A g.R} {o : G.Retained}
  {H : Harmonic G.K} {y : (g.cSetup true s o).Leaf (Legs 1 H)}
  {p : (P : Permission G.Z) → (g.powerSetup true s o P).Leaf (Legs P.n H)}
  (l : g.CurveLeaves s o H y p)
  (rules : g.CurveRules s) {P : Permission G.Z}

open Ground TopologicalSpace
include rules

variable {U : Set G.Z} (ho : IsOpen U)

theorem away_pair (X) (f : CcOn U) :
    (l.album.away ((Permission.pair U ho).graph G.Pt PairIdx.two f)).ok X ↔
      (g.plane true true).far X f.val := by
  have e : pair (coord (free G.Z 2) 0) (coord _ 1) = 𝟙 _ :=
    pair_eta (𝟙 _)
  rw [l.away_graph rules]
  change (g.plane true true).far
    (((g.curve true).sub true (pair (coord _ 0) (coord (free G.Z 2) 1))).obj X) _ ↔ _
  rw [e, Frame.sub_id]
  rfl

variable [G.Places] [G.IntersectionRules]

/-- Exact deletion computed on diagonal pullback (also biased diagonals). -/
theorem diagonal_open (f : CcOn U)
    {a b : G.Z} (h : a/b ∉ U) :
    ∃ P : Compacts G.Pt,
      P.carrier = G.incidence a b (tsupport f.val) ∧
      ∀ X, (l.album.away ((Permission.pair U ho).graph G.Pt PairIdx.two f)).ok
        (((g.curve true).sub true (pairDiag a b)).obj X) ↔
        ((g.line true s true).patch P).on X = ⊤ := by
  have he : a/b ∉ (Pattern.baseOn (ccSupport f.val)).carrier :=
    fun e => h (f.prop e)
  obtain ⟨c,hc⟩ := IntersectionRules.restrict he
  refine ⟨c.foot,hc.carrier,fun X => ?_⟩
  erw [l.away_pair rules, ← (rules.laws true true).unary.patch c,
    ← (rules.laws true true).transverse he hc]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveLeaves

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground

open HeckeLFunctions TopologicalSpace CompactlySupported _root_.MeasureTheory TimeGroup

lemma support_incidence {G : Ground} [G.LambdaRules] [T2Space G.Pt]
    {f : C_c(G.Z, ℝ)} {u : C_c(G.Pt, ℝ)} {a b} {P : Compacts G.Pt}
    (he : P.carrier = G.incidence a b (tsupport f))
    (h : ∀ χ, u χ = scale a * ∫ d, f (a*d/b) ∂G.contact χ) :
    ccSupport u ≤ P := by
  refine closure_minimal (fun χ hu => ?_) P.isCompact.isClosed
  by_contra hn
  have h' : χ ∉ G.incidence a b (tsupport f) := he ▸ hn

  apply hu
  rw [h, integral_eq_zero_of_ae, mul_zero]
  filter_upwards [LambdaRules.fixes χ] with d hd
  exact image_eq_zero_of_notMem_tsupport (fun e => h' ⟨d,hd,e⟩)

end OAI.NumberTheory.Langlands.FundamentalCurve.Ground
