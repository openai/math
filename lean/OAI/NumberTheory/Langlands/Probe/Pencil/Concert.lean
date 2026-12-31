module

public import OAI.NumberTheory.Langlands.Probe.Strings
public import OAI.NumberTheory.Langlands.Probe.PricingAPI
public import OAI.NumberTheory.Langlands.Price.RelationAPI
import OAI.NumberTheory.Langlands.Price.PairLike
import OAI.NumberTheory.Langlands.Price.PairBound
import OAI.NumberTheory.Langlands.Price.VertexQuiver
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.Price.PolyHolo
import OAI.NumberTheory.Langlands.Price.Comparison
import OAI.NumberTheory.Langlands.Price.Regular
import OAI.NumberTheory.Langlands.Probe.TraceAt
import OAI.NumberTheory.Langlands.DG.Fibration
import Mathlib.Analysis.Real.Cardinality
public import OAI.NumberTheory.Langlands.Probe.PencilAPI
public import OAI.NumberTheory.Langlands.ProbePeak
import OAI.NumberTheory.Langlands.Probe.MonadPrice
import OAI.NumberTheory.Langlands.Probe.Inclusion.Retract
import OAI.NumberTheory.Langlands.TriCat.StableImage
import OAI.NumberTheory.Langlands.DG.DiagZero
import OAI.NumberTheory.Langlands.DG.Strict.Adjoint
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Phase bound along a string

Apply the relation maximum principle. For compatibility on null sequences,
use telescopes in the large categories. After any route, direct null
sequences have telescope left-orthogonal to small objects. And inverse
null sequences have telescope zero (test against small objects pointwise).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Pencil

open _root_.CategoryTheory Limits Filter Topology DG

set_option backward.isDefEq.lazyProjDelta false

variable {A T : DGCat.{0}} [Stable A]
  {B : DGCat.{1}} [Stable B] {i : Strict A B} {P : Price A.triCat}
  {ι κ : Type} [Fintype ι] [Fintype κ] {d : ι → ℕ} {e : κ → ℕ}
  {α : Pencil d T} {β : Pencil e T}
  {V : (ι → ℂ) → Price (cat ℚ d A).triCat}
  {W : (κ → ℂ) → Price (cat ℚ e A).triCat}
  {K : (cat ℚ d B).Obj ⥤ (cat ℚ e B).Obj}
  {z z' : ι → ℂ} {w w' : κ → ℂ}

lemma evaluation_bounded {C A : TriCat.{0}} {Γ : (ι → ℚ) → C ⥤ A}
    {P : Price A} {V : (ι → ℂ) → Price C} (h : View d Γ P V)
    (hz : z ∈ upper) (x) : (V z).MapBounded P (Γ x) where
  mass := (h.eval_mass hz x).imp fun _ k => k.2
  phase := by
    refine ⟨(dim d : ℝ) + 1,
      fun p X hx _ hq => h.eval_ge hz x hx (by linarith [right_le d hz (real x)]),
      fun p X hx => P.low_mono (h.eval_low hz x hx) ?_⟩
    · linarith [left_le d hz (real x)]

abbrev win (d : ι → ℕ) (i : Strict A B) :
    (cat ℚ d A).triCat ⥤ (cat ℚ d B).triCat := (i.post (shape ℚ d)).h

lemma Quiverful.inc (q : Quiverful i) :
    Inclusion (C := A.triCat) (D := B.triCat) i.h :=
  ⟨i.exact,fun _ _ => q.ff.bijective ..⟩

lemma Quiverful.post (q : Quiverful i) (S : Shape) :
    Inclusion (C := (S ⤇ A).triCat) (D := (S ⤇ B).triCat) (i.post S).h :=
  ⟨(i.post S).exact,fun _ _ => (q.ff.post _).bijective ..⟩

private lemma nullNi (q : Quiverful i) (c : P.Complete) :
    P.PairNull P i.h i.h := by
  let h := q.ff
  exact ((Price.PairLike.post (𝟭 _) (𝟭 _) i.h h.bijective).null P P).mp c.pairNull

private abbrev ev (d : ι → ℕ) (B : DGCat) [Stable B] (x : ι → ℚ) :
    (cat ℚ d B).triCat ⥤ B.triCat := (vert B (corner d x)).h

omit [Fintype ι] in
private lemma win_ev (i : Strict A B) (x) :
    win d i ⋙ ev d B x = tests ℚ d A x ⋙ i.h := by
  rw [win, ev, ← Strict.comp_h, i.vert_post, Strict.comp_h]

variable (q : Quiverful i) (c : P.Complete)
    (m : View d (tests ℚ d A) P V) (n : View e (tests ℚ e A) P W)
    (hz : z ∈ upper) (hw : w ∈ upper)

variable [SubLine.PatchAPI.{1}]

include q c n hw in
private lemma rightZero {Y : ℕ → (cat ℚ e A).triCat}
    (g : ∀ r, Y (r+1) ⟶ Y r) (b : (W w).Bounded Y)
    (t : Tendsto (fun r => (W w).mass (Y r)) atTop (𝓝 0))
    {T} (l : Let (X := fun r => (win e i).obj (Y r)) (fun r => (win e i).map (g r)) T) :
    IsZero T := by
  have k (x) : IsZero ((ev e B x).obj T) := by
    apply q.detects
    refine ((l.map (F := ev e B x) (q.vertL _) (vert _ _).exact).test q.inc).mp ?_
    have a : P.PairNull (W w) i.h (win e i ⋙ ev e B x) := by
      rw [win_ev]
      exact (nullNi q c).pre (Price.MapBounded.refl _) (evaluation_bounded n hw x)
    intro Y
    exact a.right g Y b t
  obtain ⟨_,b,-⟩ := patch_between (ι := κ) 0 1 (fun _ => zero_lt_one)
  exact (IsZero.iff_id_eq_zero _).mpr (Upper.orth (i := i) (P := P) (p := 0) b
    (fun x _ _ _ _ => (k x).eq_of_src _ _) (fun x _ _ _ _ => (k x).eq_of_tgt _ _) _)

include q c m hz in
omit [SubLine.PatchAPI.{1}] in
private lemma leftUp {X : ℕ → (cat ℚ d A).triCat}
    (f : ∀ r, X r ⟶ X (r+1)) (b : (V z).Bounded X)
    (t : Tendsto (fun r => (V z).mass (X r)) atTop (𝓝 0))
    {T} (l : Tel (X := fun r => (win d i).obj (X r)) (fun r => (win d i).map (f r)) T) p s :
    Upper i P p s T := by
  intro x _ Y _
  have a : (V z).PairNull P (win d i ⋙ ev d B x) i.h := by
    rw [win_ev]
    exact (nullNi q c).pre (evaluation_bounded m hz x) (Price.MapBounded.refl _)
  exact ((l.map (F := ev d B x) (q.vertR _) (vert _ _).exact).test q.inc).mp
    (fun Y => a.left f Y b t) Y

include n hw in
private lemma through {x y} (tr : Transmit i P K x y)
    {T : (cat ℚ d B).Obj} {p}
    (hx : ∀ s, Upper i P p s T) {Y} (hy : (W w).Low (p - dim e) Y) :
    ∀ f : K.obj T ⟶ (win e i).obj Y, f = 0 := by
  obtain ⟨_,hU,_,hV,t⟩ := tr
  obtain ⟨_,_,a,l,-⟩ := patch_right hU
  obtain ⟨_,_,b,k,-⟩ := patch_left hV
  exact Upper.orth b ((t _ a l p T (hx _)).mono k)
    (fun u _ => down (P.low_mono (n.eval_low hw u hy) (by linarith [left_le e hw (real u)])))

omit [Fintype ι] [Fintype κ] [SubLine.PatchAPI.{1}] in
private lemma Route.some {z w} (r : Route i P K z w) : ∃ x y, Transmit i P K x y := by
  obtain ⟨_,h⟩ := r.link.exists
  have : (cocountable : Filter ℝ).NeBot := by
    constructor
    intro e
    have : ∅ ∈ (cocountable : Filter ℝ) := by simp [e]
    rw [mem_cocountable, Set.compl_empty] at this
    exact Set.not_countable_univ this
  obtain ⟨_,k⟩ := h.exists
  exact ⟨_,_,k⟩

include q c m n hz hw in
private lemma nullRoute (r : Route i P K z' w') :
    (V z).PairNull (W w) (win d i ⋙ K) (win e i) where
  left {X} f Y b t := by
    have := q.diag_coproducts (shape ℚ d)
    obtain ⟨T,l⟩ := existsTel (fun a => (win d i).obj (X a)) (fun a => (win d i).map (f a))
    refine ((l.map r.adj r.exact).test (q.post (shape ℚ e))).mpr ?_ Y
    intro Z
    obtain ⟨_,p,_,lo⟩ := (W w).bounded Z
    obtain ⟨_,_,tr⟩ := r.some
    exact through n hw tr (leftUp q c m hz f b t l (p + dim e)) (by simpa)
  right {Y} g X b t := by
    have := q.diag_products (shape ℚ e)
    obtain ⟨T,l⟩ := existsLet (fun a => (win e i).obj (Y a)) (fun a => (win e i).map (g a))
    exact (l.contract TriCat.stable_true).mpr
      (fun _ _ _ => (rightZero q c n hw g b t l).eq_of_tgt ..) _ trivial

include q in
omit [SubLine.PatchAPI.{1}] in
private lemma upi {p X} (h : P.High p X) : Up i P p (i.obj X) := by
  intro Y lo f
  obtain ⟨g,rfl⟩ := (q.ff.bijective X Y).surjective f
  rw [P.orth h lo g]
  exact i.exact.map_zero

include q m n hz hw in
private lemma boundRoute (r : Route i P K z' w') :
    (V z).PairBound (W w) (win d i ⋙ K) (win e i) ((dim d : ℝ) + dim e + 1) := by
  obtain ⟨_,_,tr⟩ := r.some
  intro p X Y hx hy
  refine through n hw tr (p := p - dim d - 1) (fun _ x _ => ?_) ((W w).low_mono hy (by linarith))
  exact upi q (m.eval_ge hz x ((V z).high_ge hx) (by linarith [right_le d hz (real x)]))

omit [SubLine.PatchAPI.{1}] in
private lemma right_anti (d : ι → ℕ) (hz : z ∈ upper) : Antitone (right d z) :=
  fun _ _ h => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (angle_antitone (hz j) (h j)) (Nat.cast_nonneg _)

omit [SubLine.PatchAPI.{1}] in
private lemma left_mono (d : ι → ℕ) (hz : z ∈ upper) : Monotone (left d z) :=
  fun _ _ h => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (sub_le_sub_left (angle_antitone (hz j) (h j)) _) (Nat.cast_nonneg _)

include q m n hz hw in
private lemma edge {s t}
    (tr : Transmit i P K (spot z (t+s)) (spot w t))
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ r in 𝓝[Price.uhp] (t : ℂ),
      (V (traceAt z s r)).PairBound (W (traceAt w 0 r)) (win d i ⋙ K) (win e i) b := by
  obtain ⟨_,u,_,v,tr⟩ := tr
  obtain ⟨x,S,dS,kS,l,mx⟩ := patch_right u
  obtain ⟨y,T,dT,kT,o,my⟩ := patch_left v
  filter_upwards [self_mem_nhdsWithin, (trace_right d l).eventually
      (gt_mem_nhds (half_pos hb)), (trace_left e hw (s := 0) (r := t) (x := y) (by simpa)).eventually
      (gt_mem_nhds (half_pos hb))] with r hr a a'
  change _ < b/2 at a a'
  intro p X Y hX hY
  have h := traceAt_upper hz s hr
  have k := traceAt_upper hw 0 hr
  have tall : Upper i P (p - b/2) S ((win d i).obj X) := by
    intro j hj
    exact upi q (m.eval_ge h j ((V _).high_ge hX)
      (by linarith [right_anti d h (mx _ hj)]))
  exact ((tr _ dS kS _ _ tall).mono kT).orth dT (fun j hj =>
    down (P.low_mono (n.eval_low k j hY) (by linarith [left_mono e k (my _ hj)])))

include q c m n hz hw

lemma Route.tone [Price.RelationAPI] (r : Route i P K z w) :
    (V z).PairBound (W w) (win d i ⋙ K) (win e i) 0 := by
  apply (nullRoute q c m n hz hw r).bound (m.complete z).regular
    ((q.post _).exact.comp r.exact)
  intro b hb
  obtain ⟨s,tr,cl⟩ := (r.link.and_eventually (Price.tendsto_iff.mp (m.trace_tendsto hz) b hb)).exists
  let φ := fun t => V (traceAt z s t)
  let ψ := fun t => W (traceAt w 0 t)
  have prop : Price.Propagation φ ψ (fun t => (φ t).PairNull (ψ t) (win d i ⋙ K) (win e i))
      (fun t => (φ t).PairBound (ψ t) (win d i ⋙ K) (win e i)) := by
    obtain ⟨F,h⟩ := r.lift (i.post (shape ℚ d)).enh
    unfold win
    rw [← Strict.enh_h, ← h, ← Strict.enh_h]
    exact Price.RelationAPI.big _ _ _ _
  have hz0 : Complex.I ∈ Price.uhp := by show 0 < Complex.I.im; simp
  have k := prop.halfPlane (d := 0) (m.poly_trace hz s).holoOn (n.poly_trace hw 0).holoOn
    ⟨_,hz0,m.complete _, n.complete _, nullRoute q c m n (traceAt_upper hz s hz0)
      (traceAt_upper hw 0 hz0) r⟩
    ⟨_,fun _ h => boundRoute q m n (traceAt_upper hz s h) (traceAt_upper hw 0 h) r⟩
    ⟨_,mem_cocountable.mp tr, fun _ h _ => edge q m n hz hw (not_not.mp h)⟩ _ hz0
  dsimp only [ψ] at k
  rw [traceAt_zero] at k
  intro p X Y hx hy
  exact k (cl.disp.high hx) (by simpa)

end OAI.NumberTheory.Langlands.Probe.Pencil

/-!
# Pencil descent
-/

namespace OAI.NumberTheory.Langlands.Probe.Pencil

open _root_.CategoryTheory Limits Filter Topology DG

set_option backward.isDefEq.lazyProjDelta false

variable {A T : DGCat.{0}} [Stable A]
  {B : DGCat.{1}} [Stable B] {i : Strict A B} {P : Price A.triCat}
  {ι κ : Type} [Fintype ι] [Fintype κ] {d : ι → ℕ} {e : κ → ℕ}
  {α : Pencil d T} {β : Pencil e T}
  {V : (ι → ℂ) → Price (cat ℚ d A).triCat}
  {W : (κ → ℂ) → Price (cat ℚ e A).triCat}
  {K : (cat ℚ d B).Obj ⥤ (cat ℚ e B).Obj}
  {z z' : ι → ℂ} {w w' : κ → ℂ}

private lemma gen_detect {X : B.Obj}
    (h : ∀ Y, ∀ f : i.obj Y ⟶ X, f = 0) (Y n) :
    Subsingleton (i.obj Y ⟶ B.triCat.shift X n) := by
  suffices ∀ n Y, ∀ f : i.obj Y ⟶ B.triCat.shift X n, f = 0 from
    ⟨fun _ _ => (this n Y _).trans (this n Y _).symm⟩
  refine TriCat.shift_ind (by rw [TriCat.shift_zero]; exact h) ?_
  intro j
  constructor
  · intro k Y
    obtain ⟨_,s⟩ := A.triCat.exists_loop Y
    exact ((s.map i.exact).hom_zero (B.triCat.susp_shift _ _)).mpr (k _)
  · intro k Y
    obtain ⟨_,s⟩ := A.triCat.exists_susp Y
    exact ((s.map i.exact).hom_zero (B.triCat.susp_shift _ _)).mp (k _)

private lemma Quiverful.thick (q : Quiverful i) (P : Price A.triCat) :
    B.triCat.Thick (InIm (C := A.triCat) i.h) where
  toStable := by have := q.ff.full; exact i.exact.stable_essImage
  retract := by
    rintro X Y r ⟨Z,⟨e⟩⟩
    exact q.inc.retract P.toCuts (r.i ≫ e.inv) (e.hom ≫ r.r) (by simp)

private abbrev recv (α : Pencil d T) (B : DGCat) [Stable B] :
    (T ⇉ B).triCat ⥤ (cat ℚ d B).triCat := (α.restrict B).h

omit [Fintype ι] in
private lemma commute (i : Strict A B) (α : Pencil d T) (X) :
    Nonempty ((win d i).obj ((recv α A).obj X) ≅
      (recv α B).obj ((i.post T.bar).h.obj X)) := by
  change Nonempty (((i.post _).comp (α.barMap.pull A)).obj X ≅ _)
  rw [i.post_pull]
  exact ⟨.refl _⟩

variable [Stable T] {L : (cat ℚ d B).triCat ⥤ (T ⇉ B).triCat}

omit [Fintype ι] in
private lemma wide (q : Quiverful i) (P : Price A.triCat)
    (a : L ⊣ recv α B) (h : Generates α) :
    WideMonad (recv α A) (i.post T.bar).h (win d i) L (recv α B) where
  exact := (α.restrict A).exact
  inc := q.post _
  inc' := q.post _
  left := (α.restrict B).exact_left a
  right := (α.restrict B).exact
  comm := commute _ _
  adj := ⟨a⟩
  sums := by
    have := q.diag_coproducts T.bar
    exact natSumOver (q.pullR _) (α.restrict B).exact
  det := by
    intro X hx
    apply Diag.isZero_of_ob
    change Enh T B at X
    exact h _ (B.triCat.thick_zero.comap X.exact)
      (fun x => (vert B (corner d x)).exact.isZero hx)
  small := by
    rintro X ⟨Y,⟨e⟩⟩
    change Enh T B at X
    have k := h _ ((q.thick P).comap X.exact)
      (fun x => ⟨_,⟨(vert B (corner d x)).h.mapIso e⟩⟩)
    obtain ⟨Z,u,-⟩ := q.ff.lift X (fun x => (k x).choose)
      (fun x => (k x).choose_spec.some)
    exact ⟨Z,⟨u⟩⟩

private lemma disp_complete [Price.DiagPeakAPI] (m : Model d (tests ℚ d A) P V)
    (c : P.Complete) (hz : z ∈ upper) (h : Generates α)
    {Q} (u : Price.Display Q (V z) (recv α A)) :
    Q.Complete := by
  obtain ⟨s,k,_,b⟩ := m.recover_mass hz
  refine Price.Peaks.enh ?_ c (beam α) h ?_
  · exact Price.Peaks.finite (fun x : s => beam α x) k
      (fun X r hr y => by rw [← u.mass X]; exact b _ r hr (fun _ hx => y ⟨_,hx⟩))
  · intro x
    have a := u.mapBounded.trans (evaluation_bounded m.toView hz x)
    obtain ⟨t,g,l⟩ := a.phase
    exact ⟨⟨t,g,l⟩,a.mass⟩

variable [SubLine.PatchAPI.{1}] [Price.RelationAPI]

private lemma vanishL (q : Quiverful i) (c : P.Complete)
    (m : View d (tests ℚ d A) P V) (n : View e (tests ℚ e A) P W)
    (hz : z ∈ upper) (hw : w ∈ upper)
    {M} (s : Route (d := d) (e := d) i P M z z)
    (r : Route i P K z w) {p X Y} (hi : (V z).High p X) (lo : (W w).Low p Y)
    (j : ℕ) :
    ∀ f : K.obj (M.obj^[j] ((win d i).obj X)) ⟶ (win e i).obj Y, f = 0 := by
  induction j generalizing K with
  | zero => exact r.tone q c m n hz hw hi (by simpa)
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih (K := M ⋙ K) (s.comp r)

private lemma vanishR (q : Quiverful i) (c : P.Complete)
    (m : View d (tests ℚ d A) P V) (n : View e (tests ℚ e A) P W)
    (hz : z ∈ upper) (hw : w ∈ upper)
    {M} (s : Route (d := e) (e := e) i P M w w)
    (r : Route i P K z w) {p X Y} (hi : (V z).High p X) (lo : (W w).Low p Y)
    (j : ℕ) :
    ∀ f : M.obj^[j] (K.obj ((win d i).obj X)) ⟶ (win e i).obj Y, f = 0 := by
  induction j generalizing K with
  | zero => exact r.tone q c m n hz hw hi (by simpa)
  | succ j ih => exact ih (K := K ⋙ M) (r.comp s)

variable [Price.DiagPeakAPI]

private lemma concerto (q : Quiverful i) (h : At α z) (c : P.Complete)
    (m : Model d (tests ℚ d A) P V) : Spotlight α z P (V z) := by
  obtain ⟨L,⟨a⟩⟩ := (show (recv α B).IsRightAdjoint from q.pullL _).exists_leftAdjoint
  have o := wide q P a h.generates
  have s : Route i P (L ⋙ recv α B) z z := route_kernel q.toThickened a h.linked
  constructor
  · suffices ∃ Q, Price.Display Q (V z) (recv α A) from
      this.imp fun _ u => ⟨disp_complete m c h.mem h.generates u,u⟩
    apply o.display
    rintro p X hi (_|j) ⟨Y,lo⟩
    · intro f
      obtain ⟨g,rfl⟩ := (o.inc'.bij (X := X) (Y := Y)).surjective f
      exact ((V z).orth hi lo g) ▸ o.inc'.exact.map_zero
    · exact vanishR q c m.toView m.toView h.mem h.mem s s hi lo j
  · intro κ _ e β w W l n hw X p hi
    obtain ⟨R,⟨b⟩⟩ := (show (recv β B).IsLeftAdjoint from q.pullR _).exists_rightAdjoint
    have r : Route i P (L ⋙ recv β B) z w := route_kernel q.toThickened a l
    exact o.cross_high (V z) (W w) (q.post _) (commute _ _) b
      ((β.restrict _).exact_right b) p p
      (fun _ _ u v => vanishL q c m.toView n.toView h.mem hw s r u v) X hi
  · intro κ _ e β w W l n hw X p lo
    obtain ⟨L',⟨b⟩⟩ := (show (recv β B).IsRightAdjoint from q.pullL _).exists_leftAdjoint
    have r : Route i P (L' ⋙ recv α B) w z := route_kernel q.toThickened b l
    refine o.cross_low (V z) (W w) (q.post _) (commute _ _) b p p ?_ X lo
    rintro Y hi j ⟨Z,k⟩
    exact vanishR q c n.toView m.toView hw h.mem s r hi k j

theorem concert [KanLaw] : PencilAPI where
  spotlight {T A} _ _ _ _ _ _ _ _ _ h c m := by
    obtain ⟨B,b,i,l,e,g⟩ := KanLaw.thicken A
    have q : Quiverful i := ⟨l,e,fun X k => g X (gen_detect k)⟩
    exact concerto q h c m

end OAI.NumberTheory.Langlands.Probe.Pencil
