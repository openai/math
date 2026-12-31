module

public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.NumberTheory.Langlands.AG.Higher.Loculus
public import OAI.NumberTheory.Langlands.AG.Equiv

/-!
# Geometric hypotheses and regular probes
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.LatticeModifications.Support
open Langlands.AG Higher Space _root_.CategoryTheory _root_.Topology
open scoped RatTopology

variable {k : Type} [Field k] {X Y Z W T : Space k}

/-- Function on rational points. -/
abbrev ptFn (f : X ⟶ Y) : X.BasePts → Y.BasePts := f.app

/-- Perfect equivalence, invariant in the choice of positive characteristic. -/
def Frosty (f : X ⟶ Y) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (_ : CharP k p) (_ : PerfectRing k p), PerfectEquiv p f

/-- An immersion into a proper space. -/
def Hullable [BM (Space k)] (X : Space k) : Prop :=
  ∃ (P : Space k) (_ : Good P) (j : X ⟶ P), Immersion j ∧ UniversallyClosed (toPt P)

/-- Geometry package for good spaces: perfected models and probes. -/
class Fog (k : Type) [Field k] [BM (Space k)] : Prop where
  plot : PlotAPI k
  qp (X : Space k) [QP X] : Good X
  hull (X : Space k) [QP X] : Hullable X
  probe {X : Space k} : PerfectQP X → Good X
  photo (X : Space k) [Good X] :
    ∃ (M : Space k) (f : M ⟶ X), PerfectQP M ∧ Frosty f ∧ Hullable M ∧ Separated (toPt M)
  snow {X Y : Space k} [Good X] [Good Y] {f : X ⟶ Y} :
    Frosty f → IsHomeomorph (ptFn f)
  lift {X Y T : Space k} [Good X] [Good Y] {f : X ⟶ Y} :
    Frosty f → PerfectQP T → ∀ a : T ⟶ Y, ∃ b, b ≫ f = a
  detect {T Y : Space k} [Good Y] {f g : T ⟶ Y} :
    PerfectQP T → ptFn f = ptFn g → f = g

attribute [scoped instance] Fog.plot

/-- Pair point; keeps `BasePts` syntactically visible at products. -/
abbrev duo (x : X.BasePts) (y : Y.BasePts) : (X ×ₛ Y).BasePts := (x, y)

/-- Regularity tested by perfect probes. In our setting every lc subset can itself
be parameterized by such a probe, so regularity implies (universal) continuity there. -/
structure Pol (s : Set X.BasePts) (f : X.BasePts → Y.BasePts) : Prop where
  eval {D : Space k} : PerfectQP D → ∀ a : D ⟶ X, (∀ x, ptFn a x ∈ s) →
    ∃ b : D ⟶ Y, ∀ x, ptFn b x = f (ptFn a x)

variable {s u : Set X.BasePts} {t : Set Y.BasePts} {f f' : X.BasePts → Y.BasePts}
  {g : Y.BasePts → Z.BasePts}

namespace Pol

lemma mono (h : Pol s f) (hu : u ⊆ s) : Pol u f :=
  ⟨fun p a ha => h.eval p a fun x => hu (ha x)⟩

lemma sub (h : Pol Set.univ f) : Pol s f :=
  h.mono (Set.subset_univ _)

lemma congr (h : Pol s f) (e : Set.EqOn f' f s) : Pol s f' := by
  constructor
  intro _ p a ha
  obtain ⟨b, hb⟩ := h.eval p a ha
  exact ⟨b, fun x => (hb x).trans (e (ha x)).symm⟩

lemma of (v : X ⟶ Y) : Pol s (ptFn v) :=
  ⟨fun _ a _ => ⟨a ≫ v, fun _ => rfl⟩⟩

lemma self (s : Set X.BasePts) : Pol s (fun x => x) :=
  Pol.of (𝟙 X)

lemma after (hy : Pol t g) (hx : Pol s f) (m : Set.MapsTo f s t) :
    Pol s (fun x => g (f x)) := by
  constructor
  intro _ p a ha
  obtain ⟨b, hb⟩ := hx.eval p a ha
  obtain ⟨c, hc⟩ := hy.eval p b fun x => (hb x).symm ▸ m (ha x)
  exact ⟨c, fun x => (hc x).trans (congrArg g (hb x))⟩

lemma comp (hy : Pol Set.univ g) (hx : Pol s f) :
    Pol s (fun x => g (f x)) :=
  hy.after hx (fun _ _ => trivial)

lemma post (hx : Pol s f) (v : Y ⟶ Z) : Pol s (fun x => ptFn v (f x)) :=
  (Pol.of v).comp hx

lemma pair (hx : Pol s f) {j : X.BasePts → Z.BasePts} (hy : Pol s j) :
    Pol s (fun x => duo (f x) (j x)) := by
  constructor
  intro _ p a ha
  obtain ⟨b, hb⟩ := hx.eval p a ha
  obtain ⟨c, hc⟩ := hy.eval p a ha
  exact ⟨prod.lift b c, fun x => Prod.ext (hb x) (hc x)⟩

lemma one {v : X.BasePts → (Y ×ₛ Z).BasePts} (h : Pol s v) :
    Pol s (fun x => ((v x).1 : Y.BasePts)) :=
  h.post prod.fst

lemma two {v : X.BasePts → (Y ×ₛ Z).BasePts} (h : Pol s v) :
    Pol s (fun x => ((v x).2 : Z.BasePts)) :=
  h.post prod.snd

lemma fst {u : Set (X ×ₛ Y).BasePts} : Pol u (fun z => (z.1 : X.BasePts)) :=
  Pol.of prod.fst

lemma snd {u : Set (X ×ₛ Y).BasePts} : Pol u (fun z => (z.2 : Y.BasePts)) :=
  Pol.of prod.snd

lemma const (y : Y.BasePts) : Pol s (fun _ => y) :=
  (Pol.of (baseConst X y)).congr fun _ _ => (baseConst_base ..).symm

variable [BM (Space k)] [Fog k]

lemma of_patch {v : Set Y.BasePts} {j : Z ⟶ Y} (hj : Patch j v)
    {f : X.BasePts → Z.BasePts} (h : Pol s (fun x => ptFn j (f x))) : Pol s f := by
  constructor
  intro D p a ha
  obtain ⟨b, hb⟩ := h.eval p a ha
  have := Fog.probe p
  obtain ⟨c, hc⟩ := hj.lifts b fun x => show ptFn b x ∈ _ from (hb x).symm ▸ hj.mem _
  refine ⟨c, fun x => hj.inj ?_⟩
  exact (congrArg (fun v => ptFn v x) hc).trans (hb x)

lemma of_frosty [Good Y] [Good Z] {j : Z ⟶ Y} (hj : Frosty j)
    {f : X.BasePts → Z.BasePts} (h : Pol s (fun x => ptFn j (f x))) : Pol s f := by
  constructor
  intro D p a ha
  obtain ⟨b, hb⟩ := h.eval p a ha
  obtain ⟨c, hc⟩ := Fog.lift hj p b
  refine ⟨c, fun x => (Fog.snow hj).injective ?_⟩
  exact (congrArg (fun v => ptFn v x) hc).trans (hb x)

lemma of_pb [Good W] {a : Y ⟶ W} {b : Z ⟶ W}
    {f : X.BasePts → (pb a b).BasePts}
    (h : Pol s (fun x => ptFn (pb.fst a b) (f x)))
    (k : Pol s (fun x => ptFn (pb.snd a b) (f x))) : Pol s f := by
  constructor
  intro D p u hu
  obtain ⟨v, hv⟩ := h.eval p u hu
  obtain ⟨w, hw⟩ := k.eval p u hu
  have q : v ≫ a = w ≫ b := Fog.detect p (funext fun x => by
    rw [show ptFn (v ≫ a) x = ptFn a (ptFn v x) from rfl,
      show ptFn (w ≫ b) x = ptFn b (ptFn w x) from rfl, hv, hw]
    exact congrArg (fun e => ptFn e _) (pb.condition ..))
  exact ⟨pb.lift _ _ q, fun x => Subtype.ext (Prod.ext (hv x) (hw x))⟩

end Pol

variable [BM (Space k)] [Fog k]

/-- A probe for an lc subset. -/
structure Snapshot (s : Set X.BasePts) (j : Y ⟶ loc s) : Prop where
  probe : PerfectQP Y
  snow : Frosty j
  hull : Hullable Y
  sep : Separated (toPt Y)
  lc : IsLocallyClosed s

lemma snapshot [Good X] (hs : IsLocallyClosed s) : ∃ (Y : Space k) (j : Y ⟶ loc s), Snapshot s j := by
  have := loc_good hs
  obtain ⟨Y, j, h, p, i, a⟩ := Fog.photo (loc s)
  exact ⟨Y, j, h, p, i, a, hs⟩

namespace Snapshot

variable [Good X] {j : Y ⟶ loc s} (h : Snapshot s j)

def view (j : Y ⟶ loc s) : Y.BasePts → X.BasePts := ptFn (j ≫ co s)

include h

omit [Good X] in
lemma good : Good Y := Fog.probe h.probe

lemma emb : IsEmbedding (view j) := by
  have := loc_good h.lc
  have := h.good
  exact ((patch h.lc.cstr).emb h.lc).comp (Fog.snow h.snow).isEmbedding

lemma image : Set.range (view j) = s := by
  have := loc_good h.lc
  have := h.good
  change Set.range ((co s).app ∘ ptFn j) = s
  rw [Set.range_comp, (Fog.snow h.snow).surjective.range_eq, Set.image_univ,
    (patch h.lc.cstr).range h.lc]

lemma mem (y) : view j y ∈ s := h.image.subset (Set.mem_range_self _)

lemma pol {t : Set T.BasePts} {b : T.BasePts → Y.BasePts}
    (g : Pol t (fun x => view j (b x))) : Pol t b := by
  have := loc_good h.lc
  have := h.good
  exact g.of_patch (patch h.lc.cstr) |>.of_frosty h.snow

end Snapshot

lemma Pol.cont [Good X] (hf : Pol s f) (hs : IsLocallyClosed s) : ContinuousOn f s := by
  obtain ⟨D, j, h⟩ := snapshot hs
  obtain ⟨a, ha⟩ := hf.eval h.probe _ h.mem
  rw [← h.image, ← Set.image_univ, h.emb.isInducing.continuousOn_image_iff,
    ← (show ptFn a = f ∘ Snapshot.view j from funext ha)]
  exact (rat_app a).continuousOn

lemma Pol.continuous [Good X] (hf : Pol Set.univ f) : Continuous f :=
  continuousOn_univ.mp (hf.cont isOpen_univ.isLocallyClosed)

end OAI.NumberTheory.Langlands.LatticeModifications.Support

/-!
# Relative closedness
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Support
open Langlands.AG Higher Space _root_.CategoryTheory _root_.Topology
open scoped RatTopology

variable {k : Type} [Field k] {X Y Z W T : Space k}

section

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- Predicate relatively closed on a subset. -/
def Shut (s : Set A) (P : A → Prop) : Prop :=
  ∃ c : Set A, IsClosed c ∧ ∀ x ∈ s, P x ↔ x ∈ c

namespace Shut

variable {s s' : Set A} {P Q : A → Prop}

lemma of (s : Set A) {t : Set A} (h : IsClosed t) : Shut s (· ∈ t) :=
  ⟨t, h, fun _ _ => .rfl⟩

lemma mono (h : Shut s P) (le : s' ⊆ s) : Shut s' P := by
  obtain ⟨t, c, e⟩ := h
  exact ⟨t, c, fun x hx => e x (le hx)⟩

lemma congr (h : Shut s P) (e : ∀ x ∈ s, P x ↔ Q x) : Shut s Q := by
  obtain ⟨t, c, g⟩ := h
  exact ⟨t, c, fun x hx => (e x hx).symm.trans (g x hx)⟩

lemma all (h : ∀ x ∈ s, P x) : Shut s P :=
  ⟨_, isClosed_univ, fun x hx => iff_of_true (h x hx) trivial⟩

lemma nil (h : ∀ x ∈ s, ¬ P x) : Shut s P :=
  ⟨_, isClosed_empty, fun x hx => iff_of_false (h x hx) (Set.notMem_empty _)⟩

lemma and (h : Shut s P) (g : Shut s Q) : Shut s (fun x => P x ∧ Q x) := by
  obtain ⟨u, hc, e⟩ := h
  obtain ⟨v, gc, f⟩ := g
  exact ⟨_, hc.inter gc, fun x hx => and_congr (e x hx) (f x hx)⟩

lemma push (h : Shut s P) (g : Shut {x | x ∈ s ∧ P x} Q) : Shut s (fun x => P x ∧ Q x) := by
  obtain ⟨v, c, e⟩ := g
  exact (h.and (of s c)).congr fun x hx =>
    and_congr_right fun p => (e x ⟨hx, p⟩).symm

lemma lc (h : Shut s P) (hs : IsLocallyClosed s) :
    IsLocallyClosed {x | x ∈ s ∧ P x} := by
  obtain ⟨t, c, e⟩ := h
  rw [show {x | x ∈ s ∧ P x} = s ∩ t from Set.ext fun x => and_congr_right (e x)]
  exact hs.inter c.isLocallyClosed

lemma closed (h : Shut Set.univ P) : IsClosed {x | P x} := by
  obtain ⟨t, c, e⟩ := h
  rwa [show {x | P x} = t from Set.ext fun x => e x trivial]

lemma subtype : Shut s P ↔ IsClosed {x : s | P x} := by
  constructor
  · rintro ⟨t, c, e⟩
    rw [show {x : s | P x} = Subtype.val ⁻¹' t from Set.ext fun x => e x x.2]
    exact c.preimage continuous_subtype_val
  · rintro ⟨t, c, e⟩
    exact ⟨_, c.isClosed_compl, fun x hx =>
      not_not.symm.trans (not_congr (Set.ext_iff.mp e.symm ⟨x, hx⟩))⟩

lemma pre (h : Shut s P) {t : Set B} {f : B → A} (hf : ContinuousOn f t)
    (m : Set.MapsTo f t s) : Shut t (fun y => P (f y)) := by
  obtain ⟨u, c, e⟩ := h
  have k : Shut t (fun y => f y ∈ u) := subtype.mpr (c.preimage (continuousOn_iff_continuous_domRestrict.mp hf))
  exact k.congr fun y hy => (e _ (m hy)).symm

lemma glue (h : ∀ x ∈ s, ∃ u : Set A, IsOpen u ∧ x ∈ u ∧ Shut (s ∩ u) P) :
    Shut s P := by
  let t := {x | x ∈ s ∧ P x}
  refine ⟨closure t, isClosed_closure, fun x hx => ⟨fun p => subset_closure ⟨hx, p⟩, fun e => ?_⟩⟩
  obtain ⟨u, o, p, c, hc, k⟩ := h x hx
  exact (k x ⟨hx, p⟩).mpr (closure_minimal (s := u ∩ t)
    (fun y hy => (k y ⟨hy.2.1, hy.1⟩).mp hy.2.2) hc (o.inter_closure ⟨p, e⟩))

end Shut
end

variable {s : Set X.BasePts} {t : Set Y.BasePts}

/-- Zone over s. -/
def zone (s : Set X.BasePts) (Y : Space k) : Set (X ×ₛ Y).BasePts :=
  {p | p.1 ∈ s}

lemma zone_lc (h : IsLocallyClosed s) (Y : Space k) : IsLocallyClosed (zone s Y) :=
  h.preimage (rat_app prod.fst)

lemma cross_lc (h : IsLocallyClosed s) (g : IsLocallyClosed t) :
    IsLocallyClosed (cross s t) :=
  (h.preimage (rat_app prod.fst)).inter (g.preimage (rat_app prod.snd))

variable {f g : X.BasePts → Y.BasePts}

lemma Pol.zone_pre (hf : Pol s f) (Z : Space k) :
    Pol (zone s Z) (fun p => f p.1) :=
  hf.after .fst (fun _ => id)

variable [BM (Space k)] [Fog k]

lemma Shut.pol [Good X] {P : Y.BasePts → Prop} (h : Shut t P)
    (hf : Pol s f) (hs : IsLocallyClosed s)
    (m : Set.MapsTo f s t) :
    Shut s (fun x => P (f x)) :=
  h.pre (hf.cont hs) m

lemma Pol.eq [Good X] [Good Y] (hf : Pol s f) (hg : Pol s g) (hs : IsLocallyClosed s) :
    Shut s (fun x => f x = g x) := by
  have h : IsClosed {q : (Y ×ₛ Y).BasePts | q.1 = q.2} := by
    convert (uc_closed (PlotAPI.diagonal Y)).isClosed_range using 1
    exact Set.ext fun q =>
      ⟨fun e => ⟨q.1, Prod.ext rfl e⟩, by rintro ⟨_, rfl⟩; rfl⟩
  exact (Shut.of Set.univ h).pol (hf.pair hg) hs (fun _ _ => trivial)

namespace Pol

variable [Good X] [Good Y]

omit [Good Y] in
lemma chart (hf : Pol s f) (hs : IsLocallyClosed s) :
    ∃ (D : Space k) (_ : Good D) (a : D ⟶ X) (b : D ⟶ Y),
      IsEmbedding (ptFn a) ∧ Set.range (ptFn a) = s ∧ ptFn b = f ∘ ptFn a := by
  obtain ⟨D, j, h⟩ := snapshot hs
  obtain ⟨b, e⟩ := hf.eval h.probe _ h.mem
  exact ⟨D, h.good, _, b, h.emb, h.image, funext e⟩

lemma image_c (hf : Pol s f) (hs : IsLocallyClosed s) {u} (h : IsConstructible u)
    (le : u ⊆ s) : IsConstructible (f '' u) := by
  obtain ⟨D, _, a, b, -, r, e⟩ := hf.chart hs
  have c := c_image b (c_pre a h)
  change IsConstructible (ptFn b '' (ptFn a ⁻¹' u)) at c
  rwa [e, Set.image_comp, Set.image_preimage_eq_of_subset (r.symm ▸ le)] at c

lemma image (hf : Pol s f) (hs : IsLocallyClosed s) : IsConstructible (f '' s) :=
  hf.image_c hs hs.cstr Set.Subset.rfl

omit [Good Y] in
lemma pre_c (hf : Pol s f) (hs : IsLocallyClosed s) (h : IsConstructible t) :
    IsConstructible (s ∩ f ⁻¹' t) := by
  obtain ⟨D, _, a, b, -, r, e⟩ := hf.chart hs
  have c := c_image a (c_pre b h)
  change IsConstructible (ptFn a '' (ptFn b ⁻¹' t)) at c
  rwa [e, Set.preimage_comp, Set.image_preimage_eq_inter_range, r, Set.inter_comm] at c

lemma wt_le (hf : Pol s f) (hs : IsLocallyClosed s) :
    wt (f '' s) ≤ wt s := by
  obtain ⟨D, _, a, b, i, r, e⟩ := hf.chart hs
  rw [← r, ← Set.image_univ, ← Set.image_comp, ← e]
  exact (wt_image b _).trans_eq
    (wt_inj a isOpen_univ.cstr i.injective.injOn).symm

lemma wt_eq (hf : Pol s f) (hs : IsLocallyClosed s) (inj : Set.InjOn f s) :
    wt (f '' s) = wt s := by
  obtain ⟨D, _, a, b, i, r, e⟩ := hf.chart hs
  have j : Function.Injective (ptFn b) := by
    rw [e]
    intro x y p
    exact i.injective (inj (r.subset (Set.mem_range_self x))
      (r.subset (Set.mem_range_self y)) p)
  rw [← r, ← Set.image_univ, ← Set.image_comp, ← e]
  exact (wt_inj b isOpen_univ.cstr j.injOn).trans
    (wt_inj a isOpen_univ.cstr i.injective.injOn).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Support.Pol

/-!
# Wide-set geometry and boundaries
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Support
open Langlands.AG Higher Space _root_.CategoryTheory _root_.Topology
open scoped RatTopology

variable {k : Type} [Field k] {X Y Z W T : Space k}
variable [BM (Space k)] [Fog k]

open TopologicalSpace Filter

variable [Good X] [Good Y] {s : Set X.BasePts}

lemma descent : WellFounded (fun (s t : Set X.BasePts) => closure s ⊂ closure t) :=
  InvImage.wf (fun s => (⟨closure s, isClosed_closure⟩ : Closeds X.BasePts)) wellFounded_lt

omit [BM (Space k)] [Fog k] [Good X] [Good Y] in
lemma drop {A : Type*} [TopologicalSpace A] {s t c : Set A}
    (le : t ⊆ s) (hc : IsClosed c) (ht : t ⊆ c) (ne : ¬ s ⊆ c) :
    closure t ⊂ closure s :=
  ⟨closure_mono le, fun g => ne (subset_closure.trans (g.trans (closure_minimal ht hc)))⟩

lemma edge (h : IsConstructible s) (n : s.Nonempty) : wt (closure s \ s) < wt s := by
  induction s using (descent (X := X)).induction with
  | h s ih =>
    by_cases i : IsPreirreducible s
    · have g := wide_full i.closure h subset_closure (wt_closure _).le
      exact (g (n.mono subset_closure)).trans_le (wt_closure _).le
    rw [isPreirreducible_iff_isClosed_union_isClosed] at i
    push Not at i
    obtain ⟨a, b, ca, cb, u, na, nb⟩ := i
    have e : s = (s ∩ a) ∪ (s ∩ b) := Set.ext fun x => by
      simp only [Set.mem_union, Set.mem_inter_iff, ← and_or_left]
      exact ⟨fun h => ⟨h, u h⟩, And.left⟩

    have l {c} (cc : IsClosed c) (nc : ¬ s ⊆ c) :
        wt (closure (s ∩ c) \ s) < wt s := by
      rcases (s ∩ c).eq_empty_or_nonempty with ec|ne
      · rw [ec, closure_empty, Set.empty_sdiff, wt_empty]
        exact bot_lt_iff_ne_bot.mpr (wt_bot.not.mpr n.ne_empty)
      exact (wt_mono (Set.sdiff_subset_sdiff_right Set.inter_subset_left)).trans_lt
        ((ih _ (drop Set.inter_subset_left cc Set.inter_subset_right nc)
          (h.inter cc.cstr) ne).trans_le (wt_mono Set.inter_subset_left))
    rw [show closure s = _ from congrArg closure e,
      closure_union, Set.union_sdiff_distrib, wt_union]
    exact max_lt (l ca na) (l cb nb)

lemma wt_part_finite {r : Set (X ×ₛ Y).BasePts} (cr : IsConstructible r)
    (le : r ⊆ zone s Y) (fin : ∀ x ∈ s, (part r x).Finite) :
    wt r ≤ wt s := by
  refine (fiber_upper prod.fst cr 0 ?_).trans ?_
  · rintro _ ⟨p, h, rfl⟩
    rw [wt_part cr]
    exact wt_finite.mpr (fin _ (le h))
  · rw [add_zero]
    exact wt_mono (Set.image_subset_iff.mpr le)

lemma edge_avoid {r : Set (X ×ₛ Y).BasePts} (cr : IsConstructible r)
    (le : r ⊆ zone s Y) (fin : ∀ x ∈ s, (part r x).Finite) :
    ∀ᶠ x in wide s, ∀ y, duo x y ∈ closure r → duo x y ∈ r := by
  rcases r.eq_empty_or_nonempty with e|n
  · simp [e]
  have h := (wt_image prod.fst _).trans_lt
    ((edge cr n).trans_le (wt_part_finite cr le fin))
  filter_upwards [wide_avoid h] with x hx y p
  exact by_contra fun q => hx ⟨duo x y, ⟨p, q⟩, rfl⟩

lemma dense_wide {t} (h : IsPreirreducible s) (ct : IsConstructible t)
    (le : t ⊆ s) (de : s ⊆ closure t) : t ∈ wide s :=
  wide_full h ct le ((wt_mono de).trans (wt_closure _).le)

lemma hit {t : Set X.BasePts} (n : s.Nonempty) (h : t ∈ wide s) :
    (s ∩ t).Nonempty :=
  letI := wide_ne n
  Filter.nonempty_of_mem (inter_mem (wide_self s) h)

lemma cross_preirreducible {t : Set Y.BasePts} (hx : IsPreirreducible s)
    (hy : IsPreirreducible t) : IsPreirreducible (cross s t) := by
  rintro a b oa ob ⟨⟨x, y⟩, ⟨sx, ty⟩, p⟩ ⟨⟨z, w⟩, ⟨sz, tw⟩, q⟩
  obtain ⟨c, hc, ca, cb⟩ := hx _ _
    (oa.preimage (((Pol.self _).pair (.const y)).continuous))
    (ob.preimage (((Pol.self _).pair (.const w)).continuous))
    ⟨x, sx, p⟩ ⟨z, sz, q⟩
  have f : Continuous (duo c : Y.BasePts → _) :=
    ((Pol.const c).pair (.self _)).continuous
  obtain ⟨d, hd, da, db⟩ := hy _ _ (oa.preimage f) (ob.preimage f) ⟨y, ty, ca⟩ ⟨w, tw, cb⟩
  exact ⟨duo c d, ⟨hc, hd⟩, da, db⟩

lemma cross_irreducible {t : Set Y.BasePts} (hx : IsIrreducible s)
    (hy : IsIrreducible t) : IsIrreducible (cross s t) :=
  ⟨hx.1.prod hy.1, cross_preirreducible hx.2 hy.2⟩

omit [BM (Space k)] [Fog k] [Good X] in
lemma clump {u : Set X.BasePts} (ir : IsPreirreducible s)
    (h : IsOpen u) (n : (s ∩ u).Nonempty) : s ⊆ closure (s ∩ u) := by
  intro x hx
  apply mem_closure_iff.mpr
  intro v hv xv
  obtain ⟨y, a, b, c⟩ := ir u v h hv n ⟨x, hx, xv⟩
  exact ⟨y, c, a, b⟩

lemma curve_thin (ix : IsPreirreducible (Set.univ : Set X.BasePts))
    (dx : Thin (Set.univ : Set X.BasePts) 1) {u : Set X.BasePts}
    (ne : ¬ Set.univ ⊆ closure u) : u.Finite := by
  rcases u.eq_empty_or_nonempty with e|n
  · simp [e]
  have h : wt u < wt Set.univ :=
    lt_of_not_ge (fun g => ne (wt_dense ix (Set.subset_univ _) g))
  obtain ⟨a, e⟩ := wt_int n
  rw [e] at h
  exact wt_finite.mp (e.le.trans <| WithBot.coe_le_coe.mpr
    (Int.le_of_lt_add_one (WithBot.coe_lt_coe.mp (h.trans_le dx))))

lemma wide_finite_sections (ix : IsIrreducible s)
    (iy : IsIrreducible (Set.univ : Set Y.BasePts))
    (dy : Thin (Set.univ : Set Y.BasePts) 1)
    {r : Set (X ×ₛ Y).BasePts} (c : IsConstructible r)
    (le : r ⊆ zone s Y) (ne : ∀ y, ¬ s ⊆ closure {x | duo x y ∈ r}) :
    ∀ᶠ x in wide s, (part r x).Finite := by
  let u := cross s (Set.univ : Set Y.BasePts)
  have hu := cross_irreducible ix iy
  have f (y : Y.BasePts) := ((Pol.self (X := X) _).pair (.const y)).continuous
  have nondense : ¬ u ⊆ closure r := by
    intro h
    obtain ⟨v, vv, o, k⟩ := wide_open (dense_wide hu.2 c
      (fun _ h => ⟨le h, trivial⟩) h)
    obtain ⟨⟨x, y⟩, ⟨hx, -⟩, hv⟩ := hit hu.1 vv
    apply ne y
    exact (clump ix.2 (o.preimage (f y)) ⟨x, hx, hv⟩).trans
      (closure_mono fun z h => k _ ⟨⟨h.1, trivial⟩, h.2⟩)
  obtain ⟨⟨x, y⟩, ⟨hx, -⟩, h⟩ := Set.not_subset.mp nondense
  filter_upwards [wide_window ix.2
    (isClosed_closure.isOpen_compl.preimage (f y)) ⟨x, hx, h⟩] with z hz
  refine curve_thin iy.2 dy fun d => hz ?_
  have g := ((Pol.const z).pair (.self (X := Y) _)).continuous
  have t : closure (part r z) ⊆ duo z ⁻¹' closure r :=
    closure_minimal (fun _ h => subset_closure h) (isClosed_closure.preimage g)
  exact t (d trivial)

end OAI.NumberTheory.Langlands.LatticeModifications.Support
