/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Flags.ViewLeak

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Pt

open NSA Growth HX
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}
variable {V W U : (C.views g).Obj}
variable {P P' : V.Pt} {Q Q' : W.Pt} {R : U.Pt}
  {f f' : V.carrier ⟶ₕ W.carrier} {u : W.carrier ⟶ₕ U.carrier}

/-- Perfect pass. -/
def Entry (P : V.Pt) (f : V.carrier ⟶ₕ W.carrier) (Q : W.Pt) : Prop :=
  P.leak f Q = 0

theorem entry_iff : P.Entry f Q ↔ P.leak f Q = 0 := Iff.rfl

namespace Entry

theorem leak (h : P.Entry f Q) : P.leak f Q = 0 := h
theorem of_le (h : P.leak f Q ≤ 0) : P.Entry f Q :=
  le_antisymm h (leak_nonneg ..)

theorem mono (h : P.Entry f Q) (l : P' ≤ P) (r : Q ≤ Q') : P'.Entry f Q' :=
  of_le ((leak_mono _ l r).trans h.leak.le)

theorem left (h : P.Entry f Q) (l : P' ≤ P) : P'.Entry f Q := h.mono l le_rfl
theorem right (h : P.Entry f Q) (r : Q ≤ Q') : P.Entry f Q' := h.mono le_rfl r

@[simp] theorem id_iff : P.Entry (Hom.id _) P' ↔ P ≤ P' := by simp [Entry]
theorem id : P.Entry (Hom.id _) P := id_iff.mpr le_rfl

@[simp] theorem zero : P.Entry 0 Q := leak_zero ..
@[simp] theorem const (a : g.R) : (V.const a).Entry f (W.const a) := leak_const ..
theorem neg (h : P.Entry f Q) : P.Entry (-f) Q := by simpa [Entry]

theorem shift (h : P.Entry f Q) (a : g.R) :
    (P.shift a).Entry f (Q.shift a) := by simpa [Entry]

theorem leak_add_le (h : P.Entry f Q) : P.leak (f + f') Q ≤ P.leak f' Q := by
  simpa only [h.leak, zero_add] using leak_add P f Q f'

theorem add (h : P.Entry f Q) (k : P.Entry f' Q) : P.Entry (f + f') Q :=
  of_le (h.leak_add_le.trans k.leak.le)

theorem sub (h : P.Entry f Q) (k : P.Entry f' Q) : P.Entry (f - f') Q := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem leak_comp_le (h : P.Entry f Q)
    (e : V.unit = W.unit := by rfl) :
    P.leak (u.comp f) R ≤ Q.leak u R := by
  simpa only [h.leak, zero_add] using leak_comp P f Q u R e

theorem comp (h : P.Entry f Q) (k : Q.Entry u R) (e : V.unit = W.unit := by rfl) :
    P.Entry (u.comp f) R :=
  of_le ((h.leak_comp_le e).trans k.leak.le)

private theorem sort (h : P.Entry f Q) (k : P'.Entry f Q') :
    (P ⊓ P').Entry f (Q ⊓ Q') ∧ (P ⊔ P').Entry f (Q ⊔ Q') := by
  have d := leak_sort P f Q P' Q'
  rw [h.leak, k.leak, add_zero] at d
  exact ⟨of_le ((le_add_of_nonneg_right (leak_nonneg ..)).trans d),
    of_le ((le_add_of_nonneg_left (leak_nonneg ..)).trans d)⟩

theorem sup (h : P.Entry f Q) (k : P'.Entry f Q') :
    (P ⊔ P').Entry f (Q ⊔ Q') := (h.sort k).2

theorem inf (h : P.Entry f Q) (k : P'.Entry f Q') :
    (P ⊓ P').Entry f (Q ⊓ Q') := (h.sort k).1

theorem sup_left (h : P.Entry f Q) (k : P'.Entry f Q) :
    (P ⊔ P').Entry f Q := by simpa using h.sup k

theorem inf_right (h : P.Entry f Q) (k : P.Entry f Q') :
    P.Entry f (Q ⊓ Q') := by simpa using h.inf k

end Entry

theorem leak_left_le (l : P' ≤ P) :
    P.leak f Q ≤ P.tr - P'.tr + P'.leak f Q := by
  refine (leak_triangle P f Q P' Q).trans ?_
  rw [owe_eq,shift_zero,sup_eq_left.mpr l]; simp

theorem leak_right_le (l : Q ≤ Q') :
    P.leak f Q ≤ P.leak f Q' + (Q'.tr - Q.tr) := by
  refine (leak_triangle P f Q P Q').trans ?_
  rw [owe_eq Q',shift_zero,sup_eq_left.mpr l]; simp

/-- Canonical push, specified by optimal trace. -/
private structure Push (P : V.Pt) (f : V.carrier ⟶ₕ W.carrier) (Q S : W.Pt) : Prop where
  le : Q ≤ S
  entry : P.Entry f S
  tr : S.tr - Q.tr = P.leak f Q

private theorem Push.le_iff {S : W.Pt} (h : Push P f Q S) :
    S ≤ Q' ↔ P.Entry f Q' ∧ Q ≤ Q' := by
  refine ⟨fun l => ⟨h.entry.right l,h.le.trans l⟩, ?_⟩
  rintro ⟨e,l⟩
  have i := leak_right_le (P := P) (f := f) (le_inf h.le l)
  rw [← h.tr, (h.entry.inf_right e).leak, zero_add, sub_le_sub_iff_right] at i
  exact inf_eq_left.mp (eq_of_le_of_tr_ge inf_le_left i)

private theorem Push.uniq {S : W.Pt} (h : Push P f Q S) (k : Push P f Q Q') :
    S = Q' :=
  le_antisymm (h.le_iff.mpr ⟨k.entry,k.le⟩) (k.le_iff.mpr ⟨h.entry,h.le⟩)

variable {X : V.carrier.Flag} {Y : W.carrier.Flag}

private theorem push_rep (x : V.Projects X P) (y : W.Projects Y Q)
    (e : V.unit = W.unit) :
    Push P f Q (W.project _ (x.fits.feed y.fits f)) := by
  have z := W.projects_project _ (x.fits.feed y.fits f)
  exact ⟨y.le z (X.le_feed f Y),
    (x.leak f z).eq (Obj.reads_zero _) (X.via_feed f Y).leak,
    (z.tr.sub y.tr).eq ((x.leak_left f y e).move W e.symm) (X.leak_tr f Y).symm⟩

/-- Grow Q to admit f from P. -/
def feed (P : V.Pt) (f : V.carrier ⟶ₕ W.carrier) (Q : W.Pt)
    (_e : V.unit = W.unit) : W.Pt :=
  W.project _ (P.lift_raw.choose_spec.fits.feed Q.lift_raw.choose_spec.fits f)

variable (e : V.unit = W.unit)

private theorem feed_spec : Push P f Q (P.feed f Q e) :=
  push_rep P.lift_raw.choose_spec Q.lift_raw.choose_spec e

theorem feed_le : P.feed f Q e ≤ Q' ↔ P.Entry f Q' ∧ Q ≤ Q' :=
  (feed_spec e).le_iff

theorem le_feed : Q ≤ P.feed f Q e := (feed_spec e).le
theorem entry_feed : P.Entry f (P.feed f Q e) := (feed_spec e).entry

theorem tr_feed :
    (P.feed f Q e).tr - Q.tr = P.leak f Q := (feed_spec e).tr

theorem _root_.OAI.NumberTheory.RankCircuits.Arena.Obj.Projects.feed
    (x : V.Projects X P) (f : V.carrier ⟶ₕ W.carrier) (y : W.Projects Y Q) :
    W.Projects (X.feed f Y) (P.feed f Q e) :=
  ⟨x.fits.feed y.fits f, (push_rep x y e).uniq (feed_spec e)⟩

theorem project_feed {hx : X.Fits g} {hy : Y.Fits g} :
    (V.project X hx).feed f (W.project Y hy) e =
      W.project _ (hx.feed hy f) :=
  ((V.projects_project X hx).feed e f (W.projects_project Y hy)).eq.symm

@[legal] theorem legal_feed : Legal (@feed G g κ C) := by
  legal_intro I v lv w lw p lp f lf q lq e le
  obtain ⟨x,lx,hx,rfl⟩ := Obj.projects lp.asLegal
  obtain ⟨y,ly,hy,rfl⟩ := Obj.projects lq.asLegal
  simp only [project_feed]
  legal

theorem feed_right (l : Q ≤ Q') :
    P.feed f Q' e = P.feed f Q e ⊔ Q' :=
  le_antisymm
    ((feed_le e).mpr ⟨(entry_feed e).right le_sup_left,le_sup_right⟩)
    (sup_le ((feed_le e).mpr ⟨entry_feed e,l.trans (le_feed e)⟩) (le_feed e))

theorem feed_feed (e' : W.unit = U.unit) :
    (P.feed f Q e).feed u R e' =
      P.feed (u.comp f) (Q.feed u R e') (e.trans e') := by
  obtain ⟨X,x⟩ := P.lift_raw
  obtain ⟨Y,y⟩ := Q.lift_raw
  obtain ⟨Z,z⟩ := R.lift_raw
  have id : (X.feed f Y).feed u Z = X.feed (u.comp f) (Y.feed u Z) := by
    ext1; simp [Hom.image_sup, Hom.image_comp, sup_assoc]
  exact ((x.feed e f y).feed e' u z).uniq (id.symm ▸ x.feed (e.trans e') _ (y.feed e' u z))

theorem feed_entry (e' : W.unit = U.unit) :
    (P.feed f Q e).Entry u R ↔ P.Entry (u.comp f) R ∧ Q.Entry u R := by
  have h := congrArg (· ≤ R) (feed_feed (P := P) (Q := Q) (f := f) (u := u) (R := R) e e')
  simpa only [feed_le, le_refl, and_true] using Iff.of_eq h

theorem feed_stable {s : V.carrier ⟶ₕ V.carrier} {t : W.carrier ⟶ₕ W.carrier}
    (hs : P.Entry s P) (ht : Q.Entry t Q)
    (square : t.comp f = f.comp s) :
    (P.feed f Q e).Entry t (P.feed f Q e) := by
  rw [feed_entry e rfl, square]
  exact ⟨hs.comp (entry_feed e), ht.right (le_feed e)⟩

include e in
/-- Routing into all means routing into their meet. -/
theorem Entry.of_isGLB {t : Set W.Pt} (k : IsGLB t Q)
    (h : ∀ A ∈ t, P.Entry f A) : P.Entry f Q :=
  (entry_feed e).right
    (k.2 (show P.feed f Q e ∈ lowerBounds t from
      fun A d => (feed_le e).mpr ⟨h A d, k.1 d⟩))

end OAI.NumberTheory.RankCircuits.Arena.Pt
