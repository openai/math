module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Rig.RigCross
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.RigGeneric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Good.SpecUnique
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.Matches.ReversalEvalGap

/-!
# Reversing local tests on a rig

Tight window tests give tight cuts for fusion. This uses uniqueness of
specialization on the reverse side. Also compute evaluated lengths,
including for subwindows and subframes in the flat case.

-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Slot

open ArithmeticIntersections Arith
open scoped Ac

open FundamentalCurve

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {t : Terrain} {L : ℝ}

namespace Rig

variable (r : Rig t P Q L) {A B : ETape P L} {D E X X' Y Y' : t.Frame L}
  {p : Nat.Primes} {a b c d : ℝ}

namespace Lens

variable {r} (l : r.Lens p a b c d)

private lemma spec [IsDense S] (hv : P.Valid) :
    l.reflects.spec (P.spec p) = Q.spec p :=
  have := hv.spec (Set.mem_univ p)
  Specialization.Good.unique inferInstance (r.places.spec (Set.mem_univ p))

lemma tight [Ambient S] [IsDense S] [Fuse.FaceAPI] [Fuse.StabilityAPI]
    (s : r.Shines) (hab : a ≤ b) (hA : A.Valid) (hB : B.Valid) (Z : Box L)
    {V : Box L} {w : ℝ} {U : Sb (P.reduce p a b (A.S V w).obj)}
    (h : Tight A p w a b V U) :
    Fuse.WTight (r.dual A) (r.dual B) Z p c d V w
      (l.reflects.windowCut l.ad l.bc (A.S V w) U) := by
  have face := Fuse.FaceAPI.window (r.ready hA) (r.ready hB) Z p (l.ordered hab)
  induction h with
  | sp X x hx =>
    have := hA.places.spec (Set.mem_univ p)
    rw [PrimePlaces.sp, l.reflects.windowCut_sp, l.spec hA.places]
    exact face.sp_tight (Fuse.StabilityAPI.tight (r.ready hA) (r.ready hB) Z
      (r.fixed _ hx))
  | @cross i X Y x hc _ ih =>
    rw [← Turn.slice_straight l, Turn.slice_pull _ (Turn.straight _ (A.S X w)),
      s.cross hA _ l (l.cross hc), Turn.slice_straight]
    exact fun _ hh => (face.crossing (l.cross hc) _ hh).push_tight (ih hh)
  | inf _ _ i j =>
    rw [l.reflects.windowCut_inf]
    exact fun _ hh => (face.exp _ _ hh).exact_sup (i hh) (j hh)
  | sup _ _ i j =>
    rw [l.reflects.windowCut_sup]
    exact fun _ hh => (face.exp _ _ hh).exact_inf (i hh) (j hh)

/-- Reversed cut at rig width. -/
abbrev read (x : Test t A p) (X : t.Frame L) :
    Sb (Q.reduce p c d ((r.dual A).S X r.u).obj) :=
  l.reflects.windowCut l.ad l.bc (A.S X r.u) (x X r.u a b)

variable {x : Test t A p} {y : Test t B p} {α β : (P.place p).Eval → ℝ}

lemma slice_view (hab : a ≤ b) (hne : r.q ≠ p) (hx : Local x α) :
    (r.src A B D X).slice l
      ((r.wire.pin A B D X).view (P.place p) a b (x X 0 a b)) =
    Fuse.WF (r.dual A) (r.dual B) D p c d X r.u r.u (l.read x X) := by
  rw [Pin.view, Turn.slice_pull _ (r.dst A B X), Turn.win_reduce, turn_k, Turn.slice_pair,
    raw, AF.map_seq, Mor.seq_push]
  let w := Q.place p
  rw [← w.rgtMap_reduce c d ((r.dual B).T r.u) ((r.dual A).S X 0) ((r.dual A).S X r.u)]
  rw (transparency := .default) [w.rgtMap_push]
  unfold Fuse.WF read
  rw [← hx.away X hne r.pos.le hab, l.reflects.windowCut_pull]
  rfl

lemma slice_far (hab : a ≤ b) (hne : r.q ≠ p) (hy : Local y β) :
    (r.src A B D X).slice l
      ((r.wire.link A B D E X Y).far (P.place p) a b (y Y 0 a b)) =
    Fuse.wOther (r.dual A) (r.dual B) D E X Y r.u r.u p c d (l.read y Y) := by
  rw [Link.far, Turn.slice_pull _ (r.src B A E Y), Turn.win_reduce, turn_link,
    l.slice_view hab hne hy]
  rfl

lemma len_read (hab : a ≤ b) (hA : A.Valid) (hx : Local x α)
    {e : (P.place p).Eval} {f : (Q.place p).Eval} (m : l.reflects.Matches e f) :
    f.len (l.read x X).obj = (1 - α e) * ((b-a) * (A.mult * X.val.mass)) := by
  rw [read, m.len_windowCut, width, max_eq_left (sub_nonneg.mpr hab), hA.rankS,
    hx.eval _ _ _ hab]
  ring

lemma res (hab : a ≤ b) (hs : Flat x) (hle : X' ≤ X) :
    ((Q.reduce p c d).map ((r.dual A).res X X' r.u)).push (l.read x X) = l.read x X' := by
  rw [read, read, ← hs.res _ hle hab, l.reflects.windowCut_pull]
  rfl

lemma slide (hs : Flat x) {b' c'} (l' : r.Lens p a b' c' d) (ha : a ≤ b') (hb : b' ≤ b) :
    ((Q.place p).slide c d c' d ((r.dual A).S X r.u).obj).push (l.read x X) = l'.read x X := by
  rw [read, read, ← hs.pre _ _ ha hb,
    l.reflects.windowCut_pull_slide (had := l.ad) (hbc := l.bc) (ha := le_rfl) (hb := hb)]
  rfl

lemma suffix_len (hA : A.Valid) (hx : Local x α) (hs : Flat x) (hle : X' ≤ X)
    {e : (P.place p).Eval} {f : (Q.place p).Eval} (m : l.reflects.Matches e f)
    {c'} (hc : c ≤ c') (hd : c' ≤ d) :
    f.len (((Q.reduce p c' d).map ((r.dual A).res X X' r.u)).push
      (((Q.place p).slide c d c' d ((r.dual A).S X r.u).obj).push (l.read x X))).obj =
      ((1 - α e) * (A.mult * X'.val.mass)) * (d - c') := by
  have l' : r.Lens p a (-c') c' d := ⟨l.reflects, l.ad, by simp⟩
  have ha : a ≤ -c' := by linarith [l.ad]
  rw [l.slide hs l' ha (by linarith [l.bc]), l'.res ha hs hle,
    l'.len_read ha hA hx m, ← l'.duration]
  ring

private lemma balance_aux {t x y m n g A B : ℝ} (ht : t = m*n)
    (h : t*g - x - (B*m)*(A*(g*n)) ∈ Set.Icc 0 (t*g - y - (B*m)*(g*n))) :
    Balance (A*B) B (g*t) x y := by
  rw [Balance, mul_comm g, show A*B*(t*g) = (B*m)*(A*(g*n)) by rw [ht]; ring,
    show B*(t*g) = (B*m)*(g*n) by rw [ht]; ring]
  exact h

variable [Ambient S] [IsDense S] [Fuse.BridgeAPI] [Fuse.FaceAPI]
  [Fuse.StabilityAPI] [Fuse.ProductAPI]

lemma balance (s : r.Shines) (h : r.Setup A B D E X Y) (hne : r.q ≠ p)
    (hx : Local x α) (hy : Local y β) (hy' : Flat y) (hab : a ≤ b)
    {e : (P.place p).Eval} {f : (Q.place p).Eval} (m : l.reflects.Matches e f) :
    let U := (r.wire.pin A B D X).view (P.place p) a b (x X 0 a b)
    let W := (r.wire.link A B D E X Y).far (P.place p) a b (y Y 0 a b)
    Balance ((1 - α e)*(1 - β e)) (1 - β e) ((b-a)*(r.wire.pin A B D X).Q.rank)
      (e.len (U ⊔ W).obj) (e.len W.obj) := by
  have left : Fuse.WTight (r.dual A) (r.dual B) D p c d X r.u (l.read x X) :=
    l.tight s hab h.left h.right D (hx.tight _ _ hab)
  have right : Fuse.WTight (r.dual B) (r.dual A) E p c d Y r.u (l.read y Y) :=
    l.tight s hab h.right h.left E (hy.tight _ _ hab)
  have pair := Fuse.ProductAPI.window h.ready_left h.ready_right h.dual h.margin
    h.e h.d p (l.ordered hab)
  have bound := pair.bound left right f ((1 - β e)*(B.mult * D.val.mass)) (by
    intro z hlo hhi c' hc hd
    have hle : slideFrame D z ≤ Y := h.margin.shift_le hlo hhi
    rw [show D.val.shift z = (slideFrame D z).val from rfl,
      l.suffix_len h.right hy hy' hle m hc hd, slideMass])
  dsimp only at bound
  rw [← l.slice_far hab hne hy, ← l.slice_view hab hne hx, ← Turn.slice_sup,
    Turn.slice_len _ l m, Turn.slice_len _ l m, l.len_read hab h.left hx m,
    r.slot_rank, h.left.rankS, l.duration, width, max_eq_left (sub_nonneg.mpr hab)] at bound
  exact balance_aux (r.pin_good h.left h.right h.d X).rank bound

end Lens
end Rig

end OAI.NumberTheory.Langlands.GaloisReciprocity.Slot
