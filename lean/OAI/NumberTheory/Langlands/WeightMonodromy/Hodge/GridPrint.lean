module

public import OAI.NumberTheory.Langlands.GridPaste
public import OAI.NumberTheory.Langlands.Crew
public import OAI.NumberTheory.Langlands.EN.Patchbay.Writes
import OAI.NumberTheory.Langlands.EN.Patchbay.Chart

/-! # Writing matrices

A horizontal matrix is printed by a finite-label function sequence if its action on the
whole grid agrees with the dual of these approximate maps. Rules for composing,
especially placing inside a bigger grid.

If printed by a zipper sequence, a matrix reading at a width station is the limit
of lines for the corresponding pieces. Thus grade compatibility across stations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Crew.Station

open EN Sight _root_.Filter PageMatrix
open scoped Ac _root_.Topology

variable [Env] {p : ℕ} [Fact p.Prime]
  {B : Blocks p} {t : Run} {J : ℕ} {C : Crew B t J} {w : ℕ → PosReal}
  (S : C.Station w) [PatchTheorem]

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

abbrev Writes (g : ∀ n, t.UnitCell p n → t.UnitCell p n) (r : S.R₀) :=
  S.bay.Writes S.scalar S.scalar g r

def Print (g : ∀ n, t.Grid p I n → t.Grid p I n) (m : Matrix I I S.R₀) : Prop :=
  S.bay.Writes (S.grid I) (S.grid I) g (S.actor I m)

lemma writes_incl (i : I) :
    S.bay.Writes S.scalar (S.grid I) (fun _ x => x i) ((S.gridOn I).incl i) := by
  rw [gridOn, Patchbay.liftOn_incl]
  exact Patchbay.Writes.lift S.bay S.scalar (S.grid I)
    (fun n => ⟨Pi.evalAddMonoidHom (fun _ => t.UnitCell p n) i, trivial⟩)

lemma writes_proj (i : I) :
    S.bay.Writes (S.grid I) S.scalar
      (fun _ x => Pi.single i x : ∀ n, t.UnitCell p n → t.Grid p I n)
      ((S.gridOn I).proj i) := by
  rw [gridOn, Patchbay.liftOn_proj]
  exact Patchbay.Writes.lift S.bay (S.grid I) S.scalar
    (fun n => ⟨.single (fun _ => t.UnitCell p n) i, trivial⟩)

omit [DecidableEq I] [DecidableEq K] in
lemma writes_grid_exact (g : ∀ n, t.Grid p K n →+ t.Grid p I n) :
    S.bay.Writes (S.grid I) (S.grid K) (fun n => g n)
      (S.bay.lift (S.grid I) (S.grid K) (fun n => (C.socket n).castMap (g n))) :=
  Patchbay.Writes.lift S.bay (S.grid I) (S.grid K) (fun n => ⟨g n, trivial⟩)

omit [PatchTheorem] in
lemma exists_writes {g} (hg : (t.film p).TinyDefect g) : ∃ r, S.Writes g r :=
  S.bay.exists_writes _ _ rfl hg

lemma exists_print {g : ∀ n, t.Grid p I n → t.Grid p I n}
    (hg : (t.film p).TinyDefect g) : ∃ m, S.Print g m := by
  obtain ⟨f, hf⟩ := S.bay.exists_writes (S.grid I) (S.grid I) rfl hg
  obtain ⟨m, rfl⟩ := (S.actor I).surjective f
  exact ⟨m, hf⟩

namespace Print

lemma one : S.Print (I := I) (fun _ x => x) 1 := by
  unfold Print
  rw [map_one]
  exact Patchbay.Writes.one ..

lemma zero : S.Print (I := I) (fun _ _ => 0) 0 := by
  unfold Print
  rw [map_zero]
  exact Patchbay.Writes.zero ..

variable {S} {g g' : ∀ n, t.Grid p I n → t.Grid p I n} {m m' : Matrix I I S.R₀}

lemma writes (h : S.Print g m) :
    S.bay.Writes (S.grid I) (S.grid I) g (S.actor I m) := h

lemma congr (h : S.Print g m) (hc : ∀ n x, g n x = g' n x) : S.Print g' m :=
  h.writes.congr hc

lemma eq (h : S.Print g m) (h' : S.Print g' m') (he : ∀ n x, g n x = g' n x) :
    m = m' := (S.actor I).injective (h.writes.eq h'.writes he)

lemma add (h : S.Print g m) (h' : S.Print g' m') :
    S.Print (fun n x => g n x + g' n x) (m + m') := by
  unfold Print
  rw [map_add]
  exact h.writes.add h'.writes

lemma sub (h : S.Print g m) (h' : S.Print g' m') :
    S.Print (fun n x => g n x - g' n x) (m - m') := by
  unfold Print
  rw [map_sub]
  exact h.writes.sub h'.writes

lemma mul (h : S.Print g m) (h' : S.Print g' m') :
    S.Print (fun n x => g' n (g n x)) (m * m') := by
  unfold Print
  rw [map_mul]
  exact h.writes.mul h'.writes

lemma idem (h : S.Print g m) (he : ∀ n x, g n (g n x) = g n x) : IsIdempotentElem m :=
  (h.mul h).eq h he

lemma single (i j : I) {u r} (hu : S.Writes u r) :
    S.Print (fun n x => Pi.single j (u n (x i))) (Matrix.single i j r) := by
  rw [Print, actor, BiproData.On.actor_single]
  exact (S.writes_proj j).seq (hu.seq (S.writes_incl i))

lemma diagonal {u : I → ∀ n, t.UnitCell p n → t.UnitCell p n} {r}
    (hu : ∀ i, S.Writes (u i) (r i)) :
    S.Print (fun n x i => u i n (x i)) (Matrix.diagonal r) := by
  rw [Print, actor, BiproData.On.actor_diagonal]
  exact (Patchbay.Writes.sum (t := Finset.univ)
    (fun i _ => (S.writes_proj i).seq ((hu i).seq (S.writes_incl i)))).congr
    (fun n x => Finset.univ_sum_single (fun i => u i n (x i)))

omit [Env] [PatchTheorem] [Fintype I] [Fintype K] in
lemma send_single {A : Type} [AddCommGroup A] (e : I ↪ K) (i) (x : A) :
    sendPort e (Pi.single i x) = (Pi.single (e i) x : K → A) := by
  funext k
  by_cases h : k ∈ Set.range e
  · obtain ⟨j, rfl⟩ := h
    simp [sendPort_apply, Pi.single_apply]
  · rw [sendPort_miss _ _ h, Pi.single_eq_of_ne (Ne.symm fun he => h ⟨_, he⟩)]

lemma paste (h : S.Print g m) (i j : I ↪ K) :
    S.Print (fun n x => sendPort j (g n (fetchPort i x))) (paste i j m) := by
  obtain ⟨s, hs⟩ : ∃ s, S.bay.Writes (S.grid K) (S.grid I) (fun _ => sendPort j) s :=
    ⟨_, S.writes_grid_exact _⟩
  obtain ⟨r, hr⟩ : ∃ r, S.bay.Writes (S.grid I) (S.grid K) (fun _ => fetchPort i) r :=
    ⟨_, S.writes_grid_exact _⟩
  rw [Print, actor, (S.gridOn K).actor_paste_route (S.gridOn I) i j m s _ r]
  · exact hs.seq (h.writes.seq hr)
  · exact fun a => ((S.writes_incl a).seq hr).unique (S.writes_incl (i a))
  · exact fun b => (hs.seq (S.writes_proj b)).eq (S.writes_proj (j b))
      (fun _ _ => send_single ..)

end Print

/-- A matrix printed by a sequence of zippers. -/
def Traces (z : ∀ n, Zipper (t.Grid p I n)) (m : Matrix I I S.R₀) : Prop :=
  S.Print (fun n => (z n).f) m

namespace Traces

lemma all : S.Traces (I := I) (fun _ => .all _) 1 := Print.one S

variable {S} {z : ∀ n, Zipper (t.Grid p I n)} {m : Matrix I I S.R₀}

lemma print (h : S.Traces z m) : S.Print (fun n => (z n).f) m := h

lemma idem (h : S.Traces z m) : IsIdempotentElem m :=
  h.print.idem (fun n => (z n).twice)

lemma compl (h : S.Traces z m) : S.Traces (fun n => (z n).compl) (1 - m) :=
  (Print.one S).sub h.print

lemma place (h : S.Traces z m) (i : I ↪ K) : S.Traces (fun n => (z n).place i) (paste i i m) :=
  h.print.paste i i

variable (I) (u : ∀ n, Zipper (t.UnitCell p n)) {r : S.R₀}

lemma diag (h : S.Writes (fun n => (u n).f) r) :
    S.Traces (I := I) (fun n => .array (fun _ => u n)) (diagConst r) :=
  Print.diagonal fun _ => h

variable {I}

lemma single (h : S.Writes (fun n => (u n).f) r) (i : I) :
    S.Traces (fun n => (u n).atCoord i) (Matrix.single i i r) :=
  Print.single i i h

end Traces

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Crew.Station

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

open EN _root_.Filter
open scoped _root_.Topology

namespace Zipper

variable {A : Type} [AddCommGroup A] [Finite A] (z : Zipper A)

def piece : Piece (.ofFinite A) (.ofFinite z.Part) :=
  ⟨.ofFinite z.compl.Part, ⟨z.equiv, trivial⟩⟩

lemma pos_piece : z.piece.pagePoint .pos = z.pos.point := rfl

lemma neg_piece : z.piece.pagePoint .neg = z.neg.negPoint := rfl

lemma piece_refines (x y) (h : z.piece x = z.piece y) : z.f x = z.f y :=
  congrArg (fun t : z.Part => t.val) h

lemma piece_compl_refines (x y) (h : z.piece.compl x = z.piece.compl y) :
    z.compl.f x = z.compl.f y :=
  congrArg (fun t : z.compl.Part => t.val) h

end Zipper

namespace Crew.Station.Traces

open Langlands

variable [Env] [PatchTheorem] {p : ℕ} [Fact p.Prime]
  {B : Blocks p} {t : Run} {J : ℕ} {C : Crew B t J} {w v : ℕ → PosReal}
  {S : C.Station w} {T : C.Station v}
  {z : ∀ n, Zipper (B.Tape (t.s n) J)}
  {m : B.Sq J S.R₀} (h : S.Traces z m)

include h

lemma poles (a) {b : ℝ} (hb : 0 ≤ b) :
    S.bay.L.Rep (fun n => readLine (C.cab n).G (z n).piece (a.time (b * (w n).val)))
      ((S.bay.S.poles S.page.tgt).pt a (S.actor _ m) b) := by
  have h' := h.compl.print.writes
  rw [map_sub, map_one] at h'
  exact S.bay.rep_poles_chart S.page (fun n => (z n).piece)
    (h.idem.map (S.actor _)) h.print.writes h'
    (Eventually.of_forall fun n => (z n).piece_refines)
    (Eventually.of_forall fun n => (z n).piece_compl_refines)
    a hb

lemma rank :
    Tendsto (fun n => logCard (z n).Part / (t.film p).R n) t.u.f (𝓝 (S.book.rk m)) := by
  rw [S.book_rk, Patchbay.Head.book_rk]
  have hl := S.bay.lim_chart S.page (fun n => (z n).piece) ((h.idem.map (S.actor _)).vreg)
    (h.poles .pos zero_le_one)
  refine hl.congr fun n => ?_
  change (C.well.geo n).rate _ / 1 = _
  rw [div_one, C.well.rates]

variable [CutRepAPI]

lemma rep (a) :
    (C.passive.win w).Rep
      (fun n => (C.cab n).screen.lineFlag a (z n).piece (w n))
      (S.book.pt a m) := by
  rw [S.book_pt]
  exact S.head.rep .one a ((h.idem.map (S.actor _)).vreg)
    (fun n t => readLine (C.cab n).G (z n).piece (a.time t))
    (Eventually.of_forall fun n => (C.cab n).solid.isBTRay a (z n).piece)
    (fun _ hb => h.poles a hb)

lemma grades {m'} (h' : T.Traces z m') (a) (d : WidthDiv t.u w v) :
    C.passive.Grades d (S.book.pt a m) (T.book.pt a m') :=
  BTProb.grades_rayFlag S.head.sm d
    (Eventually.of_forall fun n => (C.cab n).solid.isBTRay a (z n).piece)
    (h.rep a) (h'.rep a)

end Crew.Station.Traces

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
