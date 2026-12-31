module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Boost
public import OAI.NumberTheory.Langlands.LatticeModifications.Eval
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.Shank
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.PowerRetract
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.LatticeModifications.StageRightRaw.Annual.Entry

/-!
# Annual edge calculus for the larger system

Following Rollout and ToolsProof in Performance, but the edge may use
**any** active arrow after a boost; here we have a `Stored` but are
not assuming a full `Bench` for this new action.

Re-use the passive wire and the placement `Rollout.step`.
Interpret the band (one edge, with fixed prefix and suffix packets) on direct sums
(`post_edge`). Read off propagation of support and the effect
of inserting a spectator arrow. Then use freshly moved columns
to deduce the effect of spectating an arbitrary edge.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.StageRightRaw.Annual
open PIT Supply Enlarge
open scoped Ac

variable {S : Store.{0}}

section Edge

variable {N C : Ac.{0}} [Tensor N] {F : AF N C}
  {G : Type} [AddCommGroup G] {R : Graded N G} {A : Active F}
  {x y z : Atom N G}

@[expose] public section
variable (s p : Pkt N G)

abbrev pkg (x) := (s.mul (.single x)).mul p

abbrev box (f : Ent R A x y) : Mat R A (.single x) (.single y) := fun _ _ => f

abbrev band (f : Ent R A x y) : Mat R A (pkg s p x) (pkg s p y) :=
  ((box f).wl s).wr p

/-- Evaluate the edge. Definitionally the tube for the strict stamp. -/
abbrev edge (f : Ent R A x y) := (band s p f).eval

end

lemma box_seq (f : Ent R A x y) (g : Ent R A y z) :
    box (f.seq g) = (box f).seq (box g) := by
  let : Unique (Pkt.single y).idx := inferInstanceAs (Unique Unit)
  exact Mat.ext (fun _ _ => by rw [Mat.seq_at, Fintype.sum_unique]; rfl)

variable (s p : Pkt N G)

lemma edge_seq (f : Ent R A x y) (g : Ent R A y z) :
    edge s p (f.seq g) = edge s p f ≫ₐ edge s p g := by
  unfold edge band
  rw [box_seq, Mat.wl_seq, Mat.wr_seq, Mat.eval_seq]

abbrev diag (f : Ent R A x y) (j) :
    Ent R A ((pkg s p x).term j) ((pkg s p y).term j) :=
  (f.wl (s.term j.1.1)).wr (p.term j.2)

/-- In direct sums, the band matrix has one possible entry in each row. -/
lemma post_edge (f : Ent R A x y) (j) :
    F.map ((pkg s p x).incl R j) ≫ₐ edge s p f =
      (diag s p f j).eval ≫ₐ F.map ((pkg s p y).incl R j) := by
  have h : band s p f =
      Mat.rows (p := pkg s p x) (q := pkg s p y) (fun k => k) (diag s p f) := by
    apply Mat.eq_rows
    · rintro ⟨⟨a, ⟨⟩⟩, b⟩
      rw [band, Mat.wr_same, Mat.wl_same]
      rfl
    · rintro ⟨⟨a, ⟨⟩⟩, b⟩ ⟨⟨c, ⟨⟩⟩, d⟩ u
      obtain rfl | e := eq_or_ne b d
      · have n : a ≠ c := by rintro rfl; exact u rfl
        rw [band, Mat.wr_same, Mat.wl_ne _ _ _ _ n, Ent.wr_zero]
      · exact Mat.wr_ne _ _ _ _ e
  rw [edge, h]
  exact Mat.incl_eval_rows (p := pkg s p x) (q := pkg s p y) (fun k => k) (diag s p f) j

section Support
variable (D : Stored S A) {t : S.Region}

lemma move_post {a b c : N} (g : Mor (F b) (F c)) (k : Mor a b)
    (m n : S.Move) (h : D.Supports t (F.map k ≫ₐ g)) (hm : S.Agree t m n) :
    F.map k ≫ₐ D.move m g = F.map k ≫ₐ D.move n g := by
  simpa only [D.move_seq, D.move_passive] using h hm

public lemma supports_edge {f : Ent R A x y} (h : D.Supports t f.arr) :
    D.Supports t (edge s p f) := by
  intro m n hm
  apply Pkt.map_ext_out
  intro j
  refine move_post D _ _ _ _ ?_ hm
  rw [post_edge]
  have hd : D.Supports t (diag s p f j).arr :=
    supports_regrade D (supports_whiskR D _ (supports_regrade D (supports_whiskL D _ h) _)) _
  exact ((hd.wr _).seq (D.supports_passive ..)).seq (D.supports_passive ..)

end Support

@[expose] public section
variable (R A)
variable {a b : N}

abbrev exit (x : Atom N G) (f : Mor (F a) (F (tUnit _))) :
    Ent R A (Column.plus x a) x :=
  Ent.ofEq _ _ rfl (A.wl x.aux f ≫ₐ F.map (tRUnit _).hom)

abbrev insertEntry (x : Atom N G) (f : Mor (F a) (F b)) :
    Ent R A (Column.plus x a) (Column.plus x b) :=
  Ent.ofEq _ _ rfl (A.wl x.aux f)

variable {A} (D : Stored S A) {t : S.Region}

lemma supports_into (x : Atom N G) {f : Mor (F (tUnit _)) (F a)}
    (h : D.Supports t f) : D.Supports t (Column.into A f R x).arr :=
  supports_ofEq D _ ((D.supports_passive _ _).seq (h.wl _))

lemma supports_exit (x : Atom N G) {f : Mor (F a) (F (tUnit _))}
    (h : D.Supports t f) : D.Supports t (exit R A x f).arr :=
  supports_ofEq D _ ((h.wl _).seq (D.supports_passive ..))

end
end Edge

/-- Fresh-column detection as at the bench. Take the old retract, pass it
through the boost, then move it into the bank. -/
lemma fresh_ext {B : Bench} {p : Lamp B} (e : Boost p) (D : Stored S e.active)
    {t} (ht : S.Bank t) {x y a : B.N} {f g : Mor (e.eval (x ⊗ₒ a)) (e.eval y)}
    (h : ∀ c : Mor (e.eval (tUnit _)) (e.eval a), D.Supports t c →
      e.active.wl x c ≫ₐ f = e.active.wl x c ≫ₐ g) :
    f = g := by
  obtain ⟨m, hm⟩ := ht
  obtain ⟨n, hn⟩ := exists_nat_gt (B.rank a)
  obtain ⟨r, c, hc, -⟩ := B.power_retract B.S.bank_top hn.le
  have split : (∑ i, e.active.wl x (D.move m (e.map (r i))) ≫ₐ
      e.active.wl x (D.move m (e.map (c i)))) = aid _ := by
    let T := (e.active.wlHom x a a).comp ((D.moveAdd m a a).comp
      ((p.eye.view.seq e.push).mapHom (B.F a) (B.F a)))
    simp_rw [← Active.wl_seq, ← D.move_seq, ← e.map_seq]
    refine (map_sum T _ Finset.univ).symm.trans ?_
    rw [hc]
    change e.active.wl x (D.move m (e.map (aid _))) = _
    have e1 : e.map (aid (B.F a)) = aid (e.eval a) := by simp [Boost.map]
    rw [e1, D.move_aid, Active.wl_aid]
  rw [← Mor.aid_seq f, ← Mor.aid_seq g, ← split, Mor.sum_seq, Mor.sum_seq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Mor.seq_assoc, Mor.seq_assoc, h _ ((D.supports_move m _).mono hm)]

variable {I : Type} (M : Machine I) (i : I) (s p : Pkt (M.N i) Grade)
  {l : Lamp (M.bench i)} (e : Boost l)
local notation "R₀" => M.R i
local notation "wire" => Rollout.w M i s
local notation "step" => Rollout.step M i s

/-- A pure auxiliary action yields an apron matching: the matrix above is just the
whiskered action termwise. So we can slide across insertion using the Apron lemmas. -/
public lemma sees_add (g : Grade) {a b} (f : Mor (e.eval a) (e.eval b)) :
    (Rollout.apron M i s g p).Sees e.active f
      (edge s p (x := ⟨g, a⟩) (y := ⟨g, b⟩) (Ent.ofEq R₀ e.active rfl f)) := by
  let u : Ent R₀ e.active ⟨g, a⟩ ⟨g, b⟩ := Ent.ofEq _ _ rfl f
  refine Apron.sees_sum _ (fun j => (diag s p u j).eval) ?_ (post_edge s p u)
  intro j
  dsimp only [u]
  rw [diag, Ent.wl_ofEq, Ent.wr_ofEq, Ent.ofEq, Ent.eval, Car.act_regrade, Car.act_pure]
  exact ((Apron.sees_left _ f).extend _).extend _

variable (x : Atom (M.N i) Grade) {a b : M.N i}

public lemma step_in (f : Mor (e.eval (tUnit _)) (e.eval a)) :
    e.active.wl (wire x p) f ≫ₐ e.eval.map (step x a p).hom =
      e.eval.map (tRUnit _).hom ≫ₐ edge s p (Column.into e.active f R₀ x) :=
  (sees_add M i s p e x.g (Column.add e.active f x.aux)).enter

public lemma step_out (f : Mor (e.eval a) (e.eval (tUnit _))) :
    e.active.wl (wire x p) f ≫ₐ e.eval.map (tRUnit _).hom =
      e.eval.map (step x a p).hom ≫ₐ edge s p (exit R₀ e.active x f) :=
  (sees_add M i s p e x.g (e.active.wl x.aux f ≫ₐ e.eval.map (tRUnit _).hom)).exit

public lemma step_insertEntry (f : Mor (e.eval a) (e.eval b)) :
    e.active.wl (wire x p) f ≫ₐ e.eval.map (step x b p).hom =
      e.eval.map (step x a p).hom ≫ₐ edge s p (insertEntry R₀ e.active x f) :=
  (sees_add M i s p e x.g (e.active.wl x.aux f)).swap

variable {x} {y : Atom (M.N i) Grade}

/-- To add a passive spectator to an edge, it suffices to test on fresh columns;
but we can slide those past the edge (by propagation of support).
Then appeal to the calculation of inserting columns, and reduce to the rule
for composing with a column in the carrier (`Column.into_seq`). -/
public lemma step_edge (D : Stored S e.active) (f : Ent R₀ e.active x y) (a) :
    e.active.wr (edge s p f) a ≫ₐ e.eval.map (step y a p).hom =
      e.eval.map (step x a p).hom ≫ₐ edge s p (R := R₀) (A := e.active)
        (x := Column.plus x a) (y := Column.plus y a) (f.whiskR a) := by
  obtain ⟨t, ht, h⟩ := D.exists_tiny f.arr
  have hb : S.Bank tᶜ := by simpa using S.bank_top.sdiff ht
  apply fresh_ext e D hb
  intro c hc
  have hs := supports_edge s p D h
  erw [← raₐ% (hs.commute hc disjoint_compl_right).eq, step_in M i s p e y c,
    raₐ% Active.wr_unit, ← edge_seq]
  symm
  erw [← Mor.seq_assoc, step_in M i s p e x c, Mor.seq_assoc, ← edge_seq,
    Column.into_seq _ _ _ (h.commute hc disjoint_compl_right)]

/-- For the rays themselves, just push the Rollout equation through. -/
public lemma step_ray [Rollout.Tools] {q} (g : Mat R₀ (M.bench i).A p q) (a x) {t}
    (ht : (M.bench i).S.Bank t) (h : Rollout.Held M i tᶜ g) :
    e.active.wr (e.map (Rollout.ray M i s x g)) a ≫ₐ e.eval.map (step x a q).hom =
      e.eval.map (step x a p).hom ≫ₐ e.map (Rollout.ray M i s (Column.plus x a) g) := by
  simpa only [e.map_seq, e.map_wr, e.map_passive] using
    congrArg e.map (Rollout.swap_ray M i s a x g ht h)

end OAI.NumberTheory.Langlands.LatticeModifications.StageRightRaw.Annual
