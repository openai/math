module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Chard
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reverse
public import OAI.NumberTheory.Langlands.LatticeModifications.Spectrum
import OAI.NumberTheory.Langlands.LatticeModifications.Benz
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.Streams
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Repacking one-year pulses
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply
open scoped Ac

namespace Date

variable {I D : Type} {M : Machine I} {U : UFrame I} {i : I}

inductive Rail : {X Y : Tokens} → EntryCoin M i X → EntryCoin M i Y → Prop
  | refl {X} (v : EntryCoin M i X) : Rail v v

variable {X Y : I → Tokens}

def Linked (U : UFrame I) (v : Pulse M X) (w : Coins M Y) :=
  ∀ᶠ i in U.f, ∀ j, Rail (v i j) (w i)

lemma link (v : Pulse M X) (eq : X =ᶠ[U.f] Y) (m : ∀ i, M.Mask i)
    (s : ∀ i j, m i = j) : ∃ w, Linked (Y := Y) U v w := by
  classical
  refine ⟨fun i => if h : X i = Y i then h ▸ v i (m i) else 0, ?_⟩
  filter_upwards [eq] with i h j
  rw [← s i j, dite_eq_left h]
  exact (show ∀ {A B} (g : EntryCoin M i A) (e : A = B),
      Rail g (show EntryCoin M i B from e ▸ g)
      from by rintro _ _ _ rfl; exact .refl _) _ h

variable {v : Pulse M X} {w : Coins M Y}

lemma Rail.words {A B} {g : EntryCoin M i A} {g' : EntryCoin M i B}
    (h : Rail g g') : A = B := by cases h; rfl

lemma Rail.eq {A} {g g' : EntryCoin M i A} (h : Rail g g') : g = g' := by cases h; rfl

lemma Linked.ae (l : Linked U v w) (m : ∀ i, M.Mask i) : X =ᶠ[U.f] Y :=
  l.mono fun i h => (h (m i)).words

abbrev drum (w : Coins M Y) : Pulse M Y := fun i _ => w i

def bob {A} (g : EntryCoin M i A) :
    Car (M.R i) (M.bench i).A (deg A) (tUnit _) (tUnit _) :=
  Car.mk (g ≫ₐ (M.bench i).F.map (tLUnit _).inv)

-- One-year version of Pulse.motion
private def beat {A} (g : M.Mask i → EntryCoin M i A) : Hop M i 1 where
  ped := tUnit _
  gain := fun v => if v 0 then deg A else 0
  act := fun j v w _ =>
    if h : v 0 = w 0 then
      (Car.pure _ _ (aid _)).regrade (by rw [h, sub_self])
    else if hw : w 0 = true then
      (bob (g j)).regrade (by rw [hw] at h; simp [hw, h])
    else 0

private lemma beat_congr {A B} {g : M.Mask i → EntryCoin M i A}
    {h : M.Mask i → EntryCoin M i B} (j : M.Mask i) (r : ∀ j, Rail (g j) (h j)) :
    beat g = beat h := by
  have := (r j).words
  subst B
  exact congrArg _ (funext fun k => (r k).eq)

lemma Linked.authorize (l : Linked U v w) (m : ∀ i, M.Mask i)
    {o : Orders M D} {f} (h : o.Pulses U f v) :
    o.Pulses U f (drum w) := by
  intro q eq
  apply h
  filter_upwards [eq, l] with i hi r
  rw [hi]
  exact (beat_congr (h := drum w i) (m i) r).symm
private lemma bend {N C : Ac.{0}} [Tensor N] {F : AF N C}
    (A : Active F) {X} (g : Mor (F (tUnit N)) (F X)) (E : N) :
    (F.map (tRUnit E).inv ≫ₐ
      (A.wl E (g ≫ₐ F.map (tLUnit X).inv) ≫ₐ F.map (tAssoc _ _ _).inv)) ≫ₐ
        A.wr (F.map (tRUnit E).hom) X =
      F.map (tRUnit E).inv ≫ₐ A.wl E g := by
  streams A [aid _] <;> strings

variable {G : Guard M}

lemma sprout {A} (g : EntryCoin M i A) (good : G.Coherent i)
    (h : G.accepts i (bob g)) (E) : G.accepts i (seedCar M i g E) := by
  let b := (((Car.pure _ _ ((M.bench i).F.map (tRUnit E).inv)).thenTo
    ((bob g).whiskL E) (zero_add _)).thenTo
    (Car.pure _ _ ((M.bench i).F.map (tRUnit E).hom)) (add_zero _))
  have hb : G.accepts i b :=
    good.seq (good.seq (good.right _).2 (good.whisk h E) _) (good.right _).1 _
  have eq : b = seedCar M i g E := by
    apply Car.ext
    unfold b seedCar
    rw [Car.arr_thenTo, Car.act_pure, Car.arr_thenTo, Car.arr_pure,
      Mor.seq_assoc _ _ (Car.act ..), Car.eta_act]
    exact bend _ g _
  rwa [← eq]

lemma shot_ok_iff : G.OK U (Pulse.shot v) ↔
    ∀ᶠ i in U.f, ∀ j, G.accepts i (bob (v i j)) := by
  constructor
  · intro h
    filter_upwards [h] with i a j
    have c : G.accepts i ((bob (v i j)).regrade (sub_zero _).symm) :=
      a j () ()
    simpa only [Car.regrade_regrade,Car.regrade_rfl] using
      Guard.accepts_regrade c (sub_zero _)
  · intro h
    filter_upwards [h] with i a j _ _
    exact (Guard.accepts_regrade (a j) (sub_zero _).symm :)

lemma Rail.bob {A B} {g : EntryCoin M i A} {g' : EntryCoin M i B}
    (h : Rail g g') : G.accepts i (Date.bob g) → G.accepts i (Date.bob g') := by
  cases h; exact id

lemma Linked.ok (l : Linked U v w)
    (h : G.OK U (Pulse.shot v)) :
    G.OK U (Pulse.shot (drum w)) := by
  rw [shot_ok_iff] at *
  filter_upwards [l,h] with i r a j
  exact (r j).bob (a j)

lemma permits (m : ∀ i, M.Mask i) (good : G.Good U)
    (h : G.OK U (Pulse.shot (drum w))) :
    permitsSow U G w := by
  filter_upwards [good, shot_ok_iff.mp h] with i g a
  exact sprout _ g (a (m i))

lemma Linked.supports {r} (l : Linked U v w) (m : ∀ i, M.Mask i)
    (h : (Pulse.shot v).Uses U r) :
    fields U r w := by
  have ok := l.ok (G := Guard.ofRegion r) h
  filter_upwards [shot_ok_iff.mp ok] with i a
  have s : (M.bench i).s.Supports (r i)
      (w i ≫ₐ (M.bench i).F.map (tLUnit _).inv) := a (m i)
  have t := s.seq ((M.bench i).s.supports_passive _ (tLUnit _).hom)
  rwa [Mor.seq_assoc, ← AF.map_seq, IsoA.inv_hom, AF.map_aid, Mor.seq_aid] at t

end Date

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

/-!
## Trimmed one-cell columns
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply
open scoped Ac

namespace Flange

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
  {R : Graded N G} {F : AF N C} {A : Active F}
variable {X Y Z : N} {g h k : G}

/-- Left ribbon out of a prefix. -/
def exit (R : Graded N G) (A : Active F) (X) :=
  Car.pure R A (F.map (tLUnit X).hom)

lemma exit_square (f : Car R A g X Y) :
    (f.whiskL (tUnit N)).thenTo (exit R A _) (add_zero g) =
      (exit R A _).thenTo f (zero_add g) := by
  unfold exit
  apply Car.ext
  rw [Car.arr_thenTo, Car.act_pure, Car.arr_thenTo, Car.arr_pure, Mor.seq_assoc _ (F.map _),
    Car.eta_act]
  simp only [Car.whiskL, Car.arr_mk]
  streams A [aid _] <;> strings

/-- Trimmed entry, releasing a prefix. -/
def cut (w : Car R A g Z (tUnit N ⊗ₒ X)) (d : g = h) :=
  (w.regrade d).thenTo (exit R A X) (add_zero h)

lemma cut_arr (w : Car R A g Z (tUnit N ⊗ₒ X)) :
    (cut w rfl).arr = w.arr ≫ₐ F.map ((tLUnit X).hom ▷ₐ _) := by
  rw [cut, Car.regrade_rfl, exit, Car.arr_thenTo, Car.act_pure]
  rw [A.wr_passive]

lemma cut_act {k' : G}
    (w : Car R A g Z (tUnit N ⊗ₒ X)) (f : Car R A h X Y) {a b}
    (ab : a + h = b) (d : g = a) (e : h = k)
    (p : g + k = k') (q : k' = b) :
    (cut (w.thenTo ((f.whiskL _).regrade e) p) q).arr =
      (cut w d).arr ≫ₐ f.act ab := by
  subst g k k'
  rw [← Car.arr_thenTo]
  simp only [cut, Car.regrade_rfl]
  rw [Car.thenTo_assoc _ _ _ _ _ (add_zero h) ab, exit_square,
    Car.thenTo_assoc _ _ _ _ _ (zero_add h) ab]

lemma cut_offer (t : Mor (F Z) (F (X ⊗ₒ R.v h))) (d : g = h) :
    (cut (R := R) (A := A)
      ((Car.mk (t ≫ₐ F.map ((tLUnit X).inv ▷ₐ R.v h))).regrade d.symm) d).arr = t := by
  subst g
  rw [Car.regrade_rfl, cut_arr, Car.arr_mk, Mor.seq_assoc, ← F.map_seq]
  rw [show (tLUnit X).inv ▷ₐ R.v h ≫ₐ ((tLUnit X).hom ▷ₐ R.v h) = aid _ from by strings,
    F.map_aid, Mor.seq_aid]

section Bench
variable {B : Bench} {H : Heart} {R : Graded B.N G}
    {X Z : B.N} (w w' : Car R B.A g Z (tUnit B.N ⊗ₒ X))
    {e : B.Eye H} (d : g = h)

lemma cut_map_eq (a : 0 + g = k) (eq : e.map (w.act a) = e.map (w'.act a)) :
    e.map (cut w d).arr = e.map (cut w' d).arr := by
  have r : g = k := (zero_add _).symm.trans a
  cases r; cases d
  rw [cut_arr, cut_arr, ← w.eta_act, ← w'.eta_act]
  simp only [e.map_seq,eq]

lemma cut_support {r} (s : B.s.Supports r w.arr) : B.s.Supports r (cut w d).arr := by
  subst g
  rw [cut_arr]
  exact s.seq (B.s.supports_passive ..)
end Bench

lemma cut_accepts {I : Type} {M : Machine I} {i : I} {G : Guard M} {g h : Grade}
    {X Z} (w : Car (M.R i) (M.bench i).A g Z (tUnit _ ⊗ₒ X))
    (d : g = h) (good : G.Coherent i)
    (hw : G.accepts i w) : G.accepts i (cut w d) := by
  subst g
  rw [cut, Car.regrade_rfl]
  exact good.seq hw (good.left X).1 _

end Flange

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

/-!
## Unrolling the one-cell short rows
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply
open scoped Ac

namespace Reamer

variable {I : Type} {M : Machine I} {i : I} {X : I → Tokens}
  {a b : Grain M.N} {x : Aglet I}

abbrev Letter (X : I → Tokens) (a : Grain M.N) := (Batch.text M X).mul a.box

def send (X : I → Tokens) (w : Shot M (Letter X a)) (f : Shoot M a b) :
    Shot M (Letter X b) :=
  w.seq (f.mx.wl _)

def entry (X : I → Tokens) (a : Grain M.N)
    (w : Shot M (Letter X a)) (j : M.Mask i) :=
  (w.val i j).at () ((), ())

structure Awl (i : I) (X : I → Tokens) (x : Aglet I) (a : Grain M.N) : Prop where
  fresh : Disjoint (a.ag.w i) (x.w i)
  bill : X i = x.w i

lemma Awl.delta (h : Awl i X x a) :
    deg (X i) + deg (a.w i) - 0 = deg ((a.plus x).w i) := by
  rw [sub_zero, add_comm, h.bill]
  exact (deg_union h.fresh).symm

def Awl.trim (h : Awl i X x a) (w : Shot M (Letter X a)) (j : M.Mask i) :
    Coin (M.bench i) ((a.plus x).wire M i) :=
  (Flange.cut (entry X a w j) h.delta).arr

lemma entry_send (w : Shot M (Letter X a)) (f : Shoot M a b) (j : M.Mask i) :
    entry X b (send X w f) j =
      (entry X a w j).seq ((f.val i).wl ⟨deg (X i), tUnit _⟩) := by
  let : Unique (Letter X a i).idx := ⟨⟨((), ())⟩,fun _ => rfl⟩
  unfold entry
  change ((w.val i j).seq ((f.mx.val i j).wl _)).at .. = _
  rw [Mat.seq_at, Fintype.sum_unique]
  exact congrArg (Ent.seq _) (Mat.wl_same (f.mx.val i j) (Batch.text M X i) () () ())

lemma Awl.trim_send (h : Awl i X x a) (k : Awl i X x b)
    (w : Shot M (Letter X a)) (f : Shoot M a b) (j : M.Mask i) :
    k.trim (send X w f) j = h.trim w j ≫ₐ (f.plus x).ash i := by
  unfold trim Shoot.ash Ent.eval
  rw [entry_send, Shoot.plus_val f i h.fresh k.fresh]
  erw [Car.act_regrade]
  exact Flange.cut_act _ _ _ h.delta _ _ k.delta

private lemma offer_pair {A B} {k : Grade}
    {v : EntryCoin M i A} {g : EntryCoin M i B} (r : Date.Rail v g)
    (a : deg A = k) (b : k = deg B) :
    (Flange.cut (R := M.R i) (A := (M.bench i).A)
      ((Car.mk (v ≫ₐ (M.bench i).F.map
        ((tLUnit _).inv ≫ₐ ((tLUnit _).inv ▷ₐ _)))).regrade a)
      b).arr = g ≫ₐ (M.bench i).F.map (tLUnit _).inv := by
  cases r
  rw [AF.map_seq, ← Mor.seq_assoc]
  exact Flange.cut_offer _ _

lemma Awl.trim_pair {s : Aglet I} (h : Awl i X x (s.root M))
    (v : Pulse M (together X s.w)) (j : M.Mask i)
    (g : EntryCoin M i ((s+x).w i)) (r : Date.Rail (v i j) g) :
    h.trim (toPair v :) j = g ≫ₐ (M.bench i).F.map (tLUnit _).inv := by
  have eq : deg (together X s.w i) = deg (X i) + deg (s.w i) - 0 :=
    (congrArg deg r.words).trans h.delta.symm
  dsimp only [trim, entry, toPair, Mat.at, MX.val]
  erw [dite_eq_left eq]
  exact offer_pair r _ _

abbrev eyes (v : Viewer M) (i : I) := (v.lamp i).eye

lemma Awl.trim_map (h : Awl i X x a) (v : Viewer M) {w w' : Shot M (Letter X a)}
    (eq : v.map w i = v.map w' i) :
    (eyes v i).map (h.trim w (v.mask i)) =
      (eyes v i).map (h.trim w' (v.mask i)) := by
  change (eyes v i).map (w.val _ _).eval = (eyes v i).map (w'.val _ _).eval at eq
  have z : (eyes v i).map (entry X a w (v.mask i)).eval =
      (eyes v i).map (entry X a w' (v.mask i)).eval := by
    unfold entry
    rw [← Bench.Eye.cell, ← Bench.Eye.cell, eq]
  exact Flange.cut_map_eq _ _ _ _ z

open Turnip

variable {p : Petition M} {v : Viewer M}

def Reversed (p : Petition M) (X : I → Tokens) (v : Viewer M)
    (g : Pulse M (together X p.a.w)) (y : Shot M (Letter X p.c)) (i : I) :=
  v.map (send (a := p.a.root M) X (toPair g :) p.f) i = v.map (send X y p.d) i

set_option backward.isDefEq.respectTransparency.types false in
lemma Reversed.turn {g : Pulse M (together X p.a.w)} {y : Shot M (Letter X p.c)}
    (eq : Reversed p X v g y i)
    (a : Awl i X x (p.a.root M)) (b : Awl i X x p.b) (c : Awl i X x p.c)
    (w : EntryCoin M i (p.Y x i)) (r : Date.Rail (g i (v.mask i)) w) :
    SpinTest (eyes v) i (p.change x i w (c.trim y (v.mask i))) := by
  have e := b.trim_map v eq
  rw [a.trim_send, c.trim_send, a.trim_pair _ _ _ r] at e
  unfold SpinTest Petition.change Petition.fire
  rw [Bench.Eye.map_sub, sub_eq_zero, ← Mor.seq_assoc]
  exact e

lemma leaf {H : Hedge M} {G : Guard M} {m : I → Marker}
    (good : G.Good H.st.U) (trial : Trial H p x m)
    (eq : X =ᶠ[H.st.U.f] x.w)
    (g : Pulse M (together X p.a.w)) (y : Shot M (Letter X p.c))
    {w : Coins M (p.Y x)} (l : Date.Linked H.st.U g w)
    (su : (Pulse.shot g).Uses H.st.U H.region) (sy : y.Uses H.st.U H.region)
    (ou : G.OK H.st.U (Pulse.shot g)) (oy : G.OK H.st.U y)
    (sol : ∀ᶠ i in H.st.U.f, Reversed p X v g y i) :
    Leaf (SpinTest (eyes v)) G H p x w := by
  classical
  refine ⟨fun i => if c : Awl i X x p.c then c.trim y (v.mask i) else 0, ?_⟩
  filter_upwards [trial.free_a, trial.free_b, trial.free_c, eq,
    l.supports v.mask su, Date.permits v.mask good (l.ok ou), sy, oy, sol, l, good]
    with i fa fb fc e sw pw sy oy sol link ok
  have c : Awl i X x p.c := ⟨fc,e⟩
  rw [dite_eq_left c]
  refine ⟨pw,?_,sw,?_,sol.turn ⟨fa,e⟩ ⟨fb,e⟩ c _ (link _)⟩
  · exact (Flange.cut_accepts (entry X p.c y (v.mask i)) c.delta ok (oy _ () ((),())) :)
  · exact Flange.cut_support _ _ (sy _ () ((),()))

end Reamer

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
