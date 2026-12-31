module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.PairedMeter
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.Samples
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Exact

/-!
# Detection on twins

A single insertion acting in one factor of a slotted pair.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders

open Slots Filter Pillar Supply
open scoped Ac

variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p}
variable {s : Station I} {U : UFrame I} {x y : Qty}
variable {S T : Finset ℕ} {P Q R : h.Panel} {E : Battery M}
variable {A B Y : I → Tokens} {m : I → Marker}

abbrev payee (M : Machine I) (A : I → Tokens) : Battery M :=
  fun i => M.V i (A i)

abbrev payment (f : StepOp Y E) (A B : I → Tokens) :=
  fun i => f.act i (A i) (B i)

/-- A word A enlarged by Y, to B, with Y lying in the first slot
family S (second family T unaffected). For use even beyond the range
of ordinary marks at the station. c/d/e are currencies on the joint
words / the first / the second slots respectively. -/
structure Twins (h : Holders p) (S T : Finset ℕ) (A B Y : I → Tokens)
    (c d e : Cash U) : Prop where
  valid : h.Valid U
  deep : h.Deep U
  split : ∀ᶠ i in U.f, CatWords (A i) (Y i) (B i) ∧
    Piece M S T i (words A S i) (words A T i) (A i) ∧
    Piece M S T i (words B S i) (words A T i) (B i)
  fst : h.Metered e c (payee M (words A S))
  fst' : h.Metered e c (payee M (words B S))
  snd : h.Metered d c (payee M (words A T))

theorem Paired.twins (k : h.Paired s S T)
    (a : OrdMark s x A m) (b : OrdMark s y B m)
    (z : ∀ᶠ i in s.U.f, CatWords (A i) (Y i) (B i))
    (y : ∀ᶠ i in s.U.f, (Y i).onSlots S = Y i) :
    h.Twins S T A B Y (h.cash s m)
      (h.cash (s.onSlots S) (markers m S)) (h.cash (s.onSlots T) (markers m T)) := by
  refine ⟨k.valid,k.deep,?_,k.symm.meter a,k.symm.meter b,k.meter a⟩
  filter_upwards [z,y,k.piece a,k.piece b] with i hz hy ha hb
  have : words B T i = words A T i := by
    unfold words
    rw [← hz.2, Slots.union, Slots.empty hy k.split.disjoint, Finset.union_empty]
  exact ⟨hz,ha,(this ▸ hb)⟩

variable {c d e : Cash U} {X Z : Battery M}

theorem Metered.battery (b : h.Metered c d X) (v : h.Valid U) (u : RankOne M U E) :
    h.Metered c d (bundle X E) := by
  obtain ⟨C,pos,w⟩ := b
  refine ⟨C,pos,?_⟩
  filter_upwards [v,u,w] with i vi r w
  unfold bundle
  rw [(h i).g.isRank.tensor,show (h i).g.rank (E i) = 1 from (vi.rank _).trans r,mul_one]
  exact w

set_option backward.isDefEq.respectTransparency.types false in
/-- Carry (no loss) for a battery payment between panels, tested under c. -/
def Delivers (h : Holders p) (c : Cash U) (A B : I → Tokens) (f : StepOp Y E)
    (P Q : h.Panel) : Prop :=
  c.Light (P.withWr A E) (h.check (payment f A B) (Q.withWr B E))

set_option backward.isDefEq.respectTransparency.types false in
def Reports (h : Holders p) (c : Cash U) (A B : I → Tokens) (f : StepOp Y E)
    (P Q : h.Panel) : Prop :=
  c.Light (h.check (payment f A B) (Q.withWr B E)) (P.withWr A E)

/-- Stronger than reporting: detection after every scalar increase. -/
def Listens (h : Holders p) (c : Cash U) (A B : I → Tokens) (f : StepOp Y E)
    (P Q : h.Panel) : Prop :=
  h.DetectsOne c (P.withWr A E) (payment f A B) (Q.withWr B E)

variable {f : StepOp Y E}

theorem Listens.reports (q : h.Listens c A B f P Q) : h.Reports c A B f P Q := by
  have w := q.pull 0 le_rfl
  rw [push_zero,push_zero] at w
  exact w

theorem Detects.one {a : h.Cuts X} {b : h.Cuts Z} {g : ∀ i, Mor (X i) (Z i)}
    (d : h.Detects c (fun _ : Fin 1 => Z) a (fun _ => g) (fun _ => b)) :
    h.DetectsOne c a g b :=
  ⟨d.thick,d.targets 0,fun t ht => by simpa using d.pull t ht⟩

theorem Twins.listens (t : h.Twins S T A B Y c d e) (u : RankOne M U E)
    (q : h.Listens d (words A S) (words B S) f P Q)
    (r : h.Thick e (R.on (words A T))) :
    h.Listens c A B f (h.pair S T P R) (h.pair S T Q R) := by
  let D := words A S
  let D' := words B S
  have l : h.Detects d (fun _ : Fin 1 => _) (P.withWr D E)
      (fun _ => payment f D D') (fun _ => Q.withWr D' E) :=
    detects_one q
  refine Detects.one ((l.rect t.deep r t.snd (t.fst.battery t.valid u)
    (fun _ => t.fst'.battery t.valid u)).moves ?_)
  filter_upwards [t.split] with i hi
  exact ⟨_,h.bow_moves P R hi.2.1 _,fun _ =>
    ⟨_,h.bow_moves Q R hi.2.2 _,hi.2.1.square hi.2.2 f hi.1⟩⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem delivers_iff :
    h.Delivers c A B f P Q ↔ c.Light
      (fun i => (h i).c.map (payment f A B i) (P.withWr A E i))
      (Q.withWr B E) :=
  (Cash.light_gc ..).symm

theorem Twins.delivers (t : h.Twins S T A B Y c d e)
    (q : h.Delivers d (words A S) (words B S) f P Q) (R : h.Panel) :
    h.Delivers c A B f (h.pair S T P R) (h.pair S T Q R) := by
  refine delivers_iff.mpr (t.snd.transfer (R.on (words A T)) (delivers_iff.mp q) ?_)
  filter_upwards [t.split] with i hi
  exact ⟨_,_,h.bow_moves P R hi.2.1 _,h.bow_moves Q R hi.2.2 _,hi.2.1.square hi.2.2 f hi.1⟩

theorem withWr_top (h : Holders p) (A : I → Tokens) (E : Battery M) :
    Panel.withWr (h := h) ⊤ A E = (fun _ => ⊤) := funext fun _ => Palet.wr_top ..

variable {J : Type*} {r : J → ℝ}

set_option backward.isDefEq.respectTransparency.types false in
/-- Reporting by rectangular probes.

A source P is read by a set of rectangular probes (pulled back by
scalar offsets). The target Q satisfies the corresponding shifted probes,
after meeting a baseline delivered even from the full panel. To report
Q against P, it suffices that the payment reports the corresponding probes,
even without offsets; and, for that, it suffices to listen on the first
slots.
-/
theorem Twins.reports (t : h.Twins S T A B Y c d e) (u : RankOne M U E)
    (base : h.Delivers c A B f ⊤ R) {L N G : J → h.Panel}
    (z : Reads c (P.on A) (fun j => ((h.pair S T (L j) (G j)).pull (r j)).on A))
    (w : ∀ j, c.Light ((Q ⊓ R).on B) (((h.pair S T (N j) (G j)).pull (r j)).on B))
    (l : ∀ j, h.Listens d (words A S) (words B S) f (L j) (N j))
    (g : ∀ j, h.Thick e ((G j).on (words A T))) :
    h.Reports c A B f P Q := by
  rw [Delivers,withWr_top] at base
  exact report_wr t.valid u (payment f A B) (r := r)
    (F := fun j => (h.pair S T (L j) (G j)).on A)
    (G := fun j => (h.pair S T (N j) (G j)).on B)
    (D := R.on B) z base w (fun j => (t.listens u (l j) (g j)).reports)

set_option backward.isDefEq.respectTransparency.types false in
theorem Delivers.lower (δ : h.Delivers c A B f P Q)
    (v : h.Valid U) (u : RankOne M U E) (z : c.Light (R.on A) (P.on A)) :
    h.Delivers c A B f R Q :=
  (light_wr v u z).trans δ

set_option backward.isDefEq.respectTransparency.types false in
theorem Delivers.raise (δ : h.Delivers c A B f P Q)
    (v : h.Valid U) (u : RankOne M U E) (z : c.Light (Q.on B) (R.on B)) :
    h.Delivers c A B f P R :=
  delivers_iff.mpr ((delivers_iff.mp δ).trans (light_wr v u z))

set_option backward.isDefEq.respectTransparency.types false in
theorem Delivers.pull (δ : h.Delivers c A B f P Q) (a : ℝ) :
    h.Delivers c A B f (P.pull a) (Q.pull a) := by
  change c.Light (h.wr (h.pull a (P.on A)) _) (h.check _ (h.wr (h.pull a (Q.on B)) _))
  rw [← pull_wr, ← pull_wr, check_pull]
  exact Cash.Light.pull δ _

set_option backward.isDefEq.respectTransparency.types false in
theorem delivers_from (v : h.Valid U) (u : RankOne M U E) {L : J → h.Panel}
    (z : Reads c (Q.on B) (fun j => (L j).on B))
    (k : ∀ j, h.Delivers c A B f P (L j)) :
    h.Delivers c A B f P Q :=
  delivers_iff.mpr ((z.wr v u).light (fun j => delivers_iff.mp (k j)))

set_option backward.isDefEq.respectTransparency.types false in
/-- Delivery by rectangular probes on target. -/
theorem Twins.delivers_read (t : h.Twins S T A B Y c d e) (u : RankOne M U E)
    {L N G : J → h.Panel}
    (z : Reads c (Q.on B) (fun j => ((h.pair S T (N j) (G j)).pull (r j)).on B))
    (w : ∀ j, c.Light (P.on A) (((h.pair S T (L j) (G j)).pull (r j)).on A))
    (l : ∀ j, h.Delivers d (words A S) (words B S) f (L j) (N j)) :
    h.Delivers c A B f P Q :=
  delivers_from t.valid u z (fun j =>
    ((t.delivers (l j) (G j)).pull _).lower t.valid u (w j))

set_option backward.isDefEq.respectTransparency.types false in
/-- Baseline delivery from unary. -/
theorem Twins.base (t : h.Twins S T A B Y c d e) (u : RankOne M U E)
    (δ : h.Delivers d (words A S) (words B S) f ⊤ Q) :
    h.Delivers c A B f ⊤ (h.pair S T Q ⊤) := by
  refine (t.delivers δ ⊤).lower t.valid u (Cash.light_of_le ?_)
  filter_upwards [t.split] with i hi
  have q := (h.pair_moves ⊤ ⊤ hi.2.1).eq
  change (h i).c.map _ ((h i).g.rect ⊤ ⊤) = _ at q
  rw [Gadget.rect_top_top, (h i).c.map_top hi.2.1.merge_iso] at q
  exact q.le

section
variable {t : ℝ} {a b : h.Cuts X} {q : h.Cuts Z}

set_option backward.isDefEq.respectTransparency.types false in
/-- Light inclusion into a thick target descends through depth shift. -/
theorem Thick.cancel (r : h.Thick c b) (deep : h.Deep U) (ht : 0 ≤ t)
    (l : c.Light (h.push t a) (h.push t b)) : c.Light a b := by
  obtain ⟨s,hs,k⟩ := r
  let m : h.Cuts X := fun i => b i ⊔ h.line s X i
  have lm : c.Light a m := by
    apply Cash.light_of_bound l
    filter_upwards [deep (s+t)] with i hi
    rw [mul_add] at hi
    have eq := (h i).g.gap_shift_eq (mul_nonneg (h i).pos.le hs)
      (mul_nonneg (h i).pos.le ht) hi (a i) (A' := m i) le_sup_right
    rw [← eq]
    exact gap_anti_right ((h i).g.postpone_mono _ le_sup_left) _
  exact lm.trans ((Cash.Light.refl b).sup_left k)

private theorem push_check_le (t : ℝ) (g : ∀ i, Mor (X i) (Z i))
    (q : h.Cuts Z) (i) :
    h.push t (h.check g q) i ≤ h.check g (h.push t q) i := by
  change (h i).g.postpone _ _ ≤ (h i).g.c.comap _ ((h i).g.postpone _ _)
  apply ((h i).g.c.map_le ..).mp
  rw [← Gadget.postpone_map]
  exact (h i).g.postpone_mono _ (((h i).g.c.map_le ..).mpr le_rfl)

set_option backward.isDefEq.respectTransparency.types false in
theorem listens_nat {g : ∀ i, Mor (X i) (Z i)} (deep : h.Deep U)
    (l : h.Thick c a) (r : h.Thick c q)
    (z : ∀ n : ℕ, c.Light (h.check g (h.push n q)) (h.push n a)) :
    h.DetectsOne c a g q := by
  refine ⟨l,r, fun t ht => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_ge t
  change c.Light (h.check g (h.push t q)) _
  apply (l.push ht).cancel deep (sub_nonneg.mpr hn)
  apply (Cash.light_of_le (Eventually.of_forall
      (push_check_le ((n:ℝ) - t) g (h.push t q)))).trans
  rw [push_push ht (sub_nonneg.mpr hn), push_push ht (sub_nonneg.mpr hn), add_sub_cancel]
  exact z _

end

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders
