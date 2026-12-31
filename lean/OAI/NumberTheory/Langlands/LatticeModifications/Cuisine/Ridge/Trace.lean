module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Traverse
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tandem
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Spray
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Run

/-!
# Tracing tandem syntax through early fresh ridges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge

open PIT Supply Cube Filter
open scoped Ac

variable {I : Type} {M : Machine I} {n : ℕ}
variable {s : Station I} {φ : Flight M n} {m : I → Marker} {a : Batch M.N}
variable {x w : Qty} {y : I → Qty} {c : ℝ}
variable {b : Batch M.N}

lemma clean (h : Shoal s x a) : a.Clean s.U := by
  obtain ⟨_, _, e⟩ := h.width
  exact e.mono fun _ hi j => (hi j).1

lemma shoal_mul (h : Shoal s x a) {D : Type} {q : Sheet M.N D}
    (k : Clear s q) (sp : RoleSpare s.U q.box.use) (d : Fresh s.U a q.box) :
    Shoal s (x + q.tag.width) (a.mul q.box) := by
  have sub := (clean h).use_mul k.clean
  refine ⟨?_, (h.allowed.union k.allowed).mono sub, (h.spare.union sp).mono sub⟩
  obtain ⟨_, n, e⟩ := h.width
  refine ⟨_, n.plus_approach k.approaches, ?_⟩
  filter_upwards [e, k.term, (clean h).cat k.clean d] with i f g cat
  rintro ⟨j, l⟩
  exact ⟨(cat j l).1, by
    rw [(cat j l).2.2, Tokens.width_union (cat j l).2.1, (f j).2, (g l).2]⟩

def Ahead (s : Station I) (B : I → Tokens) :=
  ∀ᶠ i in s.U.f, ∀ m : Marker, m.word ⊆ (s.K i).tokens → s.batch ≤ m.addr.batch →
    (s.K i).Before (B i) m.word

lemma Ahead.mono {B C} (b : Ahead s B) (e : ∀ᶠ i in s.U.f, C i ⊆ B i) : Ahead s C := by
  filter_upwards [b, e] with i h u m hm g
  exact (h m hm g).mono u (by rfl)

variable {S T : Finset ℕ}

private lemma slot_sub (A : Tokens) (S) : A.onSlots S ⊆ A :=
  Finset.filter_subset _ _

private lemma slot_union (A B : Tokens) (S) :
    (A ∪ B).onSlots S = A.onSlots S ∪ B.onSlots S :=
  Finset.filter_union ..

lemma shard_mul (h : Shoal s x a) (ha : Shard s S a)
    (k : b.Clean s.U) (e : Ahead s b.use) (d : Fresh s.U a b) :
    Shard s S (a.mul b) := by
  filter_upwards [ha, e, (clean h).cat k d, h.allowed.valid] with i hh earlier cat ok
  rintro ⟨j, l⟩
  obtain ⟨m, mark, slots, gate⟩ := hh j
  refine ⟨m, ?_, slots, gate⟩
  rw [(cat j l).2.2, slot_union]
  apply mark.union
  by_cases ne : (s.F.onSlots S).Nonempty
  · have sub := (((mark.subset.trans (slot_sub ..)).trans (a.subset_use ..)).trans ok)
    exact (earlier m sub (gate ne)).mono ((slot_sub ..).trans (b.subset_use ..)) (by rfl)
  · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
    have zero : m.word = ∅ := by simp [Marker.word, slots, empty, Face.slots]
    intro _ _ _ ny
    simp [zero] at ny

lemma fresh_step (h : φ.Valid s w) (d : apartFrom s a.use φ.all) (v : Vtx n) :
    Fresh s.U a (φ.load v) :=
  (d.and (stepped_use h v)).mono fun _ i => i.1.mono_right i.2

variable {p : Lamps M}

lemma tandem_step (h : φ.Valid s w) (e : Soon s φ) (d : apartFrom s a.use φ.all)
    (ha : Tandem s p S T x a) (v : Vtx n) (room : HasRoom s.U p (a.mul (φ.load v))) :
    Tandem s p S T (x + level v • w) (a.mul (φ.load v)) := by
  have q := stepped_parcel h v
  have r := Ahead.mono e (stepped_use h v)
  have f := fresh_step h d v
  exact ⟨shoal_mul ha.toShoal q.toClear q.usage.spare.roleSpare f,
    white_add ha.white (stepped_support h v) (stepped_nonneg h v),
    shard_mul ha.toShoal ha.left q.clean r f, shard_mul ha.toShoal ha.right q.clean r f, room⟩

lemma spray_step (h : φ.Valid s w) (e : Soon s φ) (st : IsSteps s.U φ) (v : Vtx n) :
    Tide.Spray s (level v • w) (fill φ.Y v) := by
  have sub : ∀ᶠ i in s.U.f, fill φ.Y v i ⊆ φ.all i :=
    .of_forall (φ.fill_sub v)
  have u := h.setup.usage.mono sub
  refine ⟨u.toAllowed, u.spare.roleSpare, stepped_width h v, stepped_nonneg h v,
    stepped_support h v, ?_, Ahead.mono e sub⟩
  exact st.mono fun i hi t ht => hi t (φ.fill_sub _ _ ht)

lemma neutral_wr_congr {y y' : Batch M.N} {f : Tape M a b}
    (e : ∀ᶠ i in s.U.f, y i = y' i) (n : (f.wr y).Neutral s p) : (f.wr y').Neutral s p := by
  have eq (i) (c : y i = y' i) :
      ((f.wr y).map p i).ker.obj = ((f.wr y').map p i).ker.obj ∧
      ((f.wr y).map p i).range.quot = ((f.wr y').map p i).range.quot := by
    let map (z : Pkt (M.N i) Grade) := (p i).eye.map (M.fire i ((f.val i).wr z))
    exact ⟨congrArg (fun z => (map z).ker.obj) c, congrArg (fun z => (map z).range.quot) c⟩
  exact ⟨n.1.congr' (e.mono fun i hi => congrArg _ (eq i hi).1),
    n.2.congr' (e.mono fun i hi => congrArg _ (eq i hi).2)⟩

lemma hardy_step {f : Tape M a b} (g : Tide.Hardy s p f) :
    ∃ A, RoleSpare s.U A ∧
      ∀ {w n} {φ : Flight M n}, φ.Valid s w → Soon s φ → IsSteps s.U φ → apartFrom s A φ.all →
        ∀ v, (f.wr (φ.load v)).Neutral s p := by
  obtain ⟨A, sp, k⟩ := g
  refine ⟨A, sp, ?_⟩
  intro w n φ h e st d v
  exact neutral_wr_congr ((stepped_load h v).mono fun _ x => x.symm) <|
    k (spray_step h e st v) (d.mono fun i x => x.mono_right (φ.fill_sub _ _)) _ h.setup.rank

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge
