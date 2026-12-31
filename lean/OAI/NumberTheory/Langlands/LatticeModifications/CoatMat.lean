module

public import OAI.NumberTheory.Langlands.LatticeModifications.BenchDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Chart
public import OAI.NumberTheory.Langlands.Sq.SqSquare
public import OAI.NumberTheory.Langlands.BiproConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Eval

/-!
# Legality of carriers saturated at a measurement Eye

A coat and an ink on the integral carriers. If ink is saturated at an
observation eye, legality is detected there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat

open scoped Ac

variable {b : Bench} {G : Type} [AddCommGroup G]
variable {H : Heart} (e : b.Eye H)
variable {R : Graded b.N G} {X Y : b.N} {g h k : G}
variable {c : Coat R} (d : c.Ink b.A)

/-- Saturated legality predicate on ambient arrows. -/
def Medium.Deep (d : Medium b.A) : Prop :=
  ∀ ⦃X Y : b.N⦄ ⦃f g : b.Arr X Y⦄, e.map f = e.map g → d.ok f → d.ok g

/-- Saturated legality predicate on ambient arrows. -/
def Ink.Deep : Prop := d.toMedium.Deep e

abbrev Negative (c : Coat R) (X g) := c.chart e.eval X g

variable {f : Car R b.A g X Y} {u : Car c.B b.A g X Y}

theorem Rep.has (hf : c.Rep f u) (x) :
    (c.Negative e Y g).has ((e.map u.arr) x) ((e.map f.arr) x) := by
  simp only [Negative, chart_has, ← Mor.seq_apply, ← e.map_passive, ← e.map_seq,
    ← Car.arr_push]
  rw [hf]

theorem Rep.square (hf : c.Rep f u) (a : h + g = k) :
    (c.Negative e X h).Square (c.Negative e Y k) (e.map (u.act a)) (e.map (f.act a)) := by
  intro x y he
  simp only [Negative, chart_has, ← Mor.seq_apply, ← e.map_passive, ← e.map_seq] at he ⊢
  rw [Car.push_act, Car.push_act, e.map_seq, e.map_seq, Mor.seq_apply, Mor.seq_apply, he, hf]

private theorem remedy (f : Car R b.A g X Y) (t : b.Arr X (Y ⊗ₒ c.B.v g))
    (ht : ∀ x, (c.Negative e Y g).has (e.map t x) (e.map f.arr x)) :
    ∃ u, c.Rep f u ∧ e.map t = e.map u.arr := by
  let D := (f.push c.i).arr - t ≫ₐ b.F.map (Y ◁ₐ c.π.app g)
  refine ⟨.mk (t + D ≫ₐ b.F.map (Y ◁ₐ c.σ g)), ?_, ?_⟩
  · apply Car.ext
    rw [Car.arr_push (f := Car.mk _), Car.arr_mk, Mor.add_seq, Mor.seq_assoc, ← b.F.map_seq,
      ← wl_seq, c.σπ, tMap_aid, b.F.map_aid, Mor.seq_aid]
    unfold D
    rw [add_sub_cancel]
  · have h : e.map D = 0 := by
      unfold D
      rw [e.map_sub, sub_eq_zero]
      apply Mor.ext
      intro x
      rw [Car.arr_push, e.map_seq, e.map_seq, Mor.seq_apply, Mor.seq_apply]
      exact chart_has.mp (ht x)
    rw [Car.arr_mk, e.map_add, e.map_seq, h, Mor.zero_seq, add_zero]

variable {e d}

theorem Ink.Deep.legal (s : d.Deep e) {t : b.Arr X (Y ⊗ₒ c.B.v g)} (ok : d.ok t)
    (ht : ∀ x, (c.Negative e Y g).has (e.map t x) (e.map f.arr x)) :
    d.Legal f := by
  obtain ⟨u,h,he⟩ := remedy e f t ht
  exact ⟨u,h,s he ok⟩

theorem Ink.Deep.eq (s : d.Deep e) {f₂ : Car R b.A g X Y} (hf : d.Legal f)
    (he : e.map f₂.arr = e.map f.arr) : d.Legal f₂ := by
  obtain ⟨_, h, ok⟩ := hf
  exact s.legal ok (fun _ => by rw [he]; exact h.has e _)

theorem negative_descend_eq {x y}
    (hx : (c.Negative e Y g).has (e.map u.arr x) y) :
    (e.map (descend u).arr) x = y := by
  rw [descend, Car.arr_mk, e.map_seq, Mor.seq_apply, e.map_passive, wl_seq, AF.map_seq,
    Mor.seq_apply, ← chart_has.mp hx, ← Mor.seq_apply, ← AF.map_seq, ← wl_seq, c.iρ,
    tMap_aid, AF.map_aid, Mor.aid_apply]

theorem negative_descend (hu : (e.map u.arr).range ≤ (c.Negative e Y g).hi) (x) :
    (c.Negative e Y g).has (e.map u.arr x) (e.map (descend u).arr x) := by
  obtain ⟨y,h⟩ := Sq.mem_hi _ |>.mp (hu ⟨x, rfl⟩)
  rwa [negative_descend_eq h]

theorem Ink.Deep.descend (s : d.Deep e) (ok : d.ok u.arr)
    (hu : (e.map u.arr).range ≤ (c.Negative e Y g).hi) :
    d.Legal (Coat.descend u) :=
  s.legal ok (negative_descend hu)

end OAI.NumberTheory.Langlands.LatticeModifications.Coat

end
end

/-!
# Charts on packets: direct sums of subquotients

We often work with a custom biproduct as the ambient wire, since there may be
no reason for the default choice to specialize.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {C : Ac} [Abel C] {ι : Type*} [Finite ι] {X Y : ι → C}
variable (p : BiproData X) (q : BiproData Y)
variable (z : ∀ i, Sq (X i) (Y i))

theorem bundle_ext {x y : El p.obj} (h : ∀ i, p.proj i x = p.proj i y) :
    x = y := by
  apply p.iso.hom_monic
  exact bipro.el_ext fun _ => by rw [← Mor.seq_apply, ← Mor.seq_apply, p.iso_hom_proj, h]

theorem coat_bundle_exists (x : ∀ i, El (X i)) : ∃ t : El p.obj, ∀ i, p.proj i t = x i :=
  ⟨p.iso.inv (bipro.tuple x), fun _ => by rw [← Mor.seq_apply, p.iso_inv_proj, bipro.proj_tuple]⟩

def bundle : Sq p.obj q.obj where
  rel :=
    (bipro.lift fun i => bip.map (p.proj i) (q.proj i)).pull
      (Sb.prodPi (fun i => (z i).rel))
  single := by
    simp only [Mor.mem_pull, Sb.mem_prodPi, Sq.mem_rel, bipro.lift_apply, bipro.proj_tuple,
      bip.map_apply, bip.fst_pair, bip.snd_pair]
    intro _ _ _ a b
    exact bundle_ext q fun i => (z i).uniq (a i) (b i)
  onto y := by
    choose a h using fun i => (z i).exists_has (q.proj i y)
    obtain ⟨x,r⟩ := coat_bundle_exists p a
    exact ⟨x, by simp [r, h]⟩

theorem bundle_has {x y} :
    (bundle p q z).has x y ↔ ∀ i, (z i).has (p.proj i x) (q.proj i y) := by
  rw [Sq.has, bundle]
  simp

theorem bundle_proj (i) :
    (bundle p q z).Square (z i) (p.proj i) (q.proj i) :=
  fun _ _ h => (bundle_has ..).mp h i

theorem bundle_incl (i) :
    (z i).Square (bundle p q z) (p.incl i) (q.incl i) := by
  intro _ _ h
  rw [bundle_has]
  intro j
  rw [← Mor.seq_apply, ← Mor.seq_apply]
  by_cases e : i = j
  · subst j; rwa [p.diag, q.diag, Mor.aid_apply, Mor.aid_apply]
  · rw [p.off e, q.off e, Mor.zero_apply, Mor.zero_apply]
    exact Sq.has_zero _

end OAI.NumberTheory.Langlands.LatticeModifications

end
end

/-!
# Specializable packet charts and arrows

A matrix of legal entries has an ambient inked lift of its evaluation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat

open scoped Ac

variable {b : Bench} {G : Type} [AddCommGroup G]
variable {H : Heart} {e : b.Eye H}
variable {R : Graded b.N G} {X Y : b.N} {g h k : G}
variable {c : Coat R} (d : c.Ink b.A)

/-- A mount: a chart exhibiting an output object as a subquotient of
an ambient object. -/
structure Mount (e : b.Eye H) where
  wire : b.N
  obj : H.C
  q : Sq (e.eval wire) obj

namespace Mount

variable (m n : Mount e)

/-- An ambient representative of an arrow on outputs. -/
def Fits (a : b.Arr m.wire n.wire) (f : Mor m.obj n.obj) : Prop :=
  m.q.Square n.q (e.map a) f

@[instance_reducible]
def clip {V} (s : Sq m.obj V) : Mount e where
  wire := m.wire
  obj := V
  q := m.q.seq s

@[instance_reducible]
def plain (e : b.Eye H) (X : b.N) : Mount e where
  wire := X
  obj := e.eval X
  q := .refl _

end Mount

namespace Ink

variable (m n : Mount e)

/-- Visible arrow on outputs: has an ambient representative in ink. -/
def Visible (f : Mor m.obj n.obj) : Prop :=
  ∃ a, d.ok a ∧ m.Fits n a f

theorem visible_zero : d.Visible m n 0 :=
  ⟨_, d.zero, by rw [Mount.Fits, e.map_zero]; exact Sq.square_zero ..⟩

theorem visible_id : d.Visible m m (aid _) :=
  ⟨_, d.id _, by rw [Mount.Fits, e.map_aid]; exact Sq.square_aid _⟩

variable {d m n} {f g : Mor m.obj n.obj}

theorem Visible.clip {V W} {s : Sq m.obj V} {t : Sq n.obj W} {u}
    (h : d.Visible m n f) (hs : s.Square t f u) :
    d.Visible (m.clip s) (n.clip t) u := by
  obtain ⟨_,ok,h⟩ := h
  exact ⟨_, ok, Sq.Square.horiz h hs⟩

theorem Visible.add (h : d.Visible m n f) (k : d.Visible m n g) :
    d.Visible m n (f + g) := by
  obtain ⟨_,ok,h⟩ := h
  obtain ⟨_,ok',k⟩ := k
  exact ⟨_, d.add ok ok', by rw [Mount.Fits, e.map_add]; exact Sq.Square.add h k⟩

theorem Visible.neg (h : d.Visible m n f) : d.Visible m n (-f) := by
  obtain ⟨_,ok,h⟩ := h
  exact ⟨_, d.neg ok, by rw [Mount.Fits, e.map_neg]; exact Sq.Square.neg h⟩

theorem Visible.seq {p} {u} (h : d.Visible m n f) (k : d.Visible n p u) :
    d.Visible m p (f ≫ₐ u) := by
  obtain ⟨_,ok,h⟩ := h
  obtain ⟨_,ok',k⟩ := k
  exact ⟨_, d.seq ok ok', by rw [Mount.Fits, e.map_seq]; exact Sq.Square.seq h k⟩

theorem visible_sum {ι : Type*} (s : Finset ι) (f : ι → Mor m.obj n.obj)
    (h : ∀ i, d.Visible m n (f i)) :
    d.Visible m n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using d.visible_zero m n
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

end Ink

variable (c e)

@[instance_reducible]
def plate (X : b.N) (g : G) : Mount e where
  wire := X ⊗ₒ c.B.v g
  obj := e.eval (X ⊗ₒ R.v g)
  q := c.Negative e X g

variable {c d}

theorem Ink.Legal.visible_act {f : Car R b.A g X Y} (hf : d.Legal f) (a : h + g = k) :
    d.Visible (c.plate e X h) (c.plate e Y k) (e.map (f.act a)) := by
  obtain ⟨_,h,ok⟩ := hf
  exact ⟨_, d.act ok a, h.square e a⟩

theorem Ink.Legal.visible_arr {f : Car R b.A g X Y} (hf : d.Legal f) :
    d.Visible (.plain e X) (c.plate e Y g) (e.map f.arr) := by
  obtain ⟨_,h,ok⟩ := hf
  refine ⟨_, ok, fun _ _ hxy => ?_⟩
  rw [Sq.refl_has.mp hxy]
  exact h.has e _

theorem Ink.Deep.legal_iff {e : b.Eye H} (s : d.Deep e) (f : Car R b.A g X Y) :
    d.Legal f ↔ d.Visible (.plain e X) (c.plate e Y g) (e.map f.arr) := by
  refine ⟨fun h => h.visible_arr e, ?_⟩
  rintro ⟨_,ok,h⟩
  exact s.legal ok fun _ => h (Sq.refl_has.mpr rfl)

namespace Ink

open CategoryTheory.Langlands

variable (d)

/-- A selection of passive biproducts with structural maps in ink. -/
structure Adder where
  sum (ι : Fidx) (X : ι → b.N) : BiproData X
  incl (ι X i) : d.ok (b.F.map ((sum ι X).incl i))
  proj (ι X i) : d.ok (b.F.map ((sum ι X).proj i))

namespace Adder

variable {d e} (v : d.Adder)

section

variable (ι : Fidx) (m : ι → Mount e) (s : BiproData (fun i => (m i).obj))

@[instance_reducible]
def gather : Mount e where
  wire := (v.sum ι (fun i => (m i).wire)).obj
  obj := s.obj
  q := bundle (e.eval.mapBipro _) s (fun i => (m i).q)

theorem visible_incl (i) : d.Visible (m i) (v.gather ι m s) (s.incl i) :=
  ⟨_, v.incl ι (fun i => (m i).wire) i,
    bundle_incl _ s (fun i => (m i).q) i⟩

theorem visible_proj (i) : d.Visible (v.gather ι m s) (m i) (s.proj i) :=
  ⟨_, v.proj .., bundle_proj ..⟩

variable {ι m s} {n : Mount e}

theorem visible_in {f} (h : ∀ i, d.Visible n (m i) (f ≫ₐ s.proj i)) :
    d.Visible n (v.gather ι m s) f := by
  rw [← Mor.seq_aid f, ← s.total, Mor.seq_sum]
  apply visible_sum
  intro i
  rw [← Mor.seq_assoc]
  exact (h i).seq (v.visible_incl ..)

theorem visible_out {f} (h : ∀ i, d.Visible (m i) n (s.incl i ≫ₐ f)) :
    d.Visible (v.gather ι m s) n f := by
  rw [← Mor.aid_seq f, ← s.total, Mor.sum_seq]
  apply visible_sum
  intro i
  rw [Mor.seq_assoc]
  exact (v.visible_proj ..).seq (h i)

end

variable (e)

@[instance_reducible]
def packet (p : Pkt b.N G) : Mount e :=
  v.gather p.idx (fun i => c.plate e (p.term i).aux (p.term i).g) (p.sum R e.eval)

theorem visible_eval {p q : Pkt b.N G} {f : Mat R b.A p q}
    (hf : ∀ i j, d.Legal (f.at i j)) :
    d.Visible (v.packet e p) (v.packet e q) (e.map f.eval) := by
  apply v.visible_in
  intro j
  apply v.visible_out
  intro i
  change d.Visible (c.plate e (p.term i).aux (p.term i).g) (c.plate e (q.term j).aux (q.term j).g)
    (e.eval.map (p.incl R i) ≫ₐ e.map f.eval ≫ₐ e.eval.map (q.proj R j))
  rw [← e.map_passive, ← e.map_passive, ← e.map_seq, ← e.map_seq, f.eval_cell]
  exact (hf i j).visible_act e _

end Adder

end Ink

end OAI.NumberTheory.Langlands.LatticeModifications.Coat
