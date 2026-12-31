module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Panels
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Filler

/-!
# Tape links
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt



open scoped Ac

section
variable {B : Bench} {W : Heart} (e : B.Eye W)
variable {G : Type} [AddCommGroup G] {R : Graded B.N G}
variable {x y z : Atom B.N G} {p q r : Pkt B.N G}

def shine {X Y} {g} (f : Car R B.A g X Y) : Car R e.active g X Y :=
  Car.mk (e.map f.arr)

lemma shine_regrade {X Y g h} (f : Car R B.A g X Y) (k : g = h) :
    shine e (f.regrade k) = (shine e f).regrade k := by cases k; rfl

abbrev beam (f : Ent R B.A x y) : Ent R e.active x y := shine e f

lemma beam_zero : beam e (0 : Ent R B.A x y) = 0 := e.map_zero ..

lemma beam_eval (f : Ent R B.A x y) : (beam e f).eval = e.map f.eval := by
  simp [beam,shine,Ent.eval,Car.act]

set_option backward.isDefEq.respectTransparency.types false in
lemma beam_id (x : Atom B.N G) :
    beam e (.id R _ x) = .id _ _ _ := by
  unfold beam Ent.id Ent.ofEq
  rw [shine_regrade]
  congr 1
  simp [shine, Car.pure,Car.arr,Car.mk]

set_option backward.isDefEq.respectTransparency.types false in
lemma beam_seq (f : Ent R B.A x y) (g : Ent R B.A y z) :
    beam e (f.seq g) = (beam e f).seq (beam e g) := by
  simp [beam,Ent.seq,shine,Car.thenTo,Car.act,Car.arr,Car.mk]

set_option backward.isDefEq.respectTransparency.types false in
lemma beam_wr (f : Ent R B.A x y) (u) :
    beam e (f.wr u) = (beam e f).wr u := by
  unfold beam Ent.wr
  rw [shine_regrade]
  simp [shine, Car.whiskR, Car.whiskL, Car.arr, Car.mk]

set_option backward.isDefEq.respectTransparency.types false in
lemma beam_wl (f : Ent R B.A x y) (u) :
    beam e (f.wl u) = (beam e f).wl u := by
  unfold beam Ent.wl
  rw [shine_regrade]
  simp [shine, Car.whiskL, Car.arr, Car.mk]

def silk (f : Mat R B.A p q) : Mat R e.active p q :=
  fun i j => beam e (f.at i j)

lemma silk_at (f : Mat R B.A p q) (i j) :
    (silk e f).at i j = beam e (f.at i j) := rfl

lemma silk_id (p : Pkt B.N G) :
    silk e (.id R _ p) = .id _ _ _ := by
  apply Mat.ext
  intro i j
  rw [silk_at]
  by_cases h : i = j
  · subst i; rw [Mat.id_same,Mat.id_same,beam_id]
  · rw [Mat.id_ne _ _ _ h,Mat.id_ne _ _ _ h,beam_zero]

set_option backward.isDefEq.respectTransparency.types false in
lemma silk_seq (f : Mat R B.A p q) (g : Mat R B.A q r) :
    silk e (f.seq g) = (silk e f).seq (silk e g) := by
  apply Mat.ext
  intro i j
  simp only [silk_at,Mat.seq_at,← beam_seq]
  let d : Ent R B.A (p.term i) (r.term j) →+ Ent R e.active (p.term i) (r.term j) :=
    ⟨⟨beam e,beam_zero e⟩,fun _ _ => e.map_add ..⟩
  exact map_sum d _ _

lemma silk_eval (f : Mat R B.A p q) :
    (silk e f).eval = e.map f.eval := by
  apply Mat.eval_ext
  intro i j
  rw [silk_at,beam_eval,← Mat.eval_cell]
  simp only [e.map_seq,e.map_passive]

lemma silk_wr (f : Mat R B.A p q) (r) : silk e (f.wr r) = (silk e f).wr r := by
  apply Mat.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  rw [silk_at]
  by_cases h : j = l
  · subst l; rw [Mat.wr_same,Mat.wr_same,silk_at,beam_wr]
  · rw [Mat.wr_ne _ _ _ _ h,Mat.wr_ne _ _ _ _ h,beam_zero]

lemma silk_wl (f : Mat R B.A p q) (r) : silk e (f.wl r) = (silk e f).wl r := by
  apply Mat.ext
  rintro ⟨j,i⟩ ⟨l,k⟩
  rw [silk_at]
  by_cases h : j = l
  · subst l; rw [Mat.wl_same,Mat.wl_same,silk_at,beam_wl]
  · rw [Mat.wl_ne _ _ _ _ h,Mat.wl_ne _ _ _ _ h,beam_zero]

end

open Filter Topology Supply PIT Matches Month _root_.CategoryTheory

variable {I : Type} {M : Machine I} {U : UFrame I} {v : Viewer M}

variable {p q : Post M}

def weave (v : Viewer M) (f : Tape M p q) : Link v p q :=
  fun i => silk (v.lamp i).eye (f.val i)

lemma weave_eval (v : Viewer M) (f : Tape M p q) (i) :
    (weave v f i).eval = f.map v.lamp i := silk_eval ..

lemma weave_bank {s} {f : Tape M p q} (h : f.Uses U s) :
    ∀ᶠ i in U.f, Banked (v.lamp i).eye.store (s i) (weave v f i) :=
  h.mono fun i k j l => (v.lamp i).eye.supports_map (k j l)

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt
