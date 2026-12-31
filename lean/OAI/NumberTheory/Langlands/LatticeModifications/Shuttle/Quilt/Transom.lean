module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Surf
public import OAI.NumberTheory.Langlands.LatticeModifications.Console.Screen
public import OAI.NumberTheory.Langlands.GenerationAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Translocation

/-!
# Looking through moved PP lenses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt



open scoped Ac

variable {G : Type} [AddCommGroup G] {B : Bench} {W : Heart}
variable {R : Graded B.N G} {e : B.Eye W} {m : B.S.Move}
variable {p q x y z : Pkt B.N G}

/-- A move of the output category. -/
structure Transom (e : B.Eye W) (m : B.S.Move) where
  fn : AF W.C W.C
  scales : fn.Scales 1
  here (X) : IsoA (fn (e.eval X)) (e.eval X)
  move {X Y} (f : Mor (e.eval X) (e.eval Y)) :
    fn.map f ≫ₐ (here Y).hom = (here X).hom ≫ₐ e.store.move m f

lemma transom [ZoomKit] (h : Console.Live e) : Nonempty (Transom e m) := by
  obtain ⟨w⟩ := ZoomKit.exists_zoom e.active B.rank h.cover B.rank_nonneg e.rk_wr
  obtain ⟨v⟩ := ZoomKit.exists_move e.store w h.cover m
  exact ⟨⟨v.fn.toAF,v.scales,v.here,v.move⟩⟩

variable (s : Console.Screen R e) (t : Transom e m)

abbrev lens (x) := (s.E x).seq t.fn

lemma lens_exact (x) : (lens s t x).Exact := (s.exact x).seq t.scales.exact

lemma lens_len (x X) : len _ (lens s t x X) = len _ (s.E x X) :=
  (t.scales.len_mul _).trans (one_mul _)

/-- Lens on one packet. -/
def frame (a : s.Funded x) (p : Pkt B.N G) :
    IsoA (lens s t x (s.j p)) (e.eval ((p.mul x).val R)) :=
  (t.fn.iso ((s.read x a).app p)).trans (t.here _)

lemma frame_nat (a : s.Funded x) (f : Mat R e.active p q) :
    (lens s t x).map (s.j.map f) ≫ₐ (frame s t a q).hom =
    (frame s t a p).hom ≫ₐ ((surf e.store m f).wr x).eval := by
  let i (p : Pkt B.N G) : IsoA (s.E x (s.j p)) (e.eval ((p.mul x).val R)) :=
    (s.read x a).app p
  have h : (s.E x).map (s.j.map f) ≫ₐ (i q).hom =
      (i p).hom ≫ₐ (f.wr x).eval :=
    (s.read x a).natural f
  change t.fn.map ((s.E x).map (s.j.map f)) ≫ₐ t.fn.map (i q).hom ≫ₐ (t.here _).hom =
    (t.fn.map (i p).hom ≫ₐ (t.here _).hom) ≫ₐ _
  rw [← Mor.seq_assoc, ← AF.map_seq, h, AF.map_seq, Mor.seq_assoc, t.move,
    ← surf_wr, surf_eval, Mor.seq_assoc]

/-- Interchange with all moved matrices. -/
def Slides (m : B.S.Move) (f : Mat R e.active x y) : Prop :=
  ∀ {p q} (g : Mat R e.active p q), (surf e.store m g).Commute f

lemma slides {r} (d : Disjoint (B.S.act m ⊤) r)
    {f : Mat R e.active x y} (h : Banked e.store r f) : Slides m f :=
  fun g => (bank_surf _ _ g).commute h d

variable [GenerationAPI]
variable (a : s.Funded x) (b : s.Funded y) (c : s.Funded z)

def Clears (a : s.Funded x) (b : s.Funded y) (f : Mat R e.active x y)
    (v : AT (lens s t x) (lens s t y)) : Prop :=
  ∀ p, v.app (s.j p) ≫ₐ (frame s t b p).hom =
    (frame s t a p).hom ≫ₐ (f.wl p).eval

lemma clear {f : Mat R e.active x y} (h : Slides m f) :
    ∃ v, Clears s t a b f v := by
  let j (p) :=
    ((frame s t a p).hom ≫ₐ (f.wl p).eval) ≫ₐ (frame s t b p).inv
  have w (p) : j p ≫ₐ (frame s t b p).hom =
      (frame s t a p).hom ≫ₐ (f.wl p).eval := by simp [j]
  have nat {p q} (g : Mat R e.active p q) :
      (lens s t x).map (s.j.map g) ≫ₐ j q =
      j p ≫ₐ (lens s t y).map (s.j.map g) := by
    apply (frame s t b q).hom_monic.cancel.mp
    rw [Mor.seq_assoc,w,← Mor.seq_assoc,frame_nat, Mor.seq_assoc]
    rw [← Mat.eval_seq, (h g).interchange, Mat.eval_seq, ← Mor.seq_assoc, ← w]
    rw [Mor.seq_assoc, Mor.seq_assoc (j p), frame_nat]
  obtain ⟨v,e⟩ := (s.generates.naturals W.C).lift
    (lens_exact s t x) (lens_exact s t y) ⟨j,nat⟩
  exact ⟨v, fun p => (congrArg (· ≫ₐ _) (e p)).trans (w p)⟩

variable {s t a b c} {f : Mat R e.active x y}

lemma Clears.unique {v w} (hv : Clears s t a b f v) (hw : Clears s t a b f w) :
    v = w :=
  (s.generates.naturals W.C).ext (lens_exact ..) (lens_exact ..) _ _
    (fun p => (frame s t b p).hom_monic.cancel.mp ((hv p).trans (hw p).symm))

set_option backward.isDefEq.respectTransparency.types false in
omit [GenerationAPI] in
lemma clears_id :
    Clears s t a a (.id _ _ _) (.id _) := by
  intro p
  simp [Mat.wl_id]

set_option backward.isDefEq.respectTransparency.types false in
omit [GenerationAPI] in
lemma Clears.seq {g : Mat R e.active y z}
    {v w} (hv : Clears s t a b f v) (hw : Clears s t b c g w) :
    Clears s t a c (f.seq g) (v.seq w) := by
  intro p
  rw [AT.seq_app, Mor.seq_assoc, hw p, ← Mor.seq_assoc, hv p, Mor.seq_assoc,
    Mat.wl_seq, Mat.eval_seq]

/- Total clearing operator. -/
open Classical in
def slide (s : Console.Screen R e) (t : Transom e m) (f : Mat R e.active x y) :
    AT (lens s t x) (lens s t y) :=
  if h : s.Funded x ∧ s.Funded y ∧ Slides m f
  then (clear s t h.1 h.2.1 h.2.2).choose
  else 0

lemma slide_spec (a : s.Funded x) (b : s.Funded y) (h : Slides m f) :
    Clears s t a b f (slide s t f) := by
  rw [slide,dite_eq_left ⟨a,b,h⟩]; exact (clear s t a b h).choose_spec

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt
