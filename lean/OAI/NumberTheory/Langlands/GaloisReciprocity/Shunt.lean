module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Socket
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowMonic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PlaceLen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg

/-!
# Pullback along a saturated inclusion

For `Sidelight`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Terrain}
  {T U : ETape P L}

/-- Inclusion of tapes (only required properties). E.g. from a saturated
coefficient inclusion. Supports pulling back glyphs/inks lying in the
range (`Low`/`Dark`). -/
structure Shunt (T U : ETape P L) extends Cable T U where
  monic (X w) : (toCable.line X w).Monic
  monoR (p X w a b) : ((P.reduce p a b).map (slot X w)).Monic
  res (X Y w) : slot Y w ≫ₐ U.res X Y w = T.res X Y w ≫ₐ slot X w
  cross (p X Y w a b) :
    (P.reduce p a b).map (slot Y w) ≫ₐ U.cross p X Y w a b =
    T.cross p X Y w a b ≫ₐ (P.reduce p a b).map (slot X w)

namespace Shunt
variable (c : Shunt T U)

abbrev red (p X w a b) := (P.reduce p a b).map (c.slot X w)

theorem rk_line (X w x) : rk ((c.line X w).push x) = rk x :=
  (len R.G).sb_push_monic (c.monic ..) _

theorem len_red (p X w a b x) :
    (P.place p).len ((c.red p X w a b).push x).obj = (P.place p).len x.obj := by
  apply mul_left_cancel₀ (P.place p).weight_ne_zero
  rw [Place.weight_mul_len, Place.weight_mul_len]
  exact R.deg_push_of_monic (c.monoR ..) _

theorem sp (H : P.Valid) (p X w a b x) :
    (c.red p X w a b).push (P.sp p a b (T.S X w) x) =
    P.sp p a b (U.S X w) ((c.line X w).push x) := by
  let := H.spec (Set.mem_univ p)
  exact (P.spec p).push_sp_monic _ _ _ _ (c.monoR ..) _

def glyph (y : Glyph t U) : Glyph t T :=
  fun X w => (c.line X w).pull (y X w)

def ink {p} (i : Ink t U p) : Ink t T p :=
  fun j X w a b => (c.red p X w a b).pull (i j X w a b)

def Low (y : Glyph t U) : Prop :=
  ∀ (X : t.Frame L) w, (c.line X w).push (c.glyph y X w) = y X w

def Dark {p} (i : Ink t U p) : Prop :=
  ∀ j (X : t.Frame L) w {a b}, a ≤ b → (c.red p X w a b).push (c.ink i j X w a b) = i j X w a b

variable {c} {y : Glyph t U}

theorem Low.rank (h : c.Low y) (X w) : rk (c.glyph y X w) = rk (y X w) := by
  rw [← c.rk_line, h]

theorem Low.pure (h : c.Low y) (hy : y.Pure .full) :
    (c.glyph y).Pure .full where
  stable := by
    intro p X u w _ _ le
    apply (c.monic X u).push_injective
    rw [h, ← Mor.seq_push, ← c.rad_line, Mor.seq_push, h]
    exact hy.stable p trivial trivial le
  restrict := by
    intro X Y w _ _ le
    unfold glyph
    rw [← hy.restrict trivial trivial le, ← Mor.seq_pull, ← Mor.seq_pull]
    unfold ETape.resG Cable.line
    rw [Bundle.map_seq_map, Bundle.map_seq_map, c.res]
  split := by
    intro _ _ _ _ s _
    rw [h.rank, h.rank, h.rank, hy.split s trivial]

variable {p : t.good} {i : Ink t U p}

theorem Dark.for_ink (h : c.Dark i) (H : P.Valid) (g : c.Low y)
    (hy : i.For .full y) : (c.ink i).For .full (c.glyph y) where
  zero := by
    intro X w a b _ le
    apply (c.monoR p X w a b).push_injective
    rw [h _ _ _ le, c.sp H, g]
    exact hy.zero trivial le
  periodic := by
    intro j X w a b _ le
    unfold ink; rw [hy.periodic j trivial le]
  restrict := by
    intro j X Y w a b _ _ le ab
    unfold ink red
    rw [← hy.restrict j trivial trivial le ab, ← Mor.seq_pull, ← Mor.seq_pull,
      ← AF.map_seq, ← AF.map_seq, c.res]
  cross := by
    intro j X Y w a b k _ _ g
    unfold ink red
    rw [← hy.cross j trivial trivial g, ← Mor.seq_pull, ← Mor.seq_pull, c.cross]
  pre := by
    intro j X w a b d _ ab bd
    unfold ink red
    rw [← hy.pre j trivial ab bd, ← Mor.seq_pull, ← Mor.seq_pull]
    erw [(P.place p).slide_nat]
  away := by
    intro j q X u w a b ne _ _ le ab
    apply (c.monoR p X u a b).push_injective
    rw [h _ _ _ ab, ← Mor.seq_push, ← AF.map_seq, ← c.rad,
      AF.map_seq, Mor.seq_push, h _ _ _ ab]
    exact hy.away j ne trivial trivial le ab
  suf := by
    intro j X w a b d _ ab bd
    apply (c.monoR p X w b d).push_injective
    rw [h _ _ _ bd, ← Mor.seq_push]
    erw [← (P.place p).slide_nat, Mor.seq_push, h _ _ _ (ab.trans bd)]
    exact hy.suf j trivial ab bd

theorem Low.backed [Full R] [ETape.RankAPI] (h : c.Low y)
    (H : Fit T) (G : Fit U) (hL : t.L ≤ L)
    (py : y.Pure .full) (by' : y.Backed .full) :
    (c.glyph y).Backed .full := by
  have s := (h.pure py).stable
  have st := c.toCable.stencil H G s py.stable (by'.stencil G) (fun _ => rfl)
  obtain ⟨r, _, b⟩ := by'
  exact st.backed H hL s (r := r) (fun X w => (h.rank X w).trans (b.slot trivial))

theorem cheap [Full R] [ETape.DepthAPI] {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (H : Fit T) (G : Fit U) (hy : y.Cheap .full s) :
    (c.glyph y).Cheap .full r := by
  intro ε he
  have h : (c.glyph y).Cheap .full s := hy.pull _ (fun X => ⟨c.slot X _, rfl⟩) hs H G
  obtain ⟨d, hd⟩ := h (ε*r/s) (by positivity)
  refine ⟨d*s/r, ?_⟩
  rw [Glyph.pays_iff] at *
  intro X e
  obtain ⟨z, hz, g⟩ := hd X e
  rw [div_mul_cancel₀ _ hs.ne'] at hz
  refine ⟨z, hz, ?_⟩
  unfold Glyph.budget
  rw [div_mul_cancel₀ _ hr.ne']
  exact g

variable (c)
private theorem lift_mono {A : Ac} [Abel A] (F G : AF Mat A)
    (f : Mor (F Mat.one) (G Mat.one)) (hf : f.Monic) (k) :
    (Mat.liftStrict F G f k).Monic := by
  rw [Mat.liftStrict_eq_lift]
  apply Mor.monic_of_cancel
  intro _ u v h
  apply Mat.ext_pr
  intro i
  apply hf.cancel.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, ← Mat.lift_pr F G, ← Mor.seq_assoc,
    ← Mor.seq_assoc, h]

def array (k) : Shunt (T.array k) (U.array k) where
  slot X w := (T.S X w).objArrayHom (U.S X w) (c.slot X w) k
  tape w := (T.T w).objArrayHom (U.T w) (c.tape w) k
  ev := by
    intros
    rw [T.array_ev, U.array_ev, ← Bundle.objArrayHom_seq,
      ← Bundle.objArrayHom_seq, c.ev]
  rad := by
    intros
    rw [T.array_radS, U.array_radS, ← Bundle.objArrayHom_seq,
      ← Bundle.objArrayHom_seq, c.rad]
  res := by
    intros
    rw [T.array_res, U.array_res, ← Bundle.objArrayHom_seq,
      ← Bundle.objArrayHom_seq, c.res]
  cross := by
    intro p X Y w a b
    erw [T.array_cross, U.array_cross, Place.map_objArrayHom, Place.map_objArrayHom,
      ← Place.arrayHom_seq, ← Place.arrayHom_seq, c.cross]
  monic X w := by
    change (((T.S X w).array k).map _ (Bundle.objArrayHom _ _ _ k)).Monic
    rw [Bundle.map_objArrayHom]
    exact lift_mono _ _ _ (c.monic ..) _
  monoR := by
    intro p X w a b
    erw [Place.map_objArrayHom]
    exact lift_mono _ _ _ (c.monoR ..) _

theorem line_array (k X w) :
    (c.array k).line X w = (T.S X w).genArrayHom (U.S X w) (c.line X w) k :=
  Bundle.map_objArrayHom ..

theorem red_array (k p X w a b) :
    (c.array k).red p X w a b =
    (P.place p).arrayHom a b (T.S X w) (U.S X w) (c.red p X w a b) k :=
  Place.map_objArrayHom ..

end Shunt
end OAI.NumberTheory.Langlands.GaloisReciprocity
