module

public import OAI.NumberTheory.Langlands.Segment

/-!
# System on intervals

`R.loose p`: new system whose rows are segments (rational intervals) of R
with the given endpoint policy. Arrows are ambient row arrows carrying both
endpoints forward. Structural data are specified explicitly on the row, allowing
definitional equality e.g. with R when using whole segments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR
open scoped Ac

variable {I : Type} {n : I → ℝ} {R : AR n} {p : Policy}

theorem d_of_isZero {X : R.C} (h : IsZeroA (R.gen X)) (U : Sb (R.gen X)) :
    R.d X U = 0 := by
  rw [← Mor.aid_push U, h, Mor.zero_push, R.d_bot]

namespace Loose

def hom (s t : R.Segment p) :
    AddSubgroup (Mor s.x t.x × Mor s.g t.g × (∀ v, Mor (s.w v) (t.w v))) where
  carrier := {f | s.q.Square t.q (R.gen.map f.1) f.2.1 ∧
    ∀ v a b, ((s.slice v).seg a b).Square ((t.slice v).seg a b)
      ((R.winAt v a b).map f.1) ((f.2.2 v).seg a b)}
  zero_mem' := ⟨by rw [Prod.fst_zero, AF.map_zero]; exact Sq.square_zero .., fun v a b => by
    rw [Prod.fst_zero, AF.map_zero]; exact Sq.square_zero ..⟩
  add_mem' {f g} hf hg := ⟨by rw [Prod.fst_add, AF.map_add]; exact hf.1.add hg.1, fun v a b => by
    rw [Prod.fst_add, AF.map_add]; exact (hf.2 v a b).add (hg.2 v a b)⟩
  neg_mem' {f} hf := ⟨by rw [Prod.fst_neg, AF.map_neg]; exact hf.1.neg, fun v a b => by
    rw [Prod.fst_neg, AF.map_neg]; exact (hf.2 v a b).neg⟩

theorem hom_ext {s t : R.Segment p} {f g : hom s t} (h : f.val.1 = g.val.1) : f = g := by
  refine Subtype.ext (Prod.ext h (Prod.ext (f.property.1.unique ?_) ?_))
  · rw [h]
    exact g.property.1
  · refine funext fun v => Mor.seg_ext fun a b => (f.property.2 v a b).unique ?_
    rw [h]
    exact g.property.2 v a b

variable (R p)

@[instance_reducible]
def cat : Ac where
  Carrier := R.Segment p
  Hom s t := hom s t
  id s := ⟨⟨aid s.x, aid s.g, fun v => aid (s.w v)⟩,
    by dsimp only; rw [AF.map_aid]; exact s.q.square_aid,
    fun v a b => by dsimp only; rw [AF.map_aid]; exact Sq.square_aid _⟩
  seq f g := ⟨⟨f.val.1 ≫ₐ g.val.1, f.val.2.1 ≫ₐ g.val.2.1,
    fun v => f.val.2.2 v ≫ₐ g.val.2.2 v⟩,
    by dsimp only; rw [AF.map_seq]; exact f.property.1.seq g.property.1,
    fun v a b => by
      dsimp only; rw [AF.map_seq]; exact (f.property.2 v a b).seq (g.property.2 v a b)⟩
  id_seq f := hom_ext (Mor.aid_seq f.val.1)
  seq_id f := hom_ext (Mor.seq_aid f.val.1)
  seq_assoc f g h := hom_ext (Mor.seq_assoc f.val.1 g.val.1 h.val.1)
  add_seq f f' g := hom_ext (Mor.add_seq f.val.1 f'.val.1 g.val.1)
  seq_add f g g' := hom_ext (Mor.seq_add f.val.1 g.val.1 g'.val.1)
  zero := .whole p 0 (fun _ => d_of_isZero (R.gen.map_isZero (.zero _)) ⊤)
  id_zero := hom_ext (Mor.aid_zero R.C)
  plus := Segment.plus
  fst {s t} := ⟨⟨bip.fst, bip.fst, fun _ => bip.fst⟩, R.gen.prodSq_fst s.q t.q,
    fun v a b => (R.winAt v a b).prodSq_fst ((s.slice v).seg a b) ((t.slice v).seg a b)⟩
  snd {s t} := ⟨⟨bip.snd, bip.snd, fun _ => bip.snd⟩, R.gen.prodSq_snd s.q t.q,
    fun v a b => (R.winAt v a b).prodSq_snd ((s.slice v).seg a b) ((t.slice v).seg a b)⟩
  inl {s t} := ⟨⟨bip.inl, bip.inl, fun _ => bip.inl⟩, R.gen.prodSq_inl s.q t.q,
    fun v a b => (R.winAt v a b).prodSq_inl ((s.slice v).seg a b) ((t.slice v).seg a b)⟩
  inr {s t} := ⟨⟨bip.inr, bip.inr, fun _ => bip.inr⟩, R.gen.prodSq_inr s.q t.q,
    fun v a b => (R.winAt v a b).prodSq_inr ((s.slice v).seg a b) ((t.slice v).seg a b)⟩
  inl_fst s t := hom_ext (bip.inl_fst s.x t.x)
  inl_snd s t := hom_ext (bip.inl_snd s.x t.x)
  inr_fst s t := hom_ext (bip.inr_fst s.x t.x)
  inr_snd s t := hom_ext (bip.inr_snd s.x t.x)
  total s t := hom_ext (bip.total s.x t.x)

@[instance_reducible]
def gen : AF (cat R p) R.G where
  obj s := s.g
  map f := f.val.2.1
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

@[instance_reducible]
def win (v : I) : AF (cat R p) (Win (R.L v)) where
  obj s := s.w v
  map f := f.val.2.2 v
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

@[instance_reducible]
def ambient : AF (cat R p) R.C where
  obj s := s.x
  map f := f.val.1
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

variable {R p} {s t : cat R p}

theorem iso_square (e : IsoA s t) :
    s.q.Square t.q
      (R.gen.iso ((ambient R p).iso e)).hom ((gen R p).iso e).hom :=
  e.hom.property.1

theorem d_iso (e : IsoA s t) (U : Sb s.g) :
    t.d (((gen R p).map e.hom).push U) = s.d U := by
  have aux (V : Sb s.g) : R.d t.x (t.q.pull (((gen R p).map e.hom).push V)) =
      R.d s.x (s.q.pull V) := by
    have he := (iso_square e).push_pull_iso (iso_square e.symm) V
    exact (congrArg (R.d t.x) he.symm).trans (R.d_iso ((ambient R p).iso e) _)
  rw [s.d_eq, t.d_eq, aux U]
  have : R.d t.x t.q.lo = R.d s.x s.q.lo := by simpa using aux ⊥
  rw [this]

theorem gen_bipIso_inv (s t : cat R p) :
    ((gen R p).bipIso s t).inv = aid (bip s.g t.g) :=
  bip.total ..

theorem d_bip (s t : cat R p) (U : Sb ((gen R p) s)) (V : Sb ((gen R p) t)) :
    (bip s t).d (((gen R p).bipIso s t).inv.push (U.prod V)) = s.d U + t.d V := by
  erw [gen_bipIso_inv, Mor.aid_push]
  exact s.plus_d t U V

theorem sp_natural (v : I) (f : Mor s t) {U : Sb s.g} {V : Sb t.g}
    (h : ((gen R p).map f).push U ≤ V) (a b : ℝ) :
    (((win R p v).map f).seg a b).push (s.sp v U a b) ≤ t.sp v V a b := by
  apply (f.property.2 v a b).push_le_iff.mpr
  rw [s.pull_sp, t.pull_sp]
  exact R.sp_natural v _ (f.property.1.push_le_iff.mp h) a b

end Loose

variable (R p)

/-- AR system on intervals. -/
@[instance_reducible]
def loose : AR n where
  n_pos := R.n_pos
  C := Loose.cat R p
  G := R.G
  L := R.L
  gen := Loose.gen R p
  win := Loose.win R p
  win_law v s := s.law v
  sp v {s} := s.sp v
  sp_strict v {s} := s.sp_strict v
  sp_natural v _ _ f := Loose.sp_natural v f
  d s := s.d
  d_bdd s := s.d_bdd
  d_usc s := s.d_usc
  d_bot s := s.d_bot
  d_top_ne_bot s := s.d_top_ne_bot
  d_bip := Loose.d_bip
  d_iso := Loose.d_iso
  angle s := s.angle

@[instance_reducible]
def Segment.row {R : AR n} {p : Policy} (s : R.Segment p) : (R.loose p).C := s

/-- Ambient row. -/
@[instance_reducible]
def outer : AF (R.loose p).C R.C := Loose.ambient R p

theorem outer_faithful : (R.outer p).Faithful := fun _ _ _ _ => Loose.hom_ext

variable {R p} {s t : (R.loose p).C}

/-- View a loose row as a segment (identity). -/
@[instance_reducible]
def _root_.OAI.NumberTheory.Langlands.Ac.Obj.segment (s : (R.loose p).C) : R.Segment p := s

theorem square (f : Mor s t) :
    s.segment.q.Square t.segment.q (R.gen.map ((R.outer p).map f)) ((R.loose p).gen.map f) :=
  f.property.1

theorem win_square (f : Mor s t) (v : I) (a b : ℝ) :
    ((s.segment.slice v).seg a b).Square ((t.segment.slice v).seg a b)
      ((R.winAt v a b).map ((R.outer p).map f)) (((R.loose p).winAt v a b).map f) :=
  f.property.2 v a b

/-- Loose arrow with explicit components. -/
@[instance_reducible]
def looseMor (f : Mor s.segment.x t.segment.x) (g : Mor s.segment.g t.segment.g)
    (w : ∀ v, Mor (s.segment.w v) (t.segment.w v))
    (hg : s.segment.q.Square t.segment.q (R.gen.map f) g)
    (hw : ∀ v a b,
      ((s.segment.slice v).seg a b).Square ((t.segment.slice v).seg a b)
        ((R.winAt v a b).map f) ((w v).seg a b)) :
    Mor s t :=
  ⟨⟨f, g, w⟩, hg, hw⟩

theorem exists_win_square (f : Mor s.segment.x t.segment.x)
    (hf : s.segment.q.Carries t.segment.q (R.gen.map f)) (v : I) :
    ∃ w : Mor (s.segment.w v) (t.segment.w v), ∀ a b,
      ((s.segment.slice v).seg a b).Square ((t.segment.slice v).seg a b)
        ((R.winAt v a b).map f) (w.seg a b) := by
  apply Win.Slice.exists_arrow _ _ ((R.win v).map f)
  intro a b
  constructor
  · rw [Segment.lo, Segment.lo]
    exact R.sp_natural v f hf.lo a b
  · rw [Segment.hi, Segment.hi]
    exact R.sp_natural v f hf.hi a b

/-- Arrow on segments induced by ambient arrow and specified generic component. -/
@[instance_reducible]
def looseSquare (f : Mor s.segment.x t.segment.x) (g : Mor s.segment.g t.segment.g)
    (hg : s.segment.q.Square t.segment.q (R.gen.map f) g) :
    Mor s t :=
  looseMor f g (fun v => (exists_win_square f hg.carries v).choose) hg
    (fun v => (exists_win_square f hg.carries v).choose_spec)

/-- Arrow on segments induced by ambient arrow. -/
@[instance_reducible]
def looseLift (f : Mor s.segment.x t.segment.x)
    (hf : s.segment.q.Carries t.segment.q (R.gen.map f)) :
    Mor s t :=
  looseSquare f hf.map hf.square

variable (R p)

/-- Inclusion via whole intervals. -/
@[instance_reducible]
def includeWhole (h : p = .zero → ∀ X, R.d X ⊤ = 0) : AF R.C (R.loose p).C where
  obj X := (Segment.whole p X (fun hp => h hp X)).row
  map f := looseMor f (R.gen.map f) (fun v => (R.win v).map f) (Sq.square_refl _)
    (fun _ _ _ => Sq.square_refl _)
  map_aid _ := R.outer_faithful p rfl
  map_seq _ _ := R.outer_faithful p rfl
  map_add _ _ := R.outer_faithful p rfl

theorem loose_eq (s : (R.loose p).C) (U : Sb s.segment.g) :
    (R.loose p).d s U =
      R.d s.segment.x (s.segment.q.pull U) - R.d s.segment.x s.segment.q.lo :=
  s.segment.d_eq U

theorem loose_d (hp : p ≠ .all) (s : (R.loose p).C) (U : Sb s.segment.g) :
    (R.loose p).d s U = R.d s.segment.x (s.segment.q.pull U) := by
  rw [R.loose_eq, s.segment.ok.lo_zero hp, sub_zero]

theorem loose_nonpos (h : ∀ X U, R.d X U ≤ 0) (hp : p ≠ .all) :
    ∀ s U, (R.loose p).d s U ≤ 0 := by
  intro s U
  erw [R.loose_d p hp]
  exact h _ _

theorem loose_top (s : (R.loose .zero).C) :
    (R.loose .zero).d s ⊤ = 0 :=
  (R.loose_d .zero (by simp) s ⊤).trans (s.segment.ok.hi_zero rfl)

theorem loose_flat (h : ∀ X U, R.d X U ≤ 0) : (R.loose .zero).Flat where
  d_nonpos := R.loose_nonpos .zero h (by simp)
  d_top := R.loose_top

variable {R p}

namespace Segment

variable (s : R.Segment p) (S : R.Stationary) (v : I) (t : ℝ)

theorem exists_shift_iso :
    ∃ e : IsoA (Win.map (S.shift v t) (s.w v)) (Win.shift _ t (s.w v)),
      ∀ a b, ((S.shift_exact v t).sq ((s.slice v).seg a b)).Square
        ((s.slice v).seg (a+t) (b+t))
        (((S.iso v t).app s.x).hom.seg a b) (e.hom.seg a b) := by
  apply ((s.slice v).map (S.shift_exact v t)).exists_iso ((s.slice v).shift t)
    ((S.iso v t).app s.x)
  · intro a b
    change Mor.push _ ((S.shift_exact v t).sq ((s.slice v).seg a b)).lo =
      ((s.slice v).seg (a+t) (b+t)).lo
    rw [AF.Exact.sq_lo, ← S.move_eq, s.lo, s.lo, S.move_sp]
  · intro a b
    change Mor.push _ ((S.shift_exact v t).sq ((s.slice v).seg a b)).hi =
      ((s.slice v).seg (a+t) (b+t)).hi
    rw [AF.Exact.sq_hi, ← S.move_eq, s.hi, s.hi, S.move_sp]

def shiftIso : IsoA (Win.map (S.shift v t) (s.w v)) (Win.shift _ t (s.w v)) :=
  (s.exists_shift_iso S v t).choose

theorem square_shiftIso (a b : ℝ) :
    ((S.shift_exact v t).sq ((s.slice v).seg a b)).Square
        ((s.slice v).seg (a+t) (b+t))
        (((S.iso v t).app s.x).hom.seg a b) ((s.shiftIso S v t).hom.seg a b) :=
  (s.exists_shift_iso S v t).choose_spec a b

theorem move_eq {a b : ℝ} (U : Sb (s.w v a b)) :
    (s.clock S v).move t U =
      ((s.shiftIso S v t).hom.seg a b).push ((S.shift v t).sub U) := by
  apply ((s.slice v).seg (a+t) (b+t)).pull_injective
  rw [(s.square_shiftIso S v t a b).pull_push, ← AF.Exact.sub_sq_pull, ← S.move_eq,
    ← s.pull_move, sup_eq_left.mpr (Sq.lo_le_pull ..)]

end Segment

namespace Stationary

theorem natural_at (S : R.Stationary) (v : I) (t : ℝ) {X Y : R.C} (f : Mor X Y)
    (a b : ℝ) :
    (S.shift v t).map ((R.winAt v a b).map f) ≫ₐ (((S.iso v t).app Y).hom.seg a b) =
      (((S.iso v t).app X).hom.seg a b) ≫ₐ ((R.winAt v (a+t) (b+t)).map f) :=
  congrArg (fun g => Mor.seg g a b) ((S.iso v t).natural f)

variable (S : R.Stationary) (p : Policy)

/-- Stationarity on loose intervals. -/
@[instance_reducible]
def loose : (R.loose p).Stationary where
  clock v s := s.segment.clock S v
  move_sp v {s} := s.segment.move_sp v S
  shift := S.shift
  shift_exact := S.shift_exact
  len_shift := S.len_shift
  iso v t := {
    app s := s.segment.shiftIso S v t
    natural {x y} f := Mor.seg_ext fun a b => by
      apply ((S.shift_exact v t).square (win_square f v a b) |>.seq
        (y.segment.square_shiftIso S v t a b)).unique
      rw [S.natural_at]
      exact (x.segment.square_shiftIso ..).seq (win_square f v _ _) }
  move_eq v s := s.segment.move_eq S v

end Stationary
end OAI.NumberTheory.Langlands.AR
