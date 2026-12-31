module

public import OAI.NumberTheory.Langlands.ProtoSaturation

/-!
# Additive envelope on rational segments

All segments of symbols form a new symbol system, saturated for subquotients.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ProtoAdd
open scoped Ac
open bip

variable {G : Ac} [Abel G] {X Y Z : G} {P : ProtoAdd G}

namespace Seg

variable (s : P.Seg X) (t : P.Seg Y) (u : P.Seg Z)

theorem d_add (V : Sb X) : s.d V + P.d s.sym s.q.lo = P.d s.sym (s.q.pull V) := by
  rw [d, ← EReal.coe_toReal (P.d_ne_top _ _) s.lo, EReal.sub_add_cancel]

theorem d_ne_top (V : Sb X) : s.d V ≠ ⊤ := by
  intro h
  have he := s.d_add V
  rw [h, EReal.top_add_of_ne_bot s.lo] at he
  exact P.d_ne_top _ _ he.symm

theorem d_rat (V : Sb X) : s.d V ≠ ⊥ ↔ P.d s.sym (s.q.pull V) ≠ ⊥ := by
  rw [← d_add, EReal.add_ne_bot_iff, and_iff_left s.lo]

theorem d_bot : s.d ⊥ = 0 := by
  rw [← (P.cancellable _ s.lo).inj_left, d_add, zero_add, Sq.pull_bot]

theorem d_top_ne_bot : s.d ⊤ ≠ ⊥ := (s.d_rat _).mpr s.hi

theorem d_super (U V : Sb X) :
    s.d U + s.d V ≤ s.d (U ⊔ V) + s.d (U ⊓ V) := by
  have aux (A B : Sb X) :
      s.d A + s.d B + (P.d s.sym s.q.lo + P.d s.sym s.q.lo) =
        P.d s.sym (s.q.pull A) + P.d s.sym (s.q.pull B) := by
    rw [add_add_add_comm, d_add, d_add]
  have c := P.cancellable _ s.lo
  rw [← (c.add c).add_le_add_iff_right, aux, aux, Sq.pull_sup, Sq.pull_inf]
  exact P.d_super ..

/-- Sum of segments. -/
@[instance_reducible]
def plus : P.Seg (bip X Y) where
  X := bip s.X t.X
  sym := P.plus s.sym t.sym
  q := s.q.prod t.q
  lo := by rw [Sq.prod_lo, d_plus]; exact EReal.add_ne_bot_iff.mpr ⟨s.lo, t.lo⟩
  hi := by rw [Sq.prod_hi, d_plus]; exact EReal.add_ne_bot_iff.mpr ⟨s.hi, t.hi⟩

theorem plus_d_add (W : Sb (bip X Y)) :
    (s.plus t).d W + (P.d s.sym s.q.lo + P.d t.sym t.q.lo) =
      P.d (P.plus s.sym t.sym) ((s.q.prod t.q).pull W) := by
  rw [← d_plus, ← Sq.prod_lo]; exact (s.plus t).d_add W

theorem d_plus (U : Sb X) (V : Sb Y) :
    (s.plus t).d (U.prod V) = s.d U + t.d V := by
  rw [← ((P.cancellable _ s.lo).add (P.cancellable _ t.lo)).inj_left,
    plus_d_add, Sq.prod_pull, P.d_plus, add_add_add_comm, d_add, d_add]

theorem d_iso (i : IsoA s.X t.X) (e : IsoA X Y) (hi : P.Respects s.sym t.sym i)
    (h : s.q.Square t.q i.hom e.hom) (k : t.q.Square s.q i.inv e.inv) (U : Sb X) :
    t.d (e.hom.push U) = s.d U := by
  have hl := h.push_pull_iso k ⊥
  rw [Mor.push_bot, Sq.pull_bot, Sq.pull_bot] at hl
  rw [d, d, ← h.push_pull_iso k, ← hl, hi.d, hi.d]

theorem d_swap (U : Sb (bip X Y)) :
    (t.plus s).d ((swap X Y).hom.push U) = (s.plus t).d U := by
  refine d_iso _ _ _ _ (P.respects_swap s.sym t.sym) ?_ ?_ U
  all_goals
    intro a b
    simp [plus, swap, and_comm]

theorem d_assoc (U : Sb (bip (bip X Y) Z)) :
    (s.plus (t.plus u)).d ((assoc X Y Z).hom.push U) = ((s.plus t).plus u).d U := by
  refine d_iso _ _ _ _ (P.respects_assoc s.sym t.sym u.sym) ?_ ?_ U
  all_goals
    intro a b
    simp [plus, assoc, and_assoc]

theorem d_lift_graph {f : Mor s.X t.X} (hf : P.Intg s.sym t.sym f)
    {g : Mor X Y} (h : s.q.Square t.q f g) :
    (s.plus t).d g.graph = s.d ⊤ := by
  rw [← ((P.cancellable _ s.lo).add (P.cancellable _ t.lo)).inj_left,
    plus_d_add, hf.pull_graph h, ← add_assoc, s.d_add, Sq.pull_top]

theorem d_diag : s.d ⊤ ≤ (s.plus s).d (aid X).graph :=
  (s.d_lift_graph s (P.intg_aid _) s.q.square_aid).ge

/-- Whole segment. -/
@[instance_reducible]
def whole (x : P.Sym X) : P.Seg X where
  X := X
  sym := x
  q := .refl _
  lo := by simp
  hi := by simpa using P.d_top_ne_bot x

end Seg

variable (P)

/-- Saturated symbol system of rational intervals. -/
@[instance_reducible]
def env : ProtoAdd G where
  Sym := P.Seg
  nil := .whole P.nil
  plus := Seg.plus
  d := Seg.d
  d_ne_top := Seg.d_ne_top
  d_bot := Seg.d_bot
  d_top_ne_bot := Seg.d_top_ne_bot
  d_super := Seg.d_super
  d_plus := Seg.d_plus
  d_swap := Seg.d_swap
  d_assoc := Seg.d_assoc
  d_diag := Seg.d_diag

/-- Include symbol in additive envelope. -/
@[instance_reducible]
def whole (x : P.Sym X) : P.env.Sym X := Seg.whole x

theorem env_d (s : P.Seg X) (U : Sb X) :
    P.env.d s U = P.d s.sym (s.q.pull U) - P.d s.sym s.q.lo := rfl

theorem plus_whole (x : P.Sym X) (y : P.Sym Y) :
    P.env.plus (P.whole x) (P.whole y) = P.whole (P.plus x y) := by
  change (Seg.whole x).plus (Seg.whole y) = Seg.whole (P.plus x y)
  have : (Sq.refl X).prod (Sq.refl Y) = Sq.refl (bip X Y) := by
    ext a b
    simp only [Sq.prod_has, Sq.refl_has]
    exact ⟨fun h => el_ext h.1 h.2, fun h => by subst b; simp⟩
  simp only [Seg.plus, Seg.whole, this]

@[simp] theorem d_whole (x : P.Sym X) (U : Sb X) :
    P.env.d (P.whole x) U = P.d x U := by
  change P.d x ((Sq.refl _).pull U) - P.d x (Sq.refl _).lo = _
  simp

@[simp] theorem intg_whole (x : P.Sym X) (y : P.Sym Y) (f : Mor X Y) :
    P.env.Intg (P.whole x) (P.whole y) f ↔ P.Intg x y f := by
  rw [Intg, Intg, plus_whole, d_whole, d_whole]

@[simp] theorem respects_whole (x : P.Sym X) (y : P.Sym Y) (e : IsoA X Y) :
    P.env.Respects (P.whole x) (P.whole y) e ↔ P.Respects x y e := by
  rw [Respects, Respects, intg_whole, intg_whole]

@[simp] theorem sat_whole_whole (x : P.Sym X) (y : P.Sym Y) (q : Sq X Y) :
    P.env.Sat (P.whole x) (P.whole y) q ↔ P.Sat x y q := by
  rw [sat_iff, sat_iff, plus_whole]
  simp only [d_whole]

theorem sat_segment (s : P.Seg X) :
    P.env.Sat (P.whole s.sym) s s.q := by
  have he : P.env.d (P.env.plus (P.whole s.sym) s) s.q.rel = P.d s.sym s.q.hi := by
    have h :
        P.env.d (P.env.plus (P.whole s.sym) s) s.q.rel +
            (P.d s.sym (Sq.refl _).lo + P.d s.sym s.q.lo) =
          P.d (P.plus s.sym s.sym) (((Sq.refl _).prod s.q).pull s.q.rel) :=
      (Seg.whole s.sym).plus_d_add s _
    rw [Sq.refl_lo, d_bot, zero_add, (P.intg_aid _).pull_rel, s.q.fst_push_rel,
      Sq.refl_pull, (P.cancellable s.sym s.lo).inj_left] at h
    · exact h
    · intro a b c he hb
      rw [Mor.aid_apply, Sq.refl_has.mp he]
      exact hb
  refine ⟨he.trans_ne s.hi, he.trans (P.d_whole ..).symm, ?_⟩
  rw [he, d_whole, add_comm]
  exact (s.d_add ⊤).symm

theorem env_intg (s : P.Seg X) (t : P.Seg Y)
    {f : Mor s.X t.X} (hf : P.Intg s.sym t.sym f)
    {g : Mor X Y} (h : s.q.Square t.q f g) :
    P.env.Intg s t g :=
  (s.d_lift_graph t hf h).ge

variable {P}

/-- A segment of a segment. -/
@[instance_reducible]
def Seg.branch (s : P.Seg X) (q : Sq X Y)
    (hl : s.d q.lo ≠ ⊥) (hu : s.d q.hi ≠ ⊥) : P.Seg Y where
  X := s.X
  sym := s.sym
  q := s.q.seq q
  lo := by rw [Sq.seq_lo]; exact (s.d_rat _).mp hl
  hi := by rw [Sq.seq_hi]; exact (s.d_rat _).mp hu

theorem Seg.sat_branch (s : P.Seg X) (q : Sq X Y) (hl hu) :
    P.env.Sat s (s.branch q hl hu) q :=
  (P.sat_segment s).seq_iff.mp (P.sat_segment (s.branch q hl hu))

theorem saturated_env (P : ProtoAdd G) : P.env.Saturated :=
  fun s q hl hu => ⟨_, Seg.sat_branch s q hl hu⟩

end OAI.NumberTheory.Langlands.ProtoAdd
