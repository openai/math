module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Pier

/-!
# Layer pulled along the slice; shrinking over a gate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

set_option autoImplicit false

open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R}


variable {D : Setting R} {a : Axle D S} {b : a.Float} {Z : Screen D S}

abbrev track (b : a.Float) (m : ℕ) := b.I ×ₛ runway S m

def plan (b : a.Float) (m : ℕ) : track b m ⟶ R.line ×ₛ S.atlas m :=
  prod.lift (prod.fst .. ≫ b.time)
    (prod.lift (prod.fst ..) (prod.snd .. ≫ prod.fst ..) ≫ b.draw ≫ S.forget le_top)

def heat (b : a.Float) (Z : Screen D S) :=
  pb Z.forget (plan b Z.level)

namespace Heat

def left : heat b Z ⟶ Z.space := pb.fst Z.forget (plan b _)
def right : heat b Z ⟶ track b Z.level := pb.snd Z.forget (plan b _)
def time : heat b Z ⟶ R.line := left ≫ Z.t
def lap : heat b Z ⟶ b.I := right ≫ prod.fst ..
def pair : heat b Z ⟶ runway S Z.level := right ≫ prod.snd ..
def coord : heat b Z ⟶ land S := pair ≫ prod.fst ..
def wing : heat b Z ⟶ S.loft Z.level := pair ≫ prod.snd ..

lemma lap_time {A : R.Alg} (x : heat b Z A) :
    b.time.app (lap.app x) = time.app x := congrArg Prod.fst x.2.symm

lemma base {A : R.Alg} (x : heat b Z A) :
    Z.base.app (left.app x) =
      (S.forget le_top).app (b.draw.app (lap.app x,coord.app x)) :=
  congrArg Prod.snd x.2

lemma special (ready : b.Ready) {x : heat b Z R.home}
    (zero : time.app x = (0 : R.Coord _)) :
    Z.base.app (left.app x) = (stub Z.level a.draw).app (coord.app x) := by
  rw [base, ready.specializes _ _ ((lap_time x).trans zero)]
  rfl

structure At (d : D.Stone) (x : heat b Z R.home) : Prop where
  pier : left.app x = gate Z a.b d
  start : pair.app x = Axle.start S _

lemma exists_at (ready : b.Ready) (hair : Hair a.b a.draw Z.level) (d : D.Stone) :
    ∃ x : heat b Z R.home, At d x := by
  refine ⟨⟨(gate Z a.b d, b.start, start S _), ?_⟩,rfl,rfl⟩
  refine Prod.ext ((gate_t ..).trans ready.start.symm) ?_
  change Z.base.app _ = (S.forget _).app (b.draw.app (b.start,zero S))
  rw [gate_base, ready.specializes _ _ ready.start]
  exact hair.starts.symm

variable {d : D.Stone} {x y : heat b Z R.home}

lemma At.time_zero (atX : At d x) : time.app x = (0 : R.Coord _) := by
  rw [time, comp_app, atX.pier, gate_t]

lemma At.unique (ready : b.Ready) (atX : At d x) (atY : At d y) : x = y := by
  refine Subtype.ext (Prod.ext (atX.pier.trans atY.pier.symm)
    (Prod.ext ?_ (atX.start.trans atY.start.symm)))
  change lap.app x = lap.app y
  apply (Space.mono_iff_injective _).mp ready.open_time.mono
  rw [lap_time,lap_time,atX.time_zero,atY.time_zero]

variable [NeZero Z.level]

structure Fresh (d : D.Stone) (x : heat b Z R.home) : Prop where
  clean : time.app x = (0 : R.Coord _) →
    spot (Z.base.app (left.app x)) ∈ a.b.shade Z.level →
      coord.app x = zero S ∧ left.app x = gate Z a.b d
  alone : time.app x = (0 : R.Coord _) →
    (curl Z.level a.draw).app (pair.app x) = a.b.low Z.level → At d x

lemma At.can_trim [WingIsolation R] (ready : b.Ready)
    (LAND : Painted (land S)) (PAIR : Painted (runway S Z.level)) (LAYER : Painted Z.space)
    (hair : Hair a.b a.draw Z.level) (atX : At d x) :
    ∃ s, IsOpen s ∧ spot x ∈ s ∧ ∀ y, spot y ∈ s → Fresh d y := by
  obtain ⟨_,opL,memL,cutL⟩ := hair.trims
  obtain ⟨_,opP,memP,cutP⟩ := hair.loose
  obtain ⟨_,opY,memY,cutY⟩ := LAYER.local_gate a.b d
  refine ⟨_, (opL.preimage (continuous_ptMap coord)).inter
    ((opP.preimage (continuous_ptMap pair)).inter (opY.preimage (continuous_ptMap left))), ?_, ?_⟩
  · rw [Set.mem_inter_iff, Set.mem_inter_iff]
    have co : coord.app x = zero S := congrArg Prod.fst atX.start
    simp only [Set.mem_preimage,spot_map,co,atX.start,atX.pier]
    exact ⟨memL,memP,memY⟩
  rintro y ⟨mL,mP,mY⟩
  rw [Set.mem_preimage,spot_map] at mL mP mY
  have pier : time.app y = (0 : R.Coord _) → coord.app y = zero S →
      left.app y = gate Z a.b d := fun t h => cutY _ mY t (by rw [special ready t,h,hair.starts])
  constructor
  · intro t sh
    have co := LAND.distinct (cutL _ mL (by rwa [spot_map,← special ready t]))
    exact ⟨co,pier t co⟩
  · intro t fc
    have pp : pair.app y = Axle.start S _ := PAIR.distinct (cutP _ mP (by
      change _ = ptMap _ (spot _)
      rw [spot_map,spot_map,hair.first,fc]))
    exact ⟨pier t (congrArg Prod.fst pp),pp⟩

end Heat

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
