module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Defs
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.SquaredDistance
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Relabel

/-!
# Base change on macroscopic orders

Pullback along an ultrafilter map. For *Arithmetic estimates* §E8 (full band).
patterned also on LimitStates API (modified).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates

open Filter Topology
open scoped Alphabet

variable [Digit] {α β : Type*} {B : Batch α} {V : Ultrafilter β}
variable (r : RK B.U V)

abbrev Batch.pullHt (B : Batch α) (r : RK B.U V) : Ht B.U →ₗ[ℝ] Ht (B.pull r).U :=
  r.below

lemma Batch.pullHt_strictMono : StrictMono (B.pullHt r) := r.strictMono

lemma Batch.pullHt_eq {x y} : B.pullHt r x = B.pullHt r y ↔ x = y :=
  r.below_eq_below

lemma Batch.pullHt_le {x y} : B.pullHt r x ≤ B.pullHt r y ↔ x ≤ y :=
  r.below_le_below

lemma Batch.pullHt_zero {x} : B.pullHt r x = 0 ↔ x = 0 :=
  r.below_zero_iff

lemma Batch.mass_pull (X : α → Type) :
    (B.pull r).mass (fun i => X (r.f i)) = B.pullHt r (B.mass X) :=
  by symm; exact r.below_eval _ _

instance Batch.fervent_pull [B.VanishingBatch] : (B.pull r).VanishingBatch where
  weight := (Batch.VanishingBatch.weight (B := B)).comp r.tendsto
  flare i := Batch.VanishingBatch.flare (r.f i)
  fold i := Batch.VanishingBatch.fold (r.f i)

variable {X Y : α → Type}

namespace Raw

def pull (x : Raw B X) : Raw (B.pull r) (fun i => X (r.f i)) := fun i => x (r.f i)

lemma length_pull (x : Raw B X) : (x.pull r).length = B.pullHt r x.length :=
  by symm; exact r.below_eval _ _

lemma sq_pull (x y : Raw B X) : (x.pull r).sq (y.pull r) = B.pullHt r (x.sq y) :=
  by symm; exact r.below_eval _ _

lemma defect_pull [∀ i, AddCommGroup (Y i)] (f : ∀ i, X i → Y i) (x : Raw B X) (y : Raw B Y) :
    defect (fun i => f (r.f i)) (x.pull r) (y.pull r) = B.pullHt r (defect f x y) :=
  by symm; exact r.below_eval _ _

variable [∀ i, AddCommGroup (X i)]

lemma caps_pull (x : Raw B X) {l u : ℝ} : (x.pull r).Caps l u ↔ x.Caps l u :=
  r.eventually_pull (P := fun i => Arena.Caps l u (x i))

lemma D_pull (x y : Raw B X) : (x.pull r).D (y.pull r) = B.pullHt r (x.D y) :=
  defect_pull r (fun _ => id) y x

lemma live_pull (x : Raw B X) : (x.pull r).Live ↔ x.Live := by
  have id : defect (fun _ => id) (x.pull r) (x.pull r) = _ := D_pull ..
  have neg : defect (fun _ z => -z) (x.pull r) (x.pull r) = _ :=
    defect_pull r (fun _ z => -z) x x
  constructor <;> rintro ⟨⟨l,u,h⟩,d,n⟩
  · rw [id, Batch.pullHt_zero] at d
    rw [neg, Batch.pullHt_zero] at n
    exact ⟨⟨l,u,(caps_pull _ _).mp h⟩, d, n⟩
  · refine ⟨⟨l,u,(caps_pull _ _).mpr h⟩, ?_, ?_⟩
    · rw [id, Batch.pullHt_zero]; exact d
    · rw [neg, Batch.pullHt_zero]; exact n

lemma tie_pull (x y : Raw B X) : (x.pull r).Tie (y.pull r) ↔ x.Tie y := by
  constructor
  · rintro ⟨p,q⟩
    rw [D_pull, Batch.pullHt_zero] at p q
    exact ⟨p,q⟩
  · rintro ⟨p,q⟩
    constructor <;> rwa [D_pull, Batch.pullHt_zero]

end Raw

variable [Arena.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]

def Obj.pull (a : Obj B X) : Obj (B.pull r) (fun i => X (r.f i)) :=
  (a.rep.pull r).obj

lemma Raw.Shows.pull {x : Raw B X} {a} (h : x.Shows a) :
    (x.pull r).Shows (a.pull r) :=
  ((live_pull r _).mpr a.live_rep).shows.congr
    ((live_pull r _).mpr h.live) ((tie_pull r _ _).mpr (h.tie a.shows))

namespace Obj

lemma pull_anchor (t) :
    (anchor B X t).pull r = anchor _ _ t :=
  ((Raw.shows_anchor B X t).pull r).eq.symm.trans (Raw.obj_anchor ..)

lemma length_pull (a : Obj B X) : (a.pull r).length = B.pullHt r a.length := by
  rw [← (a.shows.pull r).length_eq, Raw.length_pull, a.shows.length_eq]

lemma D_pull (a b : Obj B X) : (a.pull r).D (b.pull r) = B.pullHt r (a.D b) := by
  rw [← (a.shows.pull r).D_eq (b.shows.pull r), Raw.D_pull, a.shows.D_eq b.shows]

lemma sq_pull (a b : Obj B X) : (a.pull r).sq (b.pull r) = B.pullHt r (a.sq b) := by
  rw [← (a.shows.pull r).sq_eq (b.shows.pull r), Raw.sq_pull, a.shows.sq_eq b.shows]

lemma pull_le_pull {a b : Obj B X} : a.pull r ≤ b.pull r ↔ a ≤ b := by
  rw [le_def, D_pull, Batch.pullHt_zero, le_def]

lemma pull_eq_pull {a b : Obj B X} : a.pull r = b.pull r ↔ a = b := by
  rw [le_antisymm_iff, pull_le_pull, pull_le_pull, ← le_antisymm_iff]

lemma pull_shift (a : Obj B X) (s) : (a.shift s).pull r = (a.pull r).shift s :=
  ((a.shows.shift s).pull r).eq.symm.trans ((a.shows.pull r).shift s).eq

lemma pull_pack (a : Obj B X) (b : Obj B Y) :
    (a.pack b).pull r = (a.pull r).pack (b.pull r) :=
  ((a.shows.pack b.shows).pull r).eq.symm.trans
    ((a.shows.pull r).pack (b.shows.pull r)).eq

lemma pull_inf (a b : Obj B X) : (a ⊓ b).pull r = a.pull r ⊓ b.pull r :=
  ((a.shows.inf b.shows).pull r).eq.symm.trans ((a.shows.pull r).inf (b.shows.pull r)).eq

lemma pull_sup (a b : Obj B X) : (a ⊔ b).pull r = a.pull r ⊔ b.pull r :=
  ((a.shows.sup b.shows).pull r).eq.symm.trans ((a.shows.pull r).sup (b.shows.pull r)).eq

variable {K : α → Type} [∀ i, AddCommGroup (K i)] [∀ i, Alphabet (K i)]
variable {e : ∀ i, X i ≃ Y i × K i}

lemma pull_gradeQ (he : Tile e) (a : Obj B X) :
    (a.gradeQ e).pull r = (a.pull r).gradeQ (fun i => e (r.f i)) := by
  have h : Tile (fun i => e (r.f i)) := fun _ => he _
  exact ((a.shows.gradeQ he).pull r).eq.symm.trans ((a.shows.pull r).gradeQ h).eq

lemma pull_gradeK (he : Tile e) (a : Obj B X) :
    (a.gradeK e).pull r = (a.pull r).gradeK (fun i => e (r.f i)) := by
  have h : Tile (fun i => e (r.f i)) := fun _ => he _
  exact ((a.shows.gradeK he).pull r).eq.symm.trans ((a.shows.pull r).gradeK h).eq

end Obj

section deep

variable (u : Inner α)

def Raw.deeper (x : Raw B X) : Raw (B.deepIn u) (fun p => X p.1) :=
  fun p => x p.1

def Obj.deeper (a : Obj B X) : Obj (B.deepIn u) (fun p => X p.1) :=
  a.pull (u.rk B.U)

lemma Raw.Shows.deeper {x : Raw B X} {a} (h : x.Shows a) :
    (x.deeper u).Shows (a.deeper u) :=
  h.pull (u.rk B.U)

namespace Obj

lemma deeper_anchor (t) :
    (anchor B X t).deeper u = anchor _ _ t :=
  pull_anchor _ _

lemma length_deeper (a : Obj B X) : (a.deeper u).length = B.belowIn u a.length :=
  a.length_pull _

lemma D_deeper (a b : Obj B X) : (a.deeper u).D (b.deeper u) = B.belowIn u (a.D b) :=
  a.D_pull _ b

lemma sq_deeper (a b : Obj B X) : (a.deeper u).sq (b.deeper u) = B.belowIn u (a.sq b) :=
  a.sq_pull _ b

lemma deeper_le_deeper {a b : Obj B X} : a.deeper u ≤ b.deeper u ↔ a ≤ b :=
  pull_le_pull _

lemma deeper_eq_deeper {a b : Obj B X} : a.deeper u = b.deeper u ↔ a = b :=
  pull_eq_pull _

lemma deeper_shift (a : Obj B X) (s) :
    (a.shift s).deeper u = (a.deeper u).shift s :=
  a.pull_shift _ s

lemma deeper_pack (a : Obj B X) (b : Obj B Y) :
    (a.pack b).deeper u = (a.deeper u).pack (b.deeper u) :=
  a.pull_pack _ b

lemma deeper_inf (a b : Obj B X) : (a ⊓ b).deeper u = a.deeper u ⊓ b.deeper u :=
  a.pull_inf _ b

lemma deeper_sup (a b : Obj B X) : (a ⊔ b).deeper u = a.deeper u ⊔ b.deeper u :=
  a.pull_sup _ b

variable {K : α → Type} [∀ i, AddCommGroup (K i)] [∀ i, Alphabet (K i)]
variable {e : ∀ i, X i ≃ Y i × K i}

lemma deeper_gradeQ (he : Tile e) (a : Obj B X) :
    (a.gradeQ e).deeper u = (a.deeper u).gradeQ (fun p : α × ℕ => e p.1) :=
  a.pull_gradeQ (u.rk B.U) he

lemma deeper_gradeK (he : Tile e) (a : Obj B X) :
    (a.gradeK e).deeper u = (a.deeper u).gradeK (fun p : α × ℕ => e p.1) :=
  a.pull_gradeK (u.rk B.U) he

end Obj

lemma Raw.shows_deeper_iff {x : Raw B X} {a} :
    (x.deeper u).Shows (a.deeper u) ↔ x.Shows a := by
  refine ⟨fun h => ?_, (·.deeper u)⟩
  have s : x.Live := (live_pull (u.rk B.U) _).mp h.live
  refine ⟨s, (Obj.deeper_eq_deeper u).mp ?_⟩
  exact (s.shows.deeper u).eq.symm.trans h.eq

end deep

end OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates
