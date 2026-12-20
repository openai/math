module

public import OAI.NumberTheory.RankCircuits.Freeze.Returned

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth VF St

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

variable [PlaceAPI]
variable [Rails]
variable [z.Ukulele] [z.Printer] [z.Airtime]
variable [z.Weld] [z.RichHarp]

set_option linter.unusedSectionVars false
variable [SQ.Passage]

theorem Torch.inject {T : Torch z} {u A}
    (k : T.emit u = sky A) (s : Slot) :
    T.dock s (show gS ≤ _ by trop) (plain z u) = z.stageOp s A := by
  rw [Torch.dock,Torch.cold,T.branch_plain,k]; rfl

namespace Cruise

variable (R : Cruise z)

theorem emit (d v T) :
    R.burner.emit (test d v T) = sky (pickup R.vt (pound d (tracePole z.E R.C.gamma v)) T) := by
  rw [pickup,oneRow_pound]; exact flame_vertical ..

theorem bill_test (s v T) :
    R.burner.tideAt s (show gS ≤ _ by trop) (test R.burner.c v T) =
      R.billLoss s (tracePole z.E R.C.gamma v) T := by
  rw [Torch.tideAt,Torch.inject (R.emit ..)]; rfl

def tuner (b : Belt z.E) : Torch z :=
  spool R.burner.level (strum R.vt b)

def Couplet (b : Belt z.E) (a : SensorDial z.E) (x : Port z.E → ℝ) (v : Pole) :=
  R.Rings v x ∧ icomp a (notes R.vt b) = oneRow z.E R.vt (pound R.burner.c v)

variable {R} {b : Belt z.E} {a a' : SensorDial z.E}
    {x x' : Port z.E → ℝ} {v v' : Pole}

theorem Couplet.fee (h : R.Couplet b a x v) (s T) :
    (R.tuner b).tideAt s (show gS ≤ _ by trop) (query a T) = R.billLoss s v T := by
  have e : (R.tuner b).emit (query a T) = sky (z:=z) (pickup R.vt (pound R.burner.c v) T) := by
    rw [Torch.emit,steady,tuner,spool_vertical,mat_strum,pickup,← h.2]
    congr 2; standardize; rfl
  rw [Torch.tideAt,Torch.inject e]; rfl

theorem Couplet.add (h : R.Couplet b a x v) (k : R.Couplet b a' x' v') :
    R.Couplet b (a+a') (x+x') (v+v') := by
  constructor
  · rw [Rings,show stdLight z.E (x+x') = stdLight z.E x + stdLight z.E x' by
      standardize; rfl,flash_add]
    exact Tracks.add h.1 k.1
  rw [show icomp (a+a') (notes R.vt b) = icomp a (notes R.vt b) + icomp a' (notes R.vt b)
      by standardize; rfl,h.2,k.2,oneRow_pound,oneRow_pound,oneRow_pound]
  standardize
  rw [← smul_add]
  congr 1
  funext p
  rw [Pi.add_apply]
  change Rack.oneRow _ _ _ + Rack.oneRow _ _ _ = Rack.oneRow _ _ _
  simp [Rack.oneRow_apply,add_smul,Finset.sum_add_distrib]

theorem Couplet.zmul (h : R.Couplet b a x v) (q : ℤ) :
    R.Couplet b (std q • a) ((q:ℝ) • x) (std q • v) := by
  constructor
  · rw [Rings,show stdLight z.E ((q:ℝ) • x) = ((std q : ℤˢ):ℝˢ) • stdLight z.E x by
      standardize; rfl,flash_smul]
    apply Tracks.smul h.1
    rw [show ((std q : ℤˢ):ℝˢ) = std (q:ℝ) by standardize; rfl]
    trop
  rw [show icomp (std q • a) (notes R.vt b) = std q • icomp a (notes R.vt b)
      by standardize; rfl,h.2,oneRow_pound,oneRow_pound]
  standardize
  rw [smul_comm]
  congr 1
  funext p
  rw [Pi.smul_apply]
  change _ • Rack.oneRow _ _ _ = Rack.oneRow _ _ _
  simp [Rack.oneRow_apply,Finset.smul_sum,mul_smul]

theorem Couplet.nat (h : R.Couplet b a x v) (q : ℕ) :
    ∃ w, R.Couplet b (std q • a) ((q:ℝ) • x) w := by
  rw [show std q • a = std (q:ℤ) • a by standardize; simp]
  exact ⟨_,by simpa using h.zmul q⟩

theorem Couplet.sub (h : R.Couplet b a x v) (k : R.Couplet b a' x' v') :
    ∃ w, R.Couplet b (a-a') (x-x') w := by
  rw [show a-a' = a+std (-1 : ℤ) • a' by standardize; simp [sub_eq_add_neg],
    show x-x' = x+((-1:ℤ):ℝ) • x' by simp [sub_eq_add_neg]]
  exact ⟨_,h.add (k.zmul _)⟩

theorem tuning (h : R.Rings v x) (k : R.Rings v' x') :
    ∃ b a d, R.Couplet b a x v ∧ R.Couplet b d x' v' := by
  let t := pound R.burner.c v
  let u := pound R.burner.c v'
  exact ⟨★(Sum.elim 0 ![t,u]),★(fun p => p (.inr 0)),★(fun p => p (.inr 1)),
    ⟨h,by standardize; rfl⟩,k,by standardize; rfl⟩

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Cruise
