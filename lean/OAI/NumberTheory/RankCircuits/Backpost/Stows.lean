module
public import OAI.NumberTheory.RankCircuits.Backpost.Carries
public import OAI.NumberTheory.RankCircuits.Backpost.Inflate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Tube

open NSA Dynamo Tally

set_option synthInstance.maxSize 4096

variable {g : Scale} {A B : Arena g} {V : A.Obj} {W : B.Obj}

/-- Loss transport with arbitrary ticket pricing. -/
structure Stows (t : Tube V W) (L : Loss V) (M : Loss W) : Prop
    extends t.Carries L M where
  inflate (a) (p : 0 < a) : (t.inflate a p).Carries L M

theorem inflate_couples (t : Tube V W) {i j} (h : t.Couples i j) {a} (p : 0 < a) :
    (t.inflate a p).Couples i j := by
  intro x y c
  constructor
  · rintro ⟨_,k,e⟩
    exact ⟨_,(h ..).mp k,e⟩
  · rintro ⟨_,k,e⟩
    exact ⟨_,(h ..).mpr k,e⟩

theorem stows_owe (t : Tube V W) {i j} (h : t.Couples i j) (b) :
    t.Stows (Loss.owe i b) (Loss.owe j b) :=
  ⟨t.carries_owe h b,fun _ p => carries_owe _ (t.inflate_couples h p) b⟩

namespace Stows
variable {t : Tube V W} {L : Loss V} {M : Loss W} (h : t.Stows L M)
include h

theorem symm : t.symm.Stows M L :=
  ⟨h.toCarries.symm,fun a p => (h.inflate a p).symm⟩

theorem smul (b : g.R) : t.Stows (b • L) (b • M) :=
  ⟨h.toCarries.smul b,fun a p => (h.inflate a p).smul b⟩

theorem add {L' M'} (k : t.Stows L' M') : t.Stows (L+L') (M+M') :=
  ⟨h.toCarries.add k.toCarries,fun a p => (h.inflate a p).add (k.inflate a p)⟩

/-- Lower bounds shuttle exactly despite nonzero ticket prices.
Try the competitor at each smaller price. -/
theorem return_trip (w : Weights) {X : Pin → V.Pt} {Y : Pin → W.Pt} {c : Pin → g.R}
    (inps : ∀ i, t.Ticket (X i) (Y i) (c i))
    {b} (low : ∀ y, b ≤ M y + fid w Y y) (x) :
    b ≤ L x + fid w X x := by
  refine le_by_small (w.E c) fun a p _ => ?_
  have g := (h.inflate a p).transfer_ticket w (fun i => t.inflate_ticket p (inps i)) x
  have k : w.E (fun i => a*c i) = w.E c * a := by focus_sum; intro; ring
  rw [k] at g
  cash [low ((t.inflate a p).ship x)]

variable [A.BoxCompact] [B.BoxCompact]

/-- Paid-ticket prox value identity. -/
theorem paid (w : Weights) {X : Pin → V.Pt} {Y : Pin → W.Pt} {c : Pin → g.R}
    (inps : ∀ i, t.Ticket (X i) (Y i) (c i)) :
    L (L.prox w X) + fid w X (L.prox w X) = M (M.prox w Y) + fid w Y (M.prox w Y) :=
  le_antisymm (h.symm.return_trip w (fun i => (inps i).flip) (L.prox_le w X) _)
    (h.return_trip w inps (M.prox_le w Y) _)

theorem envelope_paid {x y c} (k : t.Ticket x y c) :
    L.envelope.D x = M.envelope.D y := by
  rw [L.envelope_eq,M.envelope_eq]
  simpa only [fid_diag,Loss.prox_diag] using h.paid .unary (X := fun _ => x) (Y := fun _ => y)
    (c := fun _ => c) (fun _ => k)

end Stows
end OAI.NumberTheory.RankCircuits.Arena.Tube
