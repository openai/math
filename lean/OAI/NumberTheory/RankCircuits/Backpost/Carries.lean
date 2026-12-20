module
public import OAI.NumberTheory.RankCircuits.Backpost.Couples

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Tube

open NSA Dynamo Tally

set_option synthInstance.maxSize 4096

variable {g : Scale} {A B : Arena g} {V : A.Obj} {W : B.Obj}

structure Carries (t : Tube V W) (L : Loss V) (M : Loss W) : Prop where
  equal {x y c} : t.Ticket x y c → L x = M y
  passive (x) : L (t.envelope.P x) ≤ L x
  passive' (y) : M (t.symm.envelope.P y) ≤ M y

theorem carries_owe (t : Tube V W) {i : V.Aut} {j : W.Aut} (h : t.Couples i j) (a) :
    t.Carries (Loss.owe i a) (Loss.owe j a) where
  equal k := (h.ticket k).owe k (min a 0)
  passive x := t.owe_P h x _
  passive' y := t.symm.owe_P h.symm y _

namespace Carries
variable {t : Tube V W} {L : Loss V} {M : Loss W} (h : t.Carries L M)
include h

theorem symm : t.symm.Carries M L where
  equal k := (h.equal k).symm
  passive := h.passive'
  passive' := h.passive

theorem ship (x) : M (t.ship x) ≤ L x := by
  rw [← h.equal (t.ticket x)]
  exact h.passive x

theorem smul (a : g.R) : t.Carries (a • L) (a • M) where
  equal k := by rw [Loss.smul_apply,Loss.smul_apply,h.equal k]
  passive x := by rw [Loss.smul_apply,Loss.smul_apply]; cash [h.passive x]
  passive' y := by rw [Loss.smul_apply,Loss.smul_apply]; cash [h.passive' y]

theorem add {L' M'} (k : t.Carries L' M') : t.Carries (L+L') (M+M') where
  equal l := by rw [Loss.add_apply,Loss.add_apply,h.equal l,k.equal l]
  passive x := add_le_add (h.passive x) (k.passive x)
  passive' y := add_le_add (h.passive' y) (k.passive' y)

variable (w : Weights) {X : Pin → V.Pt} {Y : Pin → W.Pt}

/-- Ship competitor and even pay its innovation: enough to spend the input fares. -/
theorem transfer_ticket {c : Pin → g.R} (inps : ∀ i, t.Ticket (X i) (Y i) (c i)) (x : V.Pt) :
    M (t.ship x) + fid w Y (t.ship x) + t.envelope.D x ≤
      L x + fid w X x + w.E c := by
  unfold fid
  focus_sum; intro i
  rw [← (t.ticket x).d (inps i),x.d_comm]
  cash [t.gap x (inps i),h.ship x]

variable (inps : ∀ i, t.Link (X i) (Y i))
include inps

/-- For linked inputs there's no cost. -/
theorem transfer (x : V.Pt) :
    M (t.ship x) + fid w Y (t.ship x) + t.envelope.D x ≤
      L x + fid w X x := by
  simpa [Weights.E_const] using h.transfer_ticket w (c := fun _ => 0) inps x

/-- Ship gap; gap also covers innovation. -/
theorem gap (x : V.Pt) (a : g.R)
    (e : ∀ z, L x + fid w X x ≤ L z + fid w X z + a) (y : W.Pt) :
    M (t.ship x) + fid w Y (t.ship x) + t.envelope.D x ≤
      M y + fid w Y y + a := by
  cash [h.transfer w inps x,e (t.symm.ship y),
    h.symm.transfer w (fun i => (inps i).symm) y]

variable [A.BoxCompact] [B.BoxCompact]

theorem prox : t.Link (L.prox w X) (M.prox w Y) := by
  let x := L.prox w X
  have a := h.gap w inps x 0 (fun z => by simpa using L.prox_le w X z) (M.prox w Y)
  have b := M.prox_le w Y (t.ship x)
  refine (t.link_iff x _).mpr ⟨by cash, ?_⟩
  exact (M.prox_eq w Y _ (by cash)).symm

omit inps

theorem envelope_P {x y} (k : t.Link x y) :
    t.Link (L.envelope.P x) (M.envelope.P y) :=
  h.prox .unary (fun _ => k)

theorem envelope {x y} (k : t.Link x y) : L.envelope.D x = M.envelope.D y := by
  have p := h.envelope_P k
  rw [L.envelope_eq,M.envelope_eq,h.equal p,p.d k]

end Carries
end OAI.NumberTheory.RankCircuits.Arena.Tube
