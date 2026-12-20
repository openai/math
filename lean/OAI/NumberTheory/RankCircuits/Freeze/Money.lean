module

public import OAI.NumberTheory.RankCircuits.Flags.Envelope
public import OAI.NumberTheory.RankCircuits.Igneous.Numbers

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena


set_option synthInstance.maxSize 4096

variable {A : Arena gS} {V : A.Obj}

@[trop_unfold] def coin : gS.R := (gS.res U)^914

/-- Vanishing monetary precision. -/
@[trop_unfold] def Close (X Y : V.Pt) : Prop :=
  X.d Y ≺ coin⁻¹

namespace Close
variable {X Y Z : V.Pt}

@[refl] theorem refl (X : V.Pt) : Close X X := by rw [Close,Pt.d_self]; rtrop
@[symm] theorem symm (h : Close X Y) : Close Y X := by rwa [Close,Y.d_comm]
theorem trans (h : Close X Y) (k : Close Y Z) : Close X Z := by rtrop [X.d_triangle Y Z]

theorem iso (h : Close X Y) (j : V.Aut) : Close (j X) (j Y) := by rwa [Close,j.d]
end Close

@[trop_unfold] def Limit (c : gS.R) := c ≼ coin^2

def Budget (E : Envelope V) (c : gS.R) (X : V.Pt) : Prop :=
  Limit c ∧ E.D X ≤ₐ[2] c

def Flat (E : Envelope V) (c : gS.R) (X : V.Pt) : Prop :=
  Limit c ∧ E.D X =ₐ[2] c

variable {E : Envelope V} {c : gS.R} {X Y Z : V.Pt}

theorem Flat.budget (h : Flat E c X) : Budget E c X :=
  ⟨h.1, by trop only [h.2]⟩

theorem Budget.close (h : Budget E c X) (k : Close X Y) :
    E.D X =ₐ[2] E.D Y := by
  rcases h with ⟨a,b⟩
  have rx : E.radius X ≼ coin := by rtrop
  have ry : E.radius Y ≼ coin := by rtrop [E.radius_triangle X Y]
  rtrop only [E.abs_D_sub X Y,k,rx,ry]

theorem Budget.pay (h : Budget E c X) (k : Close X Y) : Budget E c Y :=
  ⟨h.1, by trop only [h.close k,h.2]⟩

theorem Flat.pay (h : Flat E c X) (k : Close X Y) : Flat E c Y :=
  ⟨h.1, by trop only [h.budget.close k,h.2]⟩

theorem Budget.mono (h : Budget E c X) (k : E.D Y ≤ E.D X) : Budget E c Y :=
  ⟨h.1, by trop [h.2]⟩

theorem Budget.flat (h : Budget E c X) (p : Flat E c Y) (k : E.D Y ≤ E.D X) :
    Flat E c X :=
  ⟨h.1, by trop only [h.2,p.2,k]⟩

private theorem gain (E : Envelope V) (X Y : V.Pt) :
    E.D (X.seg Y (1/2)) + ((E.P X).d (E.P Y) - X.d Y)^2/8 ≤
      (E.D X + E.D Y)/2 := by
  cash [E.gain X Y (t:=1/2) (by cash) (by cash)]

theorem Budget.mid (h : Budget E c X) (k : Budget E c Y)
    (m : Close (X.seg Y (1/2)) Z) : Budget E c Z :=
  pay ⟨h.1, by trop only [h.2,k.2,gain E X Y]⟩ m

theorem Flat.balanced (f : Flat E c Z)
    (h : Budget E c X) (k : Budget E c Y) (m : Close (X.seg Y (1/2)) Z) :
    Flat E c X ∧ (E.P X).d (E.P Y) =ₐ[2] X.d Y :=
  ⟨⟨h.1, by trop only [(f.pay m.symm).2,h.2,k.2,gain E X Y]⟩,
    by trop only [(f.pay m.symm).2,h.2,k.2,gain E X Y]⟩

theorem Limit.zero : Limit 0 := by rtrop

theorem Flat.self (h : Limit (E.D X)) : Flat E (E.D X) X :=
  ⟨h, by trop⟩

theorem Limit.ball (h : E.D X = 0) (d : X.d Y ≼ coin) : Limit (E.D Y) := by
  have r : E.radius X = 0 := by cash
  rtrop [E.radius_triangle X Y]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
