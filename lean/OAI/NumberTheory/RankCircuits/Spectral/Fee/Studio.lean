module

public import OAI.NumberTheory.RankCircuits.Tally.Val
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Expand
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Slope
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Exposure

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Loss

open NSA Growth Dynamo Tally

set_option synthInstance.maxSize 4096

variable {g G : Scale} {A : Arena G} {V : A.Obj}
  {S : Set V.Aut} {L M N : Loss V} {X Y : V.Pt}

variable {Z : Pin → V.Pt}

namespace FastSum

variable (w : Weights)

/-- Enable `vfocus_sum` on `Weights.E`. -/
scoped instance : Attains (w.E (g:=G)) false (fun p => ∀ i, p i) where
  sure := id
  bound {p f} h _ := by
    right
    refine ⟨show 0 < (1:G.R) by cash, ?_⟩
    by_contra! k
    have : w.E f < w.E (fun _ => w.E f) := by
      focus_sum
      intro i
      simpa only [show Summator.mass (w.E (g:=G)) = 1 by rfl, one_mul] using k i (h i)
    rw [Weights.E_const] at this
    exact this.false

scoped instance : Display (w.E (g:=G)) 1 := ⟨rfl⟩

end FastSum

open scoped FastSum

/-- Setting for optimizing. -/
structure Studio (g : Scale) (S : Set V.Aut) (Z : Pin → V.Pt) : Prop where
  le : g ≤ G
  mass : g.Mod V.mass.val
  box : ∃ b, 0 ≤ b ∧ g.Mod b.val ∧ ∀ i, (Z i).box b
  commute : ∀ i ∈ S, ∀ j ∈ S, Commute i j

theorem Studio.base_mod (s : Studio g S Z) (p) : g.Mod (Z p).norm.val := by
  obtain ⟨_,_,_,h⟩ := s.box
  rtrop [(h p).norm_sq, s.mass]

theorem Studio.d_mod (s : Studio g S Z) (m : g.Mod X.norm.val) (p) :
    g.Mod (X.d (Z p)).val := by rtrop [X.d_le (Z p),s.base_mod p]

theorem Studio.fid_mod (s : Studio g S Z) (m : g.Mod X.norm.val) (w) :
    g.Mod (fid w Z X).val := by
  unfold fid
  vfocus_sum
  intro p
  rtrop only [s.d_mod m p]

theorem Studio.fid_near (s : Studio g S Z) (m : g.Mod X.norm.val)
    (n : X.Near g Y) (w) :
    fid w Z X =ₐ[g.v] fid w Z Y := by
  unfold fid
  vfocus_sum
  intro p
  rtrop only [n.d_sq (.refl _) (s.d_mod m p)]

variable [A.BoxCompact]

/-- Optimum value. -/
def optimum (L : Loss V) (w : Weights) (Z : Pin → V.Pt) : G.R := L (L.prox w Z) + fid w Z (L.prox w Z)

@[legal] theorem legal_optimum : Legal (fun (v : A.Obj) (l : Loss v) => optimum l) := by
  unfold optimum; legal

theorem optimum_le (L : Loss V) (w) (Z) (Y) :
    L.optimum w Z ≤ L Y + fid w Z Y :=
  L.prox_le w Z Y

theorem optimum_le_of (L M : Loss V) (w) (Z)
    (h : L (M.prox w Z) ≤ₐ[g.v] M (M.prox w Z)) :
    L.optimum w Z ≤ₐ[g.v] M.optimum w Z := by
  unfold optimum; rtrop only [h,L.prox_le w Z (M.prox w Z)]

namespace Studio

theorem prox_mod (s : Studio g S Z) (w) (L : Loss V) :
    g.Mod (L.prox w Z).norm.val := by
  obtain ⟨_,_,_,h⟩ := s.box
  rtrop [((L.stable w).box Z h).norm_sq,s.mass]

theorem cost_mod (s : Studio g S Z) (w) (L : Loss V) :
    g.Mod (L (L.prox w Z)).val := by
  have := s.fid_mod (X := 0) (by rw [Pt.norm_zero]; rtrop) w
  rtrop [L.prox_le w Z 0,L.zero,L.nonneg (L.prox w Z)]

theorem optimum_mod (s : Studio g S Z) (w) (L : Loss V) :
    g.Mod (L.optimum w Z).val := by
  unfold optimum
  rtrop [s.cost_mod w L,s.fid_mod (s.prox_mod w L) w]

theorem slope (s : Studio g S Z) (w) (L : Loss V) :
    ∃ c, g.Mod c.val ∧ L.Slope (L.prox w Z) c := by
  refine ⟨_,?_,L.prox_slope w Z⟩
  vfocus_sum
  exact s.d_mod (s.prox_mod w L)

variable {w : Weights}

theorem close (s : Studio g S Z)
    (h : L Y + fid w Z Y ≤ₐ[g.v] L.optimum w Z) :
    (L.prox w Z).Near g Y ∧ (L (L.prox w Z) =ₐ[g.v] L Y) := by
  unfold optimum at h
  have := L.gap w Z Y
  have n : (L.prox w Z).Near g Y := by rtrop
  exact ⟨n, by rtrop [s.fid_near (s.prox_mod w L) n w]⟩

theorem near (s : Studio g S Z) (h : Rise g S (L.prox w Z) Y) :
    (L.prox w Z).Near g Y := by
  obtain ⟨_,_,m,b⟩ := s.box
  exact h.near ((L.stable w).box Z b) m

end Studio

end OAI.NumberTheory.RankCircuits.Arena.Loss
