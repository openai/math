module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.LyricCredit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.LyricFlat
import OAI.AlgebraicGeometry.Langlands.FrameSlope

/-! # Chord identities on short arcs -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck

open AlgebraicGeometry.Langlands

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
  {Y : Deck O σ} {D : Setting R} {r : Reading D O}
  {F : FieldOver R.toGround} {C : Scene S F} {ct : Y.Activation r C} {P : Y.Spar}
  {K : CFF.FunctionField R.k} {T : Finset K.Places} {b : BG Y.special K T}
  {j : Y.Chart b} {U : Finset K.Places} {δ : ℝ}

open Sampling Berk

def Sweep (cr : Y.Crest ct) (j : Y.Chart b) (a : EPicR Y.special.gd) (V : Charge D C σ) : Prop :=
  j.OnShort ct fun {U _} x =>
    ∀ {d}, d ∈ b.event r →
      ∃ s : K.Places → ℝ, ∃ h : x.Spot → ℝ,
        ∑ w ∈ U, s w = b.degree a ∧
        HarmOn (inner F.K x.A) h ∧
        ∀ z f v, cr.friend x z d f v → V d f v = h z + x.Γ.slope s (Berk.pt z)

theorem credit_of_sweep [Finite σ] [LyricFlat R] (cr : Y.Crest ct) (hy : Y.Valid)
    (sw : ∀ {K : CFF.FunctionField R.k} {T : Finset K.Places} {b : BG Y.special K T}
      (j : Y.Chart b) (m : VCharge P),
      Sweep cr j (EPicR.cls m.special) (ct.recite (RealCoeff.of m.total.div)))
    {a v} (h : P.Contributes ct a v) : Credit cr (fun b => b.degree a) v where
  natural := by obtain ⟨m,rfl⟩ := h.recites; exact ct.recite_natural _
  flat _ d x w _ fix := by
    obtain ⟨p,_,e⟩ := fix
    have hh := (h.smooth hy d x w).2 fun z z' => by rw [ct.red,ct.red,e,e]
    exact fun _ _ => hh _ trivial
  sweep j := by
    induction h with
    | charge m => exact sw j m
    | zero => exact Chart.OnShort.of_forall fun _ _ _ _ => ⟨0,0,by simp,
        fun _ _ => HarmAt.const 0, fun _ _ _ _ => by simp [CFF.Frame.slope]⟩
    | add _ _ i k =>
      refine (i.and k).mono (fun x h _ hd => ?_)
      obtain ⟨s,g,e,a,r⟩ := h.1 hd
      obtain ⟨t,f,e',a',r'⟩ := h.2 hd
      refine ⟨s+t,g+f,by simp [Finset.sum_add_distrib,e,e'], fun _ hx => (a _ hx).add (a' _ hx), ?_⟩
      intro z _ _ h
      simp only [Pi.add_apply,r _ _ _ h,r' _ _ _ h,CFF.Frame.slope_add]
      exact add_add_add_comm ..
    | smul c _ i =>
      refine i.mono fun x h _ hd => ?_
      obtain ⟨s,g,e,a,r⟩ := h hd
      refine ⟨c • s,c • g,by simp [← Finset.mul_sum,e], fun _ hx => (a _ hx).const_mul c, ?_⟩
      intro z _ _ h
      simp [r _ _ _ h,mul_add,CFF.Frame.slope,mul_assoc,Finset.mul_sum]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck
