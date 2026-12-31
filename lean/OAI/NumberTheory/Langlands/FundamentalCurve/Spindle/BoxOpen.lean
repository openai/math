module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.BoxTree
import OAI.NumberTheory.Langlands.FlagChain.FlagFlatten
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet.StripeProduct

/-!
# The store is open
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

section
variable {X Y : C} {n} {m : Fin n → ℕ}

set_option backward.isDefEq.respectTransparency.types false in
lemma graft_exists (A : FlagChain (Sb X) n) (B : ∀ i, FlagChain (Sb Y) (m i)) :
    ∃ k G, ∃ e : _ ≃ Fin k, Graft A B e G := by
  let D : FlagChain (Sb (X ⊗ₒ Y)) n := A.map (fun v => v.tensor ⊤)
    (fun _ _ h => Sb.tensor_mono h le_rfl) (by simp) (by simp)
  let f (i : Fin n) (v : Sb Y) : D.Cell i :=
    ⟨(A.lo i).tensor ⊤ ⊔ (A.hi i).tensor v, le_sup_left,
      sup_le (Sb.tensor_mono (A.le i) le_rfl) (Sb.tensor_mono le_rfl le_top)⟩
  let T (i : Fin n) := (B i).map (f i)
    (fun _ _ h => sup_le_sup_left (Sb.tensor_mono le_rfl h) _)
    (RankIcc.ext (by simp [f,D]))
    (RankIcc.ext (sup_eq_right.mpr (Sb.tensor_mono (A.le i) le_rfl)))
  refine ⟨_, D.flatten T, finSigmaFinEquiv, fun i j => ?_⟩
  rw [FlagChain.flatten_lo, FlagChain.flatten_hi]
  exact ⟨rfl,rfl⟩

end

variable [Abel N] [Measured N] [Measured C] [LengthComplete C] [TensorMeasured C] [Booth S]

lemma store_open {a : Album S} {b : Calorimeter S} (ha : a.Valid) (hb : b.Valid) :
    OpenBank (store a b) where
  legal := by
    rintro _ ⟨_,_,_,_,_,_,rfl⟩ _ ⟨_,_,_,d⟩
    exact d.legal Booth.laws ha
  coin j := by
    obtain ⟨X,s,tok,h,k⟩ := ha.coin j
    exact ⟨_, (coin_box hb h).1, (coin_box hb h).2, (coin_box hb k).2⟩
  scale _ h _ _ := scale_box ha h
  tree := by
    rintro _ ⟨X,s,hs,hX,tok,p,rfl⟩ _ ⟨Y,t,ht,hY,tok',q,rfl⟩
    obtain ⟨u,hu⟩ := ha.tree tok tok' hs ht hX hY
    refine ⟨box a b u (zip p q),
      ⟨_,_,hs.tensor ht,by rw [len_tObj]; exact mul_pos hX hY,_,_,rfl⟩,?_⟩
    rintro c ⟨n,F,f,h⟩ d r
    choose m R k dR using fun i => r (f i)
    obtain ⟨N,G,e,hg⟩ := graft_exists F R
    let g : Splice (.mk s n F) t := ⟨m,R,N,G,e,hg⟩
    refine (h.tree (g := g) (u := u) hb dR ?_).mem
    have cost : (c.tree d).w = (fun x => c.w x + ∑ i,
        (F.mass i / len C X) * (d (f i)).w x) := by
      funext x
      change c.w x + c.avg _ = _
      rw [h.avg]; rfl
    rw [cost]
    refine hu h.rides (fun i => (dR i).rides) h.valid (fun i => (dR i).valid) g.F g.e _ g.graft ?_
    intro i j
    rw [Function.comp_apply, ← Splice.key, g.tree_apply]; rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
