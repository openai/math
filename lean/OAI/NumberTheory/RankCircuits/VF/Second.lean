/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Pair

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Tally

set_option synthInstance.maxSize 4096

namespace NSA

namespace Scale

variable {G : Scale}

/-- A legal stand-in for `G.res` on [-b,b]. -/
def windowRes (G : Scale) (b : ℝˢ) (mb : G.Mod b) (t : ℝˢ) : G.R :=
  G.res' (min b (max (-b) t)) (by trop)

@[legal] theorem legal_windowRes : Legal (windowRes G) := by unfold windowRes; legal

theorem windowRes_eq {b t : ℝˢ} (mb : G.Mod b) (ht : -b ≤ t) (ht' : t ≤ b) :
    G.windowRes b mb t = G.res t := by
  unfold windowRes
  change G.res _ = _
  rw [max_eq_right ht,min_eq_right ht']

theorem lineInt_linear {a b : ℝˢ} (e : a ≤ b) (ma : G.Mod a) (mb : G.Mod b)
    (f : ℝˢ → G.R) (hf : ∀ t, a < t → t ≤ b → f t = G.res t)
    :
    2 * lineInt a b f = G.res b ^ 2 - G.res a ^ 2 := by
  unfold lineInt
  have idt : reval (G.line a b ma mb) f = reval (G.line a b ma mb) G.res := by
    have x := reval_approx_on (G.line a b ma mb) (f:=G.res) (g:=fun t => t)
      (by legal) fun _ h => by rtrop [line_supp h]
    have y := reval_approx_on (G.line a b ma mb) (f:=f) (g:=fun t => t)
      (by legal) fun t h => by
        rw [hf _ (line_supp h).1 (line_supp h).2]
        rtrop [line_supp h]
    rtrop only [x,y]
  rw [idt, reval_line_id, max_eq_left (by rtrop)]
  ring

end Scale
end NSA

namespace HX.Obj.Flag

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {X : V.Flag} {a b : ℝˢ}

theorem Within.second (hx : X.Within a b) (e : a ≤ b) (ma : G.Mod a) (mb : G.Mod b)
    (f : ℝˢ → G.R) (hf : ∀ t, a < t → t ≤ b → f t = G.res t)
    (l : Legal f := by legal) :
    X.pair X - G.res a ^ 2 * V.dim = lineInt a b (fun t => 2 * f t * (X.cut t).dim) := by
  obtain ⟨F,x,_,_⟩ := X.frame X
  rw [x.pair x]
  refine Eq.trans (b:=Scale.sum fun i => lineInt a b
    (fun t => 2 * f t * (if t ≤ x.val i then F.mass i else 0))) ?_ ?_
  · rw [← F.sum_mass]
    focus_sum; intro i
    rcases (F.mass_nonneg i).eq_or_lt with h|h
    · simp only [← h,ite_self,mul_zero,sub_zero,lineInt_const e]
    obtain ⟨lo,hi⟩ := (x.within_iff _ _).mp hx i h
    rw [← sub_mul, x.res_eq, ← sq, ← Scale.lineInt_linear lo ma (x.mod i) f
      (fun t ht he => hf t ht (he.trans hi))]
    layer t
    rcases le_or_gt t (x.val i) with h|h
    · simp [h,h.trans hi]
    · simp [not_le.mpr h]
  · layer t
    rw [(x.marks t).dim]
    split
    · focus_sum; intro; split <;> ring
    · simp [*]

theorem box.second (hx : X.box b) (b0 : 0 ≤ b) (mb : G.Mod b) :
    X.pair X - G.res b ^ 2 * V.dim =
      lineInt (-b) b (fun t => 2 * G.windowRes b mb t * (X.cut t).dim) := by
  rw [← neg_sq (G.res b), ← Scale.res_neg]
  exact
    Within.second hx (by trop) mb.neg mb (G.windowRes b mb) (fun _ h => Scale.windowRes_eq mb h.le)

end HX.Obj.Flag
end OAI.NumberTheory.RankCircuits
