/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Kite.Charges

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Tally
set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

namespace Kite
variable (k : Kite G) (F : k.I → V.Flag) (H E : Levy V)

def potential (X : V.Flag) :=
  H.cost X + k.bid * (dot X X / 2) -
    Scale.sum fun i => k.w i * k.r i * dot X (F i)

def hit (X : V.Flag) := Scale.sum fun i => k.w i * dot X (F i)

def interaction (f : k.I → k.I → G.R) :=
  Scale.sum fun i => Scale.sum fun j => k.w i * k.w j * k.t i j * f i j / 2

theorem target_eq (X) (hf : Legal F := by legal) :
    k.target F H X = k.potential F H X +
      Scale.sum fun i => k.w i * k.r i * dot (F i) (F i) / 2 := by
  unfold target potential sqDist bid
  rw [add_sub_assoc, add_assoc]
  congr 1
  focus_sum; intro; cash

private theorem mix_sum :
    Scale.sum (fun i => k.w i * k.mix i) = 2 * k.mass * k.bid := by
  calc
    _ = k.mass * Scale.sum (fun i => k.w i * k.r i) +
        Scale.sum k.w * k.bid := by focus_sum; intro; cash unfold [mix]
    _ = _ := by cash unfold [bid,mass]

namespace Good
variable {k} {b : G.R} (h : k.Good b)
include h


theorem interact_swap {f} (lf : Legal f) :
    k.interaction f = k.interaction (fun i j => f j i) := by
  unfold interaction
  unfold Scale.sum Scale.sumOn; rw [reval_comm (f := fun i j => k.w i * k.w j * k.t i j * f i j / 2) _ _ (by legal)]
  focus_sum
  intro i; focus_sum; intro j
  rw [h.comm i j]
  cash

theorem interact_left {f : k.I → G.R} (lf : Legal f)
    (m : ∀ i, f i ≼ₐ[b] 1) :
    k.interaction (fun i _ => f i) =ₐ[b]
      Scale.sum (fun i => k.w i * k.mix i * f i / 2) := by
  have := h.count
  unfold interaction
  focus_sum; intro i
  calc
    _ = k.w i * Scale.sum (fun j => k.w j * k.t i j) * f i / 2 := by
      focus_sum; intro; cash
    _ =ₐ[b] _ := by
      trop only [((h.center i).mul_left (h.w i).2).mul_right (m i)]

/-- Polarization of the bridge around a reference system of pairings. -/
theorem polarization (lf : Legal F)
    (q : k.I → G.R) (mq : ∀ i, q i ≼ₐ[b] 1)
    (pair : k.I → k.I → G.R)
    (metric : ∀ i j, sqDist (F i) (F j) = q i + q j - 2 * pair i j)
    (lq : Legal q := by legal) (lp : Legal pair := by legal) :
    k.interaction pair =ₐ[b]
      Scale.sum (fun i => k.w i * k.mix i * q i / 2) - k.bridge F := by
  have eq : k.interaction pair + k.bridge F =
      (k.interaction (fun i _ => q i) + k.interaction (fun _ i => q i)) / 2 := by
    unfold interaction bridge
    focus_sum; intro; focus_sum; intro; rw [metric]; cash
  rw [← h.interact_swap (f := fun i _ => q i) (by legal)] at eq
  trop only [eq,h.interact_left lq mq]

end Good

theorem radius_form (X : V.Flag) (lf : Legal F := by legal) :
    k.radius F X = k.mass * k.bid * dot X X -
        k.mass * Scale.sum (fun i => k.w i * k.r i * dot X (F i)) -
        k.bid * k.hit F X +
        Scale.sum (fun i => k.w i * k.mix i * dot (F i) (F i) / 2) := by
  rw [show k.mass * k.bid = Scale.sum (fun i => k.w i * k.mix i) / 2 by
    rw [mix_sum]; cash]
  unfold radius sqDist hit
  focus_sum; intro; cash unfold [mix]

private theorem slope_rule {b D N : G.R}
    (h : ∀ d : G.R, 0 < d → d < 1 → d * D ≤ₐ[b] d^2 * N)
    (m : N ≼ₐ[b] 1) :
    D ≤ₐ[b] 0 := by
  rcases le_or_gt D 0 with n|p
  · exact .of_le n
  let d := min (1/2) (D / (1+2*|N|))
  have t : 0 < d ∧ d < 1 ∧ d^2*N ≤ d*D/2 := by
    have l : 0 < d ∧ d < 1 ∧ d*N ≤ D/2 := by
      unfold d
      refine ⟨?_,?_,?_⟩ <;> cash only [p]
    exact ⟨l.1,l.2.1,by cash only [l]⟩
  have e := h d t.1 t.2.1
  have : d*D ≺ₐ[b] 1 := by trop only [e,p,t]
  unfold d at this
  trop only [this,p,m]


private theorem potential_scale (X) (s : G.R) (ns : 0 < s)
    (lf : Legal F := by legal) :
    k.potential F H (X.scale s.val s.mod) =
      s * k.potential F H X + k.bid * (s^2-s) * (dot X X / 2) := by
  simp only [potential, Levy.scale, dot_scale, Scale.res_val, max_eq_left ns.le]
  rw [dot_comm X (X.scale _ _), dot_scale,Scale.res_val,max_eq_left ns.le]
  tally_cash only

variable {k F H E}

theorem root {a} {b bank} {X}
    (h : k.Good b) (p : a ≤ 0) (m : a ≼ₐ[b.val] 1)
    (lf : Legal F) (hf : ∀ i, (F i).Within a 0)
    (hx : X.Within a 0)
    (prox : ∀ Y, Y.Within a 0 → k.potential F H X ≤ₐ[b] k.potential F H Y)
    (earn : k.interaction (fun i j => dot (F i) (F j)) - bank ≤ₐ[b]
      k.bid * (- E.cost X + k.hit F X)) :
    k.Wins b F H E a 0 bank X where
  fits := hx
  prox Y y := by
    rw [k.target_eq F H X,k.target_eq F H Y]
    trop only [prox Y y]
  main := by
    have r : k.potential F H X + k.bid * (dot X X / 2) ≤ₐ[b] 0 := by
      refine slope_rule (N := k.bid * (dot X X / 2)) ?_ ?_
      · intro d u l
        have t : 0 < (1-d).val ∧ (1-d).val < 1 := by rtrop only [u,l]
        have y := prox _ ((hx.scale (1-d).val (1-d).mod).mono
          (by cash only [p,t]) (by cash))
        rw [k.potential_scale F H X (1-d) (by cash)] at y
        trop +ring only [y]
      · trop only [h.bid,dot_small hx hx p m]
    unfold potential at r
    rw [k.radius_form F X]
    trop +ring only [earn,r.mul_left_nonneg h.mass.1 h.mass.2,
      h.polarization F lf (fun i => dot (F i) (F i))
        (fun i => dot_small (hf i) (hf i) p m)
        (fun i j => dot (F i) (F j)) (fun _ _ => rfl)]

end Kite
end OAI.NumberTheory.RankCircuits.MW
