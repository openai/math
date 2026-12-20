/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Kite.Sample

public import OAI.NumberTheory.RankCircuits.MW.Rotor.Runs
public import OAI.NumberTheory.RankCircuits.MW.Kite.Stair

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.MW.Rotor

open NSA Growth HX HX.Obj Square Cabinet
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} (R : Rotor C S)

namespace Pack
variable {R} (P : R.Pack)
open Book Stage Tariff

namespace Run
variable {P} {x : C.Loop} {I : NSA.Obj.{0}} {z : I → Ink} {U : I → S.V.Sub}
  (u : P.Run x z U) [C.G.Small I] [Nonempty I]

theorem refund (i : I) :
    -(baseLabel S).d (u.seat i) ≤ₐ[R.B] S.levy.rate (U i) := by
  have f : S.levy.rate (u.seat i) ≤ₐ[S.D.r] S.levy.rate (U i) := (u.repaint i).fee _ _
  rtrop only [f,deg_rate (u.seat i)]

open Tally

variable [HFinite I]
theorem pays (bank : C.G.R)
    (bound : Scale.sum (fun i => S.levy.rate (U i)) / P.T ≤ₐ[R.B] bank) :
    u.mill.PaysFor S.levy (P.meter x) bank where
  fee := by
    refine AlmostLE.trans ?_ bound
    have lu : Legal U := u.legal_U
    rw [sum_avg _]
    change -((C.G.res (hcard I) / P.T) * avg (fun i => (baseLabel S).d (u.seat i))) ≤ₐ[R.B] _
    focus_sum; intro i
    rw [mul_div_right_comm]
    xtrop -triggers only [u.refund i,u.size,P.T_good,C.G.small_card_pos I,
      (C.G.res (hcard I)/P.T)*(S.levy.rate (U i)+(baseLabel S).d (u.seat i))]
  height V := by
    change (baseLabel S).d V =ₐ[R.B] _
    rtrop only [deg_rate V]
  energy V c := by
    rw [Mill.energy,u.price]
    have l := P.meter_bound x c _ (u.focus (le_refl (u.mill.focus V)))

    change _ ≤ₐ[R.B] _ - _ / P.T
    exact (show ∀ a b : C.G.R, a ≤ₐ[S.D.r] b → a ≤ₐ[R.B] b from fun _ _ h => by rtrop only [h]) _ _ l

theorem like (raw : I → S.V.Sub)
    (eq : ∀ i, U i = (flash S x (z i)).image (raw i)) (i) :
    R.Like (refCut S x (u.fresh i) (u.seat i)) (raw i) :=
  ((u.repaint i).ref (u.token i)).trans ((u.token i).undo (eq i))

theorem calib (raw : I → S.V.Sub)
    (eq : ∀ i, U i = (flash S x (z i)).image (raw i)) (lr : Legal raw)
    (q : I → C.G.R) (l : Legal q) (m : ∀ i, q i ≼ₐ[R.B] 1) (V) :
    u.mill.M * avg (fun i : I => q i * S.D.book.leak V (u.mill.refCut i)) =ₐ[R.B]
      Scale.sum (fun i => q i * waste V (raw i)) / P.T := by
  change (C.G.res (hcard I) / P.T) *
    avg (fun i => q i * S.D.book.leak V (refCut S x (u.fresh i) (u.seat i))) =ₐ[R.B] _
  rw [sum_avg _]
  focus_sum; intro i
  rw [mul_div_right_comm, show waste V (raw i) = S.D.book.leak V (raw i) by rw [waste,S.dim]; rfl]
  xtrop -triggers only [(u.like raw eq i).right V,m i,u.size,
    (C.G.res (hcard I)/P.T) * q i *
      (S.D.book.leak V (refCut S x (u.fresh i) (u.seat i)) - S.D.book.leak V (raw i))]

end Run
end Pack

/-- Auxiliary control for both pulses. -/
def toll (x : C.Loop) : Levy S.V where
  rate U := R.p *
    ((Levy.loss (C.listen S.s (C.basic x false))).rate U +
     (Levy.loss (C.listen S.s (C.basic x true))).rate U)
  legal_rate := by legal
  nn U := mul_nonneg R.pos.le (add_nonneg (Levy.nn ..) (Levy.nn ..))
  bot := by simp
  top := by simp

theorem toll_cost (x F) :
    (R.toll x).cost F = R.pulse x false F + R.pulse x true F := by
  rw [pulse_eq,pulse_eq,←mul_add]
  rw [fee,← Levy.loss_cost,fee,← Levy.loss_cost]
  unfold Levy.cost; layer t; unfold toll; dsimp only; ring

variable {R} {x : C.Loop}

theorem Ready.toll_mod {F} (u : R.Ready x F) : (R.toll x).cost F ≼ₐ[R.B] 1 := by
  rw [toll_cost]; trop -triggers only [u.pulse true,u.pulse false]

theorem token {z} (m : R.Mark z) {U}
    (h : S.levy.rate U ≺ₐ[R.B] R.p) (t : (R.toll x).rate U ≺ₐ[R.B] R.p) :
    R.Token x z U := by
  rw [← flag_cost] at h
  rw [← flag_cost,toll_cost,pulse_eq,pulse_eq] at t
  refine ⟨m,h,le_rfl,by trop -triggers,?_,?_⟩
  · exact rest S zero_le_one (by trop) (flag_box U) (by rtrop only [h,R.high])
  · rintro (_|_) <;>
      trop -triggers only [t,R.pos,C.nn S.s U.flag (C.basic x true),
        C.nn S.s U.flag (C.basic x false)]


namespace Pack
variable (P : R.Pack)

private theorem nonpos {k : Kite C.G} {z : k.I → Ink} {F : k.I → S.V.Flag}
    (good : k.Good R.B) (mark : ∀ i, R.Mark (z i))
    (r : ∀ i, R.charge (z i) = k.r i)
    (t : ∀ i j, R.charge (z i - z j) = k.t i j)
    (lz : Legal z) (lf : Legal F)
    {a} (lo : a ≤ 0) (b : a ≼ₐ[R.B.val] 1)
    (fit : ∀ i, (F i).Within a 0)
    (ready : ∀ i, R.Ready x ((flash S x (z i)).move (F i))) :
    ∃ X, k.Wins R.B F S.levy (P.meter x) a 0
      (k.bank F (fun i => flash S x (z i)) S.levy) X := by
  let g := fun i => flash S x (z i)
  obtain ⟨v,h⟩ : ∃ v : k.Roll S.V, v.Sound R.B P.T R.p F g S.levy (R.toll x) :=
    Kite.Recipe.sample ⟨_,_,_,_,_,_,_,_,good,lf,by legal,lo,b,fit,
      ⟨P.T_good.1,P.T_good.2.1⟩,⟨R.pos,P.T_good.2.2.2⟩,
      fun i => (ready i).height,fun i => (ready i).toll_mod⟩

  obtain ⟨u⟩ := P.run x (fun i => z (v.addr i)) (v.put g)
    (fun i => token (mark _) (h.costH i) (h.costL i)) h.count
    (by legal) (by unfold g; legal)
  let := u.good


  refine Mill.Code.wins (z:=u.mill) u.refined ?_ (u.pays _ h.fee) lo b fit
  refine ⟨v.addr,v.legal_addr,lf,good,fun _ => r _,fun _ _ => t _ _,?_⟩
  intro q l m V
  have c := u.calib v.cut (fun _ => rfl) v.legal_cut (fun i => q (v.addr i))
    (by legal) (fun _ => m _) V
  exact c.trans (h.moment q l m V)

private theorem ready_shift {F : S.V.Flag} (h : R.Ready x F) (a ma) :
    R.Ready x (F.shift a ma) where
  height := by rw [Stage.height,Levy.shift]; exact h.height
  pulse b := by
    have p := h.pulse b
    rw [pulse_eq,fee,←Levy.loss_cost] at p ⊢
    rw [Levy.shift]; exact p


/-- Flag BG, internal atom arrays. -/
theorem wins {k : Kite C.G} {z : k.I → Ink} {F : k.I → S.V.Flag}
    (good : k.Good R.B) (mark : ∀ i, R.Mark (z i))
    (r : ∀ i, R.charge (z i) = k.r i)
    (t : ∀ i j, R.charge (z i - z j) = k.t i j)
    (lz : Legal z) (lf : Legal F)
    {c} (cap : R.Cap c)
    (fit : ∀ i, (F i).box c)
    (ready : ∀ i, R.Ready x ((flash S x (z i)).move (F i))) :
    ∃ X, k.Wins R.B F S.levy (P.meter x) (-c) c
      (k.bank F (fun i => flash S x (z i)) S.levy) X := by
  rcases cap with ⟨n,b⟩
  have m : C.G.Mod c := by trop [R.below]
  obtain ⟨X,w⟩ := P.nonpos (F:=fun i => (F i).shift (-c) m.neg) (x:=x)
    good mark r t lz (by legal)
    (a:= -c + -c) (by cash) (by rtrop)
    (fun i => by simpa using Flag.Within.shift (fit i) (-c) m.neg)
    (fun i => by rw [Iso.move_shift]; exact ready_shift (ready i) _ _)
  rw [Kite.bank_shift] at w
  exact ⟨X.shift c m, by simpa [add_assoc] using w.shift c m⟩
