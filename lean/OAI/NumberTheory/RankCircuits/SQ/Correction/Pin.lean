/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Correction.Wheel

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Correction

open Growth NSA Tally HX
open scoped Classical

set_option synthInstance.maxSize 4096

open Square Square.Curve
open HX.Obj
open scoped HX.Sizes

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t} {q : Correction t}
variable {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj}

namespace Wheel

variable {P : q.Port H}
variable (w : Wheel P)
variable (d e : G.R) (A B M N : P.total.Sub)

/-- Objective: cost, scaled up and tie-broken by a strictly convex, offset-biased
reward in mask dimension. -/
def obj (d : G.R) (A M : P.total.Sub) :=
  G.res G.v * w.cost A M - (d * M.dim + M.dim^2)

@[legal] theorem legal_obj : Legal (@obj G _ H t q) := by unfold obj; legal

def Pinned (d : G.R) (A M : P.total.Sub) : Prop :=
  ∀ N, w.obj d A M ≤ₐ[t.h.v] w.obj d A N

theorem cost_submod (h : A ≤ B) :
    w.cost A (M ⊓ N) + w.cost B (M ⊔ N) ≤ w.cost A M + w.cost B N := by
  unfold cost expected; focus_sum
  intro i
  have h' : w.orbit A i ≤ w.orbit B i := (w.turn i).hom.image_mono h
  simpa only [Hom.id_stop, Hom.id_pass, inf_eq_left.mpr h', sup_eq_right.mpr h']
    using toll_grade q.c (Hom.id _) (w.orbit A i) (w.orbit B i) M N

theorem obj_submod (h : A ≤ B) :
    w.obj d A (M ⊓ N) + w.obj e B (M ⊔ N) +
      M.leak N * (e-d + 2*N.leak M) ≤ w.obj d A M + w.obj e B N := by
  have g : 0 ≤ G.res G.v := by rtrop
  unfold obj Sub.leak
  rw [inf_comm N]
  cash only [g,w.cost_submod A B M N h,M.dim_inf_add_sup N]

namespace Pinned

variable {w d e A B M N}

theorem ordered (hm : w.Pinned d A M) (hn : w.Pinned e B N)
    (h : A ≤ B) (hd : d+1 ≤ e) : t.h.Tiny (M.leak N) := by
  rtrop only [w.obj_submod d e A B M N h, hd, hm (M ⊓ N), hn (M ⊔ N)]

theorem still (hm : w.Pinned d A M) : w.Still t.h M := by
  refine w.transmits M ?_
  intro i hi
  change t.h.Tiny ((w.orbit M i).leak M)
  have e : w.obj d A (w.orbit M i) ≤ₐ[t.h.v] w.obj d A M := by
    simp only [obj,dim_orbit]; rtrop only [w.cost_orbit A M i hi]
  rtrop only [e, w.obj_submod d d A A (w.orbit M i) M le_rfl, w.turn_leak_symm M i,
    hm (w.orbit M i ⊓ M), hm (w.orbit M i ⊔ M)]

theorem best (hm : w.Pinned d A M) (hd : t.h.Mod d) : w.Best A M := by
  refine ⟨hm.still, ?_⟩
  obtain ⟨N,e⟩ := exists_penalty q.c (w.orbit A) (by legal)
  change w.price A = w.cost A N at e
  have p := hm N
  unfold obj at p
  rtrop +ring only [hd,p,e,P.mod_total,hm.still.cost_eq A,w.price_le_cost A M,
    M.dim_le,N.dim_le,G.res G.v * (w.cost A M - w.cost A N)]

end Pinned

private theorem tangent (c : G.R) (hc : G.res G.v * (q.c-c) = d + 2*N.dim) :
    w.obj d A M + (M.dim-N.dim)^2 =
      G.res G.v * expected c (w.orbit A) M + N.dim^2 := by
  unfold obj cost expected
  focus_sum
  intro i
  unfold toll
  cash only [hc]

theorem pinned_of_mask (h : ∀ b, w.obj d A M ≤ w.obj d A (HP.mask (w.orbit A) b)) :
    w.Pinned d A M := by
  intro N
  have g : 0 < G.res G.v := by rtrop
  let c := q.c - (d + 2*N.dim) / G.res G.v
  have hc : G.res G.v * (q.c-c) = d + 2*N.dim := by cash only [g]
  obtain ⟨b,e⟩ := (low_spec (f := fun b => expected c (w.orbit A)
    (HP.mask (w.orbit A) b)) (by legal)).1
  let K := HP.mask (w.orbit A) b
  have ek : expected c (w.orbit A) K = penalty c (w.orbit A) := e
  have k : w.obj d A K ≤ w.obj d A N + G.res G.v * HP.error P.total.dim := by
    cash -zeta only [w.tangent d A K N c hc, w.tangent d A N N c hc,
      g, ek, penalty_le c (w.orbit A) (by legal) N]
  have j : w.obj d A M ≤ w.obj d A K := h b
  unfold HP.error HP.size at k
  rtrop only [j,k,P.mod_total]

theorem exists_pinned : ∃ M, w.Pinned d A M := by
  have lf : Legal (fun b => w.obj d A (HP.mask (w.orbit A) b)) := by legal
  obtain ⟨b,h⟩ := lf.exists_min
  exact ⟨_,w.pinned_of_mask d A _ h⟩

theorem exists_best : ∃ M, w.Best A M := by
  obtain ⟨M,h⟩ := w.exists_pinned 0 A
  exact ⟨M,h.best (by rtrop)⟩

variable {I : NSA.Obj.{0}}

theorem choose_pinned [Testable I] (d : I → G.R) (A : I → P.total.Sub)
    (ld : Legal d) (la : Legal A) :
    ∃ M : I → P.total.Sub, Legal M ∧ ∀ i, w.Pinned (d i) (A i) (M i) := by
  have lf : Legal (fun i b => w.obj (d i) (A i) (HP.mask (w.orbit (A i)) b)) := by legal
  obtain ⟨b,lb,h⟩ := lf.choose_min (by legal)
  exact ⟨fun i => HP.mask (w.orbit (A i)) (b i),
    by legal, fun i => w.pinned_of_mask _ _ _ (h i)⟩

end Wheel

/-- Closing a schedule up to exact nesting. -/
theorem close_tail {V : H.Obj} {s : Scale} {I : NSA.Obj.{0}}
    [G.Small I] [s.Small I] [Preorder I]
    (lo : Legal (fun i j : I => i ≤ j))
    (A : I → V.Sub) (la : Legal A)
    (h : ∀ i j, i ≤ j → s.Tiny ((A j).leak (A i))) :
    ∃ B : I → V.Sub, Legal B ∧ Antitone B ∧ ∀ i, s.Tiny ((A i).delta (B i)) := by
  let K i j := if i ≤ j then A j else ⊥
  have lk : Legal K := by unfold K; legal
  refine ⟨fun i => Sub.join (K i), by legal, ?_, fun i => ?_⟩
  · intro i j hij
    refine Sub.join_mono fun k => ?_
    by_cases hj : j ≤ k
    · simp [hj, hij.trans hj]
    · simp [hj]
  · have h₀ : (A i).leak (Sub.join (K i)) = 0 := by
      apply Sub.leak_eq_zero.mpr
      exact le_trans (by simp [K]) (Sub.le_join (K i) i)
    have h₁ : s.Tiny (Scale.sum (fun j => (K i j).leak (A i))) := by
      vfocus_sum; intro j
      unfold K
      split
      · exact h _ _ ‹_›
      · rw [Sub.bot_leak]; rtrop
    unfold Sub.delta
    rtrop +zetaDelta only [h₀,h₁,Sub.join_leak (K i) (A i)]

/-- Legal, nested schedule of stationary minimizers. The offset d is
a decreasing index (at least unit separation). -/
theorem Wheel.schedule {P : q.Port H} (w : Wheel P)
    {I : NSA.Obj.{0}} [PartialOrder I] [G.Small I] [t.h.Small I]
    (lo : Legal (fun i j : I => i ≤ j))
    (d : I → G.R) (ld : Legal d)
    (md : ∀ i, t.h.Mod (d i)) (hd : ∀ i j, i < j → d j + 1 ≤ d i)
    (A : I → P.total.Sub) (la : Legal A) (ha : Antitone A) :
    ∃ M : I → P.total.Sub, Legal M ∧ Antitone M ∧ ∀ i, w.Best (A i) (M i) := by
  obtain ⟨N,ln,hn⟩ := w.choose_pinned d A ld la
  have h : ∀ i j, i ≤ j → t.h.Tiny ((N j).leak (N i)) := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | lt
    · rw [Sub.leak_self]; rtrop
    · exact (hn j).ordered (hn i) (ha hij) (hd i j lt)
  obtain ⟨M,lm,hm,e⟩ := close_tail lo N ln h
  exact ⟨M,lm,hm,fun i => ((hn i).best (md i)).congr (e i)⟩

end OAI.NumberTheory.RankCircuits.SQ.Correction
