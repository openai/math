/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Joint.Refined

public import OAI.NumberTheory.RankCircuits.MW.Rotor.Run

@[expose] public section
noncomputable section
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

private theorem zero_left (D : Tariff C.k) : (0 : Tariff C.k).Apart D := by
  standardize; exact inf_le_left

private theorem zero_right (D : Tariff C.k) : D.Apart 0 := by
  standardize; exact inf_le_right

open IPred

theorem fence (i : I) (α : I ⟶ᵢ P.Sheet) : u.mill.Fence i α := by
  classical
  let D := stamp C (u.fresh i)
  let d := fun k => if k ∈ past i then u.δ (atRec i) k (P.turn (α i) (α k)) else 0
  let O := fun k => (flash S x (u.fresh i - u.fresh k)).image (u.seat k)
  have law : Legal d := by unfold d; legal
  have lab : S.Modest D := (u.bright i).fund.modest
  have pos (k) : S.Fund (d k) := by
    unfold d; split
    · exact u.fund ..
    · exact ⟨le_rfl,S.modest_zero⟩
  refine ⟨fun k => S.label (D - d k), O, ?_, ?_, ?_, ?_⟩
  · change Legal (fun k : I => S.label (D-d k)); legal
  · unfold O; legal
  · refine lab.batch u.small d pos ?_
    intro k l h
    unfold d; split
    · split
      · exact u.apart _ _ _ _ _ (.inl h)
      · exact zero_right _
    · exact zero_left _
  intro k
  change I at k


  have r := ((u.mark i).sub (u.mark k)).le
  refine ⟨requote (lab.drop (pos k).modest (pos k).nn) ?_ ?_, ?_, ?_, ?_⟩
  · change S.fee (d k) =ₐ[S.D.r]
      (if k ∈ past i then R.charge (z i - z k) else 0) / P.T
    unfold d; split
    · simpa only [u.stitch] using u.fee (atRec i) k (P.turn (α i) (α k))
    · rw [S.modest_zero.fee_eq,amount_zero,Scale.res_zero,zero_div]; trop -triggers
  · change 0 ≤ (if k ∈ past i then R.charge (z i - z k) else 0) / P.T
    exact div_nonneg (by split <;> [exact r.1; exact le_rfl]) P.T_good.1.le
  · exact (cheap lab).mpr (((u.bright i).sub (u.bright k)).cheap x (u.active k).cheap)
  · intro _
    change 1 - S.D.book.len (O k ⊔ u.seat i) =ₐ[R.B]
      1 - S.D.book.len
        (refCut S x (u.fresh k) (u.seat k) ⊔ refCut S x (u.fresh i) (u.seat i))
    unfold O
    trop -triggers only [(u.active k).join (u.active i)]
  · intro X h
    change P.Space.Sub at X
    change P.source.send X (P.score x (u.fresh i) (α i)) ≤
      (S.label D).cut (O k) ⊔ (S.label (D - d k)).cut ⊤
    by_cases p : k ∈ past i
    · rw [show d k = _ from ite_eq_left p]
      exact u.hit (atRec i) k (α i) (α k) (h p)
    · rw [show d k = 0 by exact ite_eq_right p,sub_zero]
      refine le_trans ?_ Ticket.sub₂
      exact (P.score_arrow x (u.bright i) (α i)).sendLE le_top

theorem focus {V : S.V.Sub} {D : P.Space.Sub} (d : D ≤ u.mill.focus V) (s) :
    (P.score x 0 s).image D ≤ V := by
  apply Hom.image_le.mpr
  refine le_trans d ?_
  change (⋀ₕ s, (P.score x 0 s).preimage V) ≤ _
  exact Sub.meet_le _ _

theorem outFee (i s) :
    S.fee (u.δ (core I) i s) =ₐ[S.D.r] R.charge (z i) / P.T := by
  have h := u.fee (core I) i s
  rw [u.root, show 0-z i = -z i by generalize z i = k; standardize; simp,
    charge_neg] at h
  exact h

theorem width : u.mill.w = P.W := P.W_half.symm

theorem charge_pair (R : Rotor C S) (a b : Ink) :
    R.charge (a-b) = R.charge (b-a) := by
  rw [show a-b= -(b-a) by standardize; abel, charge_neg]

theorem charge_diff (R : Rotor C S) (a : Ink) :
    R.charge (a-a) = 0 := by rw [show a-a=0 by standardize; simp,charge_zero]

theorem good : u.mill.Good where
  b_mod := by change R.B ≼ₐ[S.D.r] 1; rtrop
  T_size := ⟨P.T_good.1,P.T_good.2.1,P.T_good.2.2.1⟩
  p_large := by rw [u.price]; exact R.high.2.1
  p_mod := by rw [u.price]; exact R.high.2.2
  M_mod := u.size
  len := S.len
  width := by rw [u.width]; exact P.width
  d_upper V := by
    change (baseLabel S).d V ≤ₐ[S.D.r] _
    trop -triggers only [deg_rate V,S.levy.nn V]
  d_top := by
    change (baseLabel S).d ⊤ =ₐ[S.D.r] _
    simpa using (deg_rate (S:=S) ⊤)
  s_top := P.source_top
  core s := by
    have a := P.score_arrow x R.mark_zero s
    rw [label_zero] at a; exact a
  separate := P.separates x (u.focus le_rfl)
  record i := P.score_arrow x (u.bright i)
  expand i := by rw [u.price]; exact (u.repaint i).drop
  r_cost i := (u.mark i).le
  pair_cost i k := ((u.mark i).sub (u.mark k)).le
  pair_symm i k := charge_pair R _ _
  pair_self i := charge_diff R _

  A_cost i := by rw [u.price]; exact (u.active i).in_cost
  ref_cost i := by rw [u.price]; exact (u.active i).ref_cost
  opp_cheap i := (u.bright i).neg.cheap x (u.active i).cheap
  opp_len i := by
    change S.D.book.len ((flash S x (-(u.fresh i))).image (u.seat i)) = S.D.book.len (u.seat i)
    unfold Book.len
    rw [Iso.dim_image]
  opp_close i :=
    ⟨(u.active i).reference.2.symm.leak,(u.active i).reference.2.leak⟩
  fence := u.fence
  turn_perm := P.turn_bij
  drop i s := by
    have f := u.fund (core I) i s
    exact requote (S.modest_zero.drop f.modest f.nn) (u.outFee i s)
      (div_nonneg (u.mark i).le.1 P.T_good.1.le)
  batch_sheets i := by
    change I at i
    exact S.modest_zero.batch P.small.1 (u.δ (core I) i)
      (fun _ => u.fund ..) (fun s t ne => u.apart _ _ _ _ _ (.inr ne))
  batch_records g l := by
    change I → P.Sheet at g
    change Legal (g : I → P.Sheet) at l
    exact S.modest_zero.batch u.small (fun i => u.δ (core I) i (g i))
      (fun _ => u.fund ..) (fun i j ne => u.apart _ _ _ _ _ (.inl ne))
  test i s t D h := by
    have e := u.hit (core I) i s t (D:=D) h
    rw [u.fixed,label_zero,stamp_zero,
      show 0-u.fresh i= -(u.fresh i) by generalize u.fresh i = j; standardize; simp] at e
    exact e
  probe i V D c d := by
    rw [u.width]
    exact P.probe x c (u.active i) D (u.focus d)

private theorem reify_tariffs {k : NF} {I J : NSA.Obj.{0}} [Testable I] [Testable J]
    (f : J → I → Tariff k) (lf : Legal f := by legal) :
    ∃ g : J ⟶ᵢ (I ⟶ᵢ tariffSpace k), ∀ j i, g j i = f j i := by
  obtain ⟨g,rfl⟩ := lf.internal_pair
  standardize; exact ⟨fun j i => g (j,i),fun _ _ => rfl⟩

theorem refined : u.mill.Refined := by
  let := u.good
  have := C.G.small_hFinite I
  let : S.k.roof.r.Small u.mill.I := (show S.k.roof.r.Small I from
    ⟨inferInstance,by change C.z.r.Mod _; trop only [u.small]⟩)
  obtain ⟨g,e⟩ := reify_tariffs (fun j i => u.δ (core I) i j)
  let c (j : P.Sheet) (s : IPred I) := S.label (0 - tabulate (g j) s)
  have lc : Legal c := by unfold c; legal
  refine u.mill.refined c ?_ lc
  intro j
  change P.Sheet at j
  change TicketCube (S.label 0) (fun i => S.label (0 - u.δ (core I) i j)) (c j)
  simp only [← e]
  refine S.modest_zero.ticketCube u.small (g j) ?_ ?_
  · intro i; rw [e]; exact u.fund ..
  · intro i k ne; rw [e,e]; exact u.apart _ _ _ _ _ (.inl ne)
