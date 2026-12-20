/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Joint.Cube
public import OAI.NumberTheory.RankCircuits.MW.Stage.Tint
public import OAI.NumberTheory.RankCircuits.MW.Ticket.Batch
public import OAI.NumberTheory.RankCircuits.MW.Stage.Split

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Square Square.Curve
open scoped Square.CastFees

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Stage
open Tariff
open scoped Bounds

variable {z : Station} (S : Stage z)
variable [PlaceAPI]
variable [SQ.Passage]


abbrev label (D : Tariff z.k) := (S.adel D).tag
@[legal] theorem legal_label : Legal S.label := by unfold label; legal

structure Fund (R : Tariff z.k) : Prop where
  nn : 0 ≤ R
  modest : S.Modest R

theorem spare_toll : S.Spare toll := by
  refine ⟨toll_nn,?_⟩
  rw [toll, amount_arch]
  rtrop

variable {S} {D R T : Tariff z.k}

theorem Loan.fund (L : S.Loan) : S.Fund L.debit := ⟨L.debit_nn,L.modest⟩

open Book.Ticket

/-- Every whole ticket can be tested using deep pays. -/
theorem Modest.detect (d : S.Modest D) {P : S.D.book.Ticket S.V} (depth : ℝˢ)
    (m : S.r.Mod (depth / S.N))
    (test : ∀ F, S.Fund F → depth ≤ F.deg → (S.label (D-F)).cut ⊤ ≤ P) :
    (S.label D).cut ⊤ ≤ P := by
  let c := max (depth / S.N) 0
  have c₀ : 0 ≤ c := le_max_right ..
  have cm : S.r.Mod c := by dsimp [c]; trop -triggers only [m]
  have t (L : S.Loan) (l : c ≤ L.price) : (L.paid D).tag.cut ⊤ ≤ P := by
    have led : depth ≤ L.debit.deg := by
      apply (div_le_div_iff_of_pos_right S.N_pos).mp
      change _ ≤ S.amount L.debit
      rw [L.debit_amount]
      exact le_trans (le_max_left ..) l
    have i : (L.paid D).tag.Arrow (S.label (D-L.debit)) (Hom.id _) := (L.id_paid d).1
    exact (i.cutLE le_rfl).trans (test _ L.fund led)
  obtain ⟨L,u,l,_⟩ := Loan.issue S.k.has₁ S.k.near₁ S.k.coat₁ c₀ cm
  obtain ⟨J,v,j,_⟩ := Loan.issue S.k.has₂ S.k.near₂ S.k.coat₂ c₀ cm
  refine LE.le.trans (Desk.Label.belt_crt (L.paid_belt D) (J.paid_belt D) S.enough
    (by rw [u,v]; exact S.k.ne₁₂) d.balanced) (supLE (t L l) (t J j))

theorem Modest.crt (d : S.Modest D) (r : S.Fund R) (t : S.Fund T) (apart : R.Apart T) :
    (S.label D).CRT (S.label (D-R)) (S.label (D-T)) := by
  refine d.detect (hurdle z.k + R.deg + T.deg) ?_ ?_
  · rw [add_div,add_div]
    change S.r.Mod (_ + S.amount R + S.amount T)
    trop -triggers only [S.hurdle_tiny,r.modest.amount,t.modest.amount]
  intro F f deep
  obtain ⟨a,u,v⟩ := Tariff.crt r.nn t.nn f.nn apart deep
  have la := ((f.modest.sub r.modest).add S.spare_toll.modest).lite u
  have lb := ((f.modest.sub t.modest).add S.spare_toll.modest).lite v
  have eq : S.sv (1-a) = Hom.id _ - S.sv a := by
    rw [eq_sub_iff_add_eq,sv,sv, ← z.ver_add S.live lb.cheap la.cheap, ← z.scalar_add,
        show 1-a+a=1 by standardize; simp]
    exact S.sv_one
  refine Book.Label.send_add (g := S.sv a) ?_ ?_ le_top
  · exact S.scalar_flow (d.sub f.modest) (d.sub r.modest) S.spare_toll
      (u.mono (by apply le_of_eq; abel))
  rw [←eq]
  exact S.scalar_flow (d.sub f.modest) (d.sub t.modest) S.spare_toll
    (v.mono (by apply le_of_eq; abel))

theorem Modest.diamond (d : S.Modest D) (r : S.Fund R) (t : S.Fund T) (apart : R.Apart T) :
    (S.label D).Diamond (S.label (D-R)) (S.label (D-T))
      (S.label (D-T-R)) (S.fee R) where
  top := d.drop r.modest r.nn
  bot := (d.sub t.modest).drop r.modest r.nn
  left := (d.drop t.modest t.nn).arrow
  right := by rw [sub_right_comm]; exact ((d.sub r.modest).drop t.modest t.nn).arrow
  cheap := (d.tint_to (d.sub t.modest)).cheap _
  crt := d.crt r t apart



section

open scoped Classical
variable {I : NSA.Obj.{0}} [z.G.Small I]

@[internal] def tabulate {k : NF} [h : HFinite I] (δ : I ⟶ᵢ tariffSpace k) (s : IPred I) : Tariff k :=
  ★(letI := h; letI := Fintype.ofFinite I; ∑ i ∈ Finset.univ.filter s, δ i)

theorem Modest.ticketCube [fin : HFinite I] (d : S.Modest D) (small : S.r.Mod (hcard I : ℝˢ))
    (δ : I ⟶ᵢ tariffSpace z.k) (h : ∀ i, S.Fund (δ i))
    (apart : ∀ i j, i ≠ j → Apart (δ i) (δ j)) :
    TicketCube (S.label D) (fun i => S.label (D-δ i))
      (fun s => S.label (D - tabulate δ s)) := by
  constructor
  · have e : tabulate δ IPred.emptyP = 0 := by standardize with fin; simp
    rw [e,sub_zero]
  intro s i hi
  have pos := S.N_pos
  have nn : ∀ i, 0 ≤ δ i := fun i => (h i).nn
  obtain ⟨j,nonneg,bound⟩ :
      ∃ j, 0 ≤ tabulate δ s ∧
          S.amount (tabulate δ s) ≤ hcard I * S.amount (δ j) := by
    standardize with fin pos nn hi
    let := Fintype.ofFinite I
    obtain ⟨j,_,b⟩ := Finset.exists_max_image Finset.univ (fun i => (δ i).deg) ⟨i,by simp⟩
    refine ⟨j, Finset.sum_nonneg (fun i _ => nn i), ?_⟩
    rw [← mul_div_assoc,Nat.card_eq_fintype_card]
    apply div_le_div_of_nonneg_right _ pos.le
    refine le_trans (Divisor.deg_mono
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        (fun i _ _ => nn i))) ?_
    rw [Divisor.deg_sum]
    exact (Finset.sum_le_sum b).trans (by simp)
  have t : S.Fund (tabulate δ s) := by
    refine ⟨nonneg,.nn nonneg ?_⟩
    trop -triggers only [bound,small,(h j).modest.amount,S.amount_nn nonneg]
  have eq : tabulate δ (IPred.plus i s) = tabulate δ s + δ i := by
    standardize with fin hi
    let := Fintype.ofFinite I
    rw [add_comm, ← Finset.sum_insert (by simp [hi])]
    apply Finset.sum_congr
    · ext; simp
    · simp
  rw [eq, ← sub_sub]
  refine ⟨_,d.diamond (h i) t ?_⟩
  standardize with fin hi apart
  let := Fintype.ofFinite I
  intro v
  rw [Divisor.inf_apply,Divisor.sum_apply,Divisor.zero_apply,min_le_iff]
  refine or_iff_not_imp_left.mpr (fun hn => Finset.sum_nonpos ?_)
  intro j hj
  have hj := (Finset.mem_filter.mp hj).2
  have hv := apart i j (by rintro rfl; contradiction) v
  rw [Divisor.inf_apply,Divisor.zero_apply,min_le_iff] at hv
  exact hv.resolve_left hn

theorem Modest.batch (d : S.Modest D) (small : S.r.Mod (hcard I : ℝˢ))
    (δ : I → Tariff z.k) (h : ∀ i, S.Fund (δ i))
    (apart : ∀ i j, i ≠ j → (δ i).Apart (δ j)) (law : Legal δ := by legal) :
    (S.label D).Batch (fun i => S.label (D-δ i)) := by
  obtain ⟨δ,rfl⟩ := law.internal
  have fin := z.G.small_hFinite I
  intro _ cheap
  refine Book.Label.batch (a := S.label D) (b := fun i => S.label (D-δ i))
    ?_ (fun s => S.label (D - tabulate δ s)) ?_ (by legal) (by legal) cheap
  · change _ ≼ₐ[S.D.r] _
    rtrop only [small]
  exact (d.ticketCube small δ h apart).sq

end

end Stage
end OAI.NumberTheory.RankCircuits.MW
