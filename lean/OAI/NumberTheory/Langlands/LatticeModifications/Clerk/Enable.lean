module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.YearPrint

/-!
# Listening at a plain word
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open Filter PIT Supply Custodian
open scoped Topology Ac

variable {I : Type} {M : Machine I} {p : Lamps M}

variable {r : PIT.Station I} {h : Holders p}
  {S : Type*} {b : Books h.gears}

/-- Some client with this word and this annual share. -/
lemma Desk.ticket {U : UFrame I} (d : Desk U h S)
    (A : I → Tokens) {m : ℝ} (hm : 0 ≤ m) :
    ∃ E : Battery M, Tendsto (d.share ⟨A,E⟩) U.f (𝓝 m) := by
  let c := d.Z.coin U A
  choose E he using fun i => (M.bench i).has_rank
    (m * (h i).width / max 0 (c.unit i)) (div_nonneg (mul_nonneg hm (h i).pos.le) (le_max_left ..))
  refine ⟨E, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [c.pos] with i hi
  change m = (M.bench i).rank (E i) * c.unit i / _
  rw [he,max_eq_right hi.le]
  field_simp [(h i).pos.ne']

/-- The desk attached to year pages on a deck. -/
def desk (Z : Booklet h b S) (D : Deck r.U) (W : ℝ) : Desk r.U h S :=
  ⟨D.epoch, b, Z, W⟩

variable [PrintingKit] {D : Deck r.U} {c : I → Vacuum.RateCard}
  {Z : Booklet h b S} {W : ℝ} {x : Client M}

lemma desk_listens
    (printing : Printing r D c b) (imprint : Z.Imprint r D c W)
    (valid : h.Valid r.U)
    (budget : ∀ k : ℝ, ∃ C, ∀ᶠ i in r.U.f, ∀ α, payOK r.F (D.tray i) α →
      ‖r.here α.width‖ ≤ k → ∃ y ≤ C, (Z.wallet (D.epoch.inn i) α).Fiscal y)
    (z : Period.Steady r x.A)
    {m : ℝ} (hz : Tendsto ((desk Z D W).share x) r.U.f (𝓝 m)) :
    (desk Z D W).Listens x m where
  valid := valid
  uses := imprint.uses printing z.toPlainPage
  income := hz
  budget := by
    let u := r.temper (fun i => (x.A i).width)
    have ha := ((PrintingKit.claims printing).width z.toPlainPage z.attained.tendsto).norm
    have h' : ‖u‖ < ‖u‖+1 := lt_add_one _
    obtain ⟨C,hC⟩ := budget (‖u‖+1)
    refine ⟨C, ?_⟩
    filter_upwards [hC,ha.eventually (ge_mem_nhds h'), printing.page z.toPlainPage]
      with i hi hx ok using hi _ ok hx

lemma desk_share {m : I → Marker}
    (printing : Printing r D c b) (imprint : Z.Imprint r D c W)
    (z : PaidPage r x.A m) :
    (desk Z D W).share x =ᶠ[r.U.f]
      fun i => (M.bench i).rank (x.E i) * r.unit m i / W := by
  filter_upwards [imprint.coin_mark printing z] with i hi
  change _ * (Z.coin _ _).unit i / _ = _
  rw [hi,Holders.cash_unit]
  rw [div_eq_iff (h i).pos.ne']
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
