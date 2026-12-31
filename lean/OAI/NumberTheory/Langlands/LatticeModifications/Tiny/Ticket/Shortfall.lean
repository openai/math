module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Ticket.Vestiaire

/-!
# Uniformizing visibility over the packet

Select a term of maximum shortage annually. It may depend on the
outer index as well; this is why we prove locking. Since total
auxiliary rank in marker units is bounded we can sum the shortages.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Rees Filter Topology
open scoped Ac

set_option autoImplicit false

variable {r : Roster} {I : Type} {S : Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {U : Lamps B}
  {w : Kiosk B}
  {o : Opera x y v U w}

namespace Ticket

variable (t : Ticket o) (p : Poster x w)

private theorem occupied (o : Opera x y v U w) (p : Poster x w) :
    ∀ᶠ i in v.wheel.U.f, Nonempty (p.notice.box i).idx := by
  have h := (Poster.paid p.q).tends
  have e : PIT.rank B x.wharf.st.U p.q.val.box = 1 := p.one
  rw [e] at h
  rw [o.left.uf]
  filter_upwards [h.eventually (lt_mem_nhds zero_lt_one)] with i hi
  obtain ⟨j⟩ : Nonempty (p.q.val.box i).idx := by
    by_contra! n
    have : weight B p.q.val.box i = 0 := by simp [weight]
    exact ne_of_gt hi this
  exact ⟨( ((), ()), j )⟩

abbrev part (i : v.Years) (j : (p.notice.box i.2).idx) : Slip B i.2 :=
  let r := Office.forms _ (t.playbill p).box i (j, ())
  ⟨r.root,r.rest,r.fee⟩

def short (i : v.Years) (j : (p.notice.box i.2).idx) : ℝ :=
  t.flare.shortage (o.shades t.a) i (written p i.2 j) (t.part p i j)

def shortfall (i : v.Years) : ℝ :=
  ∑ j, t.short p i j * (B.bench i.2).rank ((p.notice.box i.2).term j).aux

private theorem liftChoice {M : Type} {F : Filter M} {X : M → Type} [∀ i, Nonempty (X i)]
    {p : ∀ i, X i → Prop} (h : ∀ᶠ i in F, ∃ x, p i x) :
    ∃ x : ∀ i, X i, ∀ᶠ i in F, p i (x i) :=
  ⟨fun i => Classical.epsilon (p i),h.mono fun _ h => Classical.epsilon_spec h⟩

theorem paid_off (b : ℚ) (hb : 0 < b) (hw : p.width = b • step x)
    (g : Receipts.Valid v.st.U (Office.forms _ (t.playbill p).box)) :
    Tendsto (t.shortfall p) v.st.U.f (𝓝 0) := by
  have kl : ∀ᶠ i in v.st.U.f, ∃ q : Tokens × Slip B i.2, ∃ j,
      q = (written p i.2 j,t.part p i j) ∧
      ∀ k, |t.short p i k| ≤ |t.short p i j| := by
    filter_upwards [(v.turret.snd _).eventually (occupied o p)] with i h
    obtain ⟨j,_,f⟩ := Finset.exists_max_image Finset.univ
      (fun k => |t.short p i k|) Finset.univ_nonempty
    exact ⟨_,j,rfl,fun k => f k (Finset.mem_univ k)⟩
  let : ∀ i, Nonempty (Slip B i) := fun _ => ⟨⟨∅,∅,0⟩⟩
  obtain ⟨q,hq⟩ := liftChoice kl
  have lock := t.lock p (fun i => (q i).1) (hq.mono fun i h => by
    obtain ⟨j,e,_⟩ := h
    exact ⟨j,congrArg Prod.fst e⟩)
  rw [hw] at lock
  have vis := t.covers b hb _ lock (fun i => (q i).2)
  rw [← o.left.uf] at vis
  let n := x.wharf.st.unit w.left.mark
  let loss i := t.flare.shortage (o.shades t.a) i (q i).1 (q i).2
  have van : Tendsto (fun i => loss i / n i.2) v.st.U.f (𝓝 0) := by
    apply vis
    filter_upwards [hq,g,(v.turret.snd _).eventually (t.split p)] with i h d e
    obtain ⟨j,h,-⟩ := h
    have k := d (j,())
    rw [Split.read (e j)] at k
    rw [h]
    exact ⟨k.principal,k.rest,k.mint⟩
  have r := p.revenue o
  unfold HasMass at r
  have pull : Tendsto Prod.snd v.st.U.f x.wharf.st.U.f := by
    rw [← o.left.uf]; exact v.turret.snd _
  have m := van.abs.mul (r.comp pull)
  rw [abs_zero, zero_mul] at m
  apply squeeze_zero_norm' _ m
  filter_upwards [hq] with i h
  obtain ⟨j,e,k⟩ := h
  change ‖_‖ ≤ |loss i / n i.2| * (weight B p.notice.box i.2 * n i.2)
  have pn : 0 < n i.2 := x.wharf.st.unit_pos ..
  rw [abs_div,abs_of_pos pn,mul_comm (weight ..),← mul_assoc,div_mul_cancel₀ _ pn.ne']
  rw [weight,Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j' _ => ?_)
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (Bench.rank_nonneg ..)]
  apply mul_le_mul_of_nonneg_right _ (Bench.rank_nonneg ..)
  dsimp only [loss]
  rw [e]
  exact k _

end Ticket

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
