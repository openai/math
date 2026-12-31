module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Shavings
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Balance
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Stages
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Stock

/-!
# Grade stage

Layered shavings meet the balance conditions, hence amplification restores
all budgets.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

open ArithmeticIntersections
open scoped Ac ComplexConjugate

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {s : Signal}
  {A : Type} [PartialOrder A] [BoundedOrder A] {r : Ruler A}
  {w : Paint r Trial} {q : Probe L} {t : SlotTape R L Trial} {I : A → t.base.Cut}
  {B C : Box L} {U : Set Nat.Primes} {p : Nat.Primes} {j : ℤ} {d : ℝ}

namespace Backlit

variable (h : Backlit P U w t I) (b : ∀ l, Shaving I l)
include h

private theorem bot : I ⊥ = ⊥ :=
  (eq_of_le_of_rk_ge bot_le (by rw [h.coat.rk_eq,r.bot,mul_zero,Sb.rk_bot])).symm

private theorem top : I ⊤ = ⊤ := by
  refine eq_of_le_of_rk_ge le_top ?_
  rw [h.coat.rk_eq,r.top,mul_one,h.valid.rk_top,h.one,one_mul]

private theorem distance (x y : t.base.Cut) :
    r.Budget (fun l => rdist ((b l).route x) ((b l).route y) / r.width l) (rdist x y) := by
  refine ⟨fun i => rdist (I i ⊓ x) (I i ⊓ y), fun l => ?_, by simp [h.bot,h.top]⟩
  have z := (b l).router.bill x y
  rw [(b l).high,(b l).low] at z
  exact div_le_div_of_nonneg_right z (r.width_pos _).le


private theorem bill {x} {d : ℝ} (p : Paid t.base x d) :
    ∃ c, r.Budget c d ∧
      ∀ l, Paid (b l).tgt ((b l).route x) (r.width l * c l) := by
  have k i : ∃ e : ℝ, 0 ≤ e ∧ e ≤ d ∧ t.base.d (I i ⊓ x) = ↑(-e) := by
    have z : Paid t.base (I i) 0 := by rw [Paid,h.clear i]; simp
    obtain ⟨_,_,a,_,_,p',k⟩ := z.uncross p h.valid.neutral
    obtain ⟨e,ep,ed,v,_⟩ := p'.adjust h.valid.neutral
    exact ⟨e,ep,by linarith,v⟩
  choose e ep ed v using k
  refine ⟨_,⟨e,fun l => le_refl (r.slope e l),(sub_le_self _ (ep _)).trans (ed _)⟩,fun l => ?_⟩
  rw [Paid,r.width_slope,(b l).degree (by rw [(b l).low]; exact h.clear _),
    (b l).high,(b l).low,EReal.neg_le, ← EReal.coe_neg,
    show -(e l.hi - e l.lo) = (-e l.hi) - (-e l.lo) by ring, EReal.coe_sub]
  have a := t.base.d_add_d_le (I l.hi ⊓ x) (I l.lo)
  rw [h.clear l.lo,add_zero,inf_right_comm (I l.hi) x,inf_eq_right.mpr
    (h.coat.mono l.lt.le), v,v] at a
  exact (EReal.sub_le_iff_le_add (by simp) (by simp)).mpr a


variable [∀ p, (P.spec p).Good]

private theorem lens (z : t.Reads U p j B C d) {E} (he : MeasurableSet E) :
    r.Budget (fun l => (((b l).tape r).lensPair P p d B C).law.real E)
      ((t.lensPair P p d B C).law.real E) := by
  let m := t.lensPair P p d B C
  let s := (P.spec p).sp 0 d t.base
  let k := (P.place p).weight * d * B.mass
  have kp := mul_pos (mul_pos (P.place p).weight_pos z.pos) B.mass_pos
  refine ⟨fun i => rk (s (I i) ⊓ m.cell E) / k, fun l => le_of_eq ?_, ?_⟩
  · have y : ((b l).tape r).Reads U p j B C d := ⟨z.toLens,z.mem,z.src,z.tgt⟩
    have a := (h.shavings (b l)).lensPair_rk_cell y he
    have cell :
        (((b l).tape r).lensPair P p d B C).cell E = (b l).wet (P.place p) 0 d (m.cell E) := by
      rw [h.lens_eq (b l) z]
      exact (h.wet_lens (b l) z).cell E
    dsimp only
    erw [cell, ((b l).wetRouter 0 d (P.spec p)).rank,(b l).high,(b l).low] at a
    rw [Ruler.slope,← sub_div,
      show rk (s (I l.hi) ⊓ m.cell E) - rk (s (I l.lo) ⊓ m.cell E) = _ from a]
    rw [show ((b l).tape r).mult = r.width l from rfl]
    unfold k
    field_simp [(P.place p).weight_pos.ne',z.pos.ne',B.mass_pos.ne',(r.width_pos l).ne']

  · dsimp only [s,m,k]
    erw [h.top,h.bot,(P.spec p).sp_top,(P.spec p).sp_bot,top_inf_eq,bot_inf_eq,
      Arith.rk_sb_bot,zero_div,sub_zero,h.valid.lensPair_rk_cell z he,h.one,
      one_mul,mul_div_cancel_left₀ _ kp.ne']


theorem balance : Balance P U w t (fun l => (b l).tape r) := by
  refine ⟨fun l => h.shavings (b l), fun _ => rfl,
    fun z _ he => h.lens b z he,fun _ _ hp => h.bill b hp,?_⟩
  intro B hb u _ e c hv
  obtain ⟨x,l,err,p⟩ := hv
  obtain ⟨cost,k,y⟩ := h.bill b p
  refine ⟨_,_, (h.distance b x ((t.mark B).cell u)).mono (fun _ => le_rfl) err,k,
    fun i => ⟨_,(b i).router.mono l,?_,y i⟩⟩
  change rdist _ (((t.mark B).image (b i).route).cell u) ≤ r.width i * (_ / _)
  rw [(h.dry (b i) hb).cell,mul_div_cancel₀ _ (r.width_pos i).ne']

end Backlit

theorem Glass.grading [∀ p, (P.spec p).Good]
    {T K} (g : Glass s P w q T K)
    (c : ∀ n x, Paid (T n).base (K n x) 0) :
    ∃ G, Grading P s.good w T G := by
  have h n : Backlit P s.good w (T n) (K n) := by
    refine ⟨g.valid n,g.mult n,g.coating n,fun x => le_antisymm
      ((g.valid n).neutral.nonpos _) ?_⟩
    have z := c n x
    rwa [Paid,EReal.coe_zero,EReal.neg_le,neg_zero] at z
  let b n l := Classical.choice ((h n).shaving l)

  refine ⟨fun l n => (b n l).tape r, fun n => (h n).balance _,fun _ _ => rfl,?_⟩
  intro l n m lt
  obtain ⟨_,f,a⟩ := g.coherent lt
  exact (h m).across (b m l) (h n) (b n l) f a


theorem horizon (hs : s.Valid) : Horizon s.good := by
  have := hs.prob
  intro a b h
  simpa [Signal.primes] using hs.horizon a b h (fun _ => 1) continuous_const ⟨1,by simp⟩

theorem grade [Stock] (amp : HaveAmplification) : Grade := by
  intro D _ s A _ _ r w hs z
  obtain ⟨L,q,T,K,g,c⟩ := z
  have := Stock.excess D
  have : ∀ p, (D.P.spec p).Good := fun p => (Stock.places D univ).spec (mem_univ p)
  obtain ⟨_,h⟩ := g.grading (c trivial)
  exact h.layered amp (Stock.places D _) (horizon hs) g


end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector
