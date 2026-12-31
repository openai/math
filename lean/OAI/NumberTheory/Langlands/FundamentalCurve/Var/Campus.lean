module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Field
public import OAI.NumberTheory.Langlands.Degree.CapacityRecovery
public import OAI.NumberTheory.Langlands.Degree.DegreeSlice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Extend

/-!
# Campuses supply exact venues
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac NNReal Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D} {g : Gallery D}
variable {m d : Machine D.P} {E : N}
variable {T : Rule m E} {X : M.Sq m.A.pos} {z : M.Rect m.A.pos Unit}
variable {k total : ℝ}
variable {L Q : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice Q] [Ranked Q] [CutOK Q]

namespace Campus
variable {φ : Degree Q} {see : Rule m E → Q} {r : ℝ}
    (c : Campus V X z φ see r)
    (ht : D.Formula T) (h : Accord V X z T k total)
include c ht

private lemma fence (t : ℝ) (a : ℝ≥0) :
    V.price X z t [(a,T)] * r = hm φ t [(a,see T)] :=
  c.price t (J := [(a,T)]) (by simpa)

include h

lemma tight {t : ℝ} {a : ℝ≥0} (ha : k + max t 0 ≤ a) :
    hm φ t [(a,see T)] = φ.capacity (see T) t := by
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
    (φ.tendsto_capacity_penalize_top (see T) t) ?_
  filter_upwards [eventually_ge_atTop a] with b hb
  rw [← c.fence ht,h.sat t ha (b := b) (ha.trans hb),c.fence ht,hm,
    φ.add_charges_penalize,CutTilt.charges_nil,add_zero]

lemma whole :
    φ (see T) = ↑(total*r) := by
  refine tendsto_nhds_unique_of_eventuallyEq (φ.tendsto_capacity_sub (see T))
    tendsto_const_nhds ?_
  filter_upwards [h.tail] with t ht'
  have p := Real.le_coe_toNNReal (k + max t 0)
  rw [← c.tight ht h p, ← c.fence ht, ht' _ p, c.rank ht]
  ring_nf

lemma venue (b : Gate L Q) (top : see T = b.up ⊤) {d : Degree L}
    (e : ∀ u, d u = φ (b.up u)) :
    Venue V X z T k total d (b.dn ∘ see) r where
  pos := c.pos
  bot := by rw [Function.comp_apply,c.bot,b.dn_bot]
  top := by rw [Function.comp_apply,top,b.dn_top]
  mono a l := b.dn_mono (c.mono a) ((c.mono l).trans top.le)
  rank q := by
    rw [Function.comp_apply, ← b.rank,b.ret ((c.mono q.2).trans top.le),c.rank q.1]
  semistable u := by rw [e]; exact c.nonpos _
  whole := by rw [← EReal.coe_eq_coe_iff,d.coe_total,e,← top,c.whole ht h]
  price t _ ha J hj := by
    rw [c.price, CutTilt.refMap_cons,top, CutTilt.refMap_comp]
    · refine b.fee e (by rw [← top]; exact c.tight ht h ha) _ ?_
      exact (CutTilt.uses_refMap ..).mpr (hj.mono (fun _ q => (c.mono q.2).trans top.le))
    · exact (CutTilt.uses_cons ..).mpr ⟨ht,hj.mono (fun _ q => q.1)⟩

lemma staged : Staged V X z T k total := by
  let e : (⊥ : Q) ≤ see T := bot_le
  let d := φ.slice e (by simp) (by rw [c.whole ht h]; exact EReal.coe_ne_bot _)
  refine ⟨_,_,_,_,d,_,_,c.venue ht h (Gate.head _) rfl (fun u => ?_)⟩
  change φ u.val - φ ⊥ = φ u.val
  rw [φ.bot, sub_zero]

end Campus

lemma Accord.staged [SurfaceTheorem] [PriceTheorem]
    (v : V.Regulated) (ht : D.Formula T) (hx : D.Legal m X)
    (h : Accord V X z T k total) : Staged V X z T k total := by
  obtain ⟨p,_,hp⟩ := v.key
  obtain ⟨_,leg,n,i,hi⟩ := Voice.Audible.quote_exists hx z
  let j := (Machine.Emb.plus _ _).trans i
  have atj : D.At j X := hi.restrict (Arc.free_plus ..)
  obtain ⟨P⟩ := v.model hi.green p ((sndA ..).trans i.a) E
  have pos := D.jewel.positive hi.green
  suffices c : Campus V X z P.φ (P.see ∘ (fun U : Rule m E => U _ j)) (D.S.total n) from
    c.staged ht h
  refine ⟨pos,P.bot,?_,?_,P.nonpos,?_⟩
  · intro U W a
    rw [Function.comp_apply,Function.comp_apply,← inf_eq_left,← P.inf,
      inf_eq_left.mpr (a _ _)]
  · intro U hu
    rw [Function.comp_apply,P.rank (hu.le _ _),atj.weight hx hu,Rule.weight,
      div_mul_cancel₀ _ pos.ne']
  · intro t J hj
    rw [v.toAudible.key_price hp J hj leg hi,CutTilt.refMap_comp]
    exact P.cost ..

lemma Parlor.campus {ι : Type} [Fintype ι] {P : Parlor g V ι E Q}
    {x d} (h : P.Hire x d) (b : Book g ι m) :
    Campus V b.X (b.aim * M.col x) d (P.view b) 1 where
  pos := zero_lt_one
  bot := P.bot b
  mono _ _ a := inf_eq_left.mp (by rw [← P.inf, inf_eq_left.mpr a])
  rank hu := by rw [P.rk_view b hu, mul_one]
  nonpos := h.nonpos
  price t _ hj := by rw [h.price b t _ hj,mul_one]

end OAI.NumberTheory.Langlands.FundamentalCurve.Var
