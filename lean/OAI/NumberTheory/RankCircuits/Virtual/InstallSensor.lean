module

public import OAI.NumberTheory.RankCircuits.Virtual.Sensor
public import OAI.NumberTheory.RankCircuits.Virtual.Charge

/-!
# Paying for a sensor
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip NumberField MeasureTheory Momentum

variable {K α : Type} [Field K] {m : Sensor K α} {x d : ℝ}
  {F : Frame S} {v : K →+* L}

abbrev slide (m : Sensor K α) (d) := { m with center := m.center + d }

lemma Interior.lo (h : Interior m x) : 0 < m.lo x :=
  div_pos (mul_pos m.band.pos h.size) (sub_pos.mpr h.2)

lemma Interior.hi (h : Interior m x) : 0 < m.hi x :=
  div_pos (mul_pos m.band.pos' h.size) (sub_pos.mpr h.1)

lemma Interior.band (h : Interior m x) (r) :
    0 < m.tent x r ↔ r ∈ Ioo (m.lo x) (m.hi x) := by
  rw [Sensor.tent, lt_min_iff,mem_Ioo,Sensor.lo, Sensor.hi,
    div_lt_iff₀ (sub_pos.mpr h.2), lt_div_iff₀ (sub_pos.mpr h.1)]
  constructor <;> intro <;> constructor <;> cash

lemma slide_tent (m : Sensor K α) (d x r) :
    (slide m d).tent x r = m.tent x r + d*r := by
  unfold Sensor.tent Sensor.plus Sensor.minus
  simp only [← min_add_add_right]
  congr 1 <;> ring


lemma toll (F : Frame S) (h : Interior m x) (hd : 0 ≤ d) :
    ∃ g : F.M → ℝ, Integrable g (Λ F.M) ∧ (∀ k, 0 ≤ g k) ∧
      (∀ k : F.M, 0 < m.tent x k.fst → d*k.fst ≤ g k) ∧
      ∫ k, g k ∂(Λ F.M) ≤ d * max 0 (Real.log (m.hi x / m.lo x)) := by
  rcases lt_or_ge (m.lo x) (m.hi x) with l|l
  · let i : Band := ⟨_,_,h.lo,l⟩
    obtain ⟨a,b⟩ := charge_info (F.slab_window i) 0 d
    refine ⟨_,a,charge_nn (fun k hk => by cash [hk.1,i.pos]), fun k hk => ?_, ?_⟩
    · rw [charge,indicator_of_mem (show k ∈ F.slab i from (h.band _).mp hk), zero_add]
    · rw [b,fee,mul_zero,zero_add,F.moment_slab,mul_comm]
      exact mul_le_mul_of_nonneg_left (le_max_right ..) hd
  · refine ⟨fun _ => 0, integrable_zero _ _ _, fun _ => le_rfl, ?_, by rw [integral_zero]; cash⟩
    simp [h.band, Ioo_eq_empty_of_le l]

namespace World
variable [Finite α] [Nonempty α] {W : World S v α} {f : Fence F} {z : Sig S L α}

lemma e_smaller {U V : Set F.M} (u : IsCell U) (v : IsCell V) (sub : U ⊆ V)
    (a : W.A x) : W.e x F U (W.e x F V a) = W.e x F U a := by
  simpa only [inter_eq_left.mpr sub] using! (W.action x).inter F u v a

abbrev Known (W : World S v α) (m : Sensor K α) (x) (F : Frame S) :=
  Slabs (W.profile x) (readWord S v m) F (m.lo x) (m.hi x) (m.tent x)

variable {y b : ℝ}

lemma Piece.endpoint (p : W.Piece m x f z) (h : Interior m x)
    (known : W.Known m x F) (e : W.Eval y z)
    (side : ∀ k ∈ f.side, m.tent x k.fst = b+(y-x)*k.fst) :
    W.Weak z (S.core y) b := by
  apply e.weak
  rw [← p.steep.fixed p.ne e]
  have cell := (Path.single _ p.ne).cell
  refine across F h.lo h.hi (glue (W.action y) F (W.val y z) _) cell ?_ ?_
  · intro V v sub out
    refine transport_bound p.tap.eval e v ((W.contraction x F v _).trans p.tap.norm_le)
      (fun k hk => ?_)
    rw [← side k (sub hk)]
    exact not_lt.mp (fun a => out k hk ((h.band _).mp a))
  · intro V lt v sub inside
    let i : Band := ⟨_,_,h.lo,lt⟩
    have vs : V ⊆ F.slab i := fun k => inside k
    refine recover p.tap.eval e ⟨v,i,vs⟩ ?_
    intro U u uv t ht
    have a := via_slabs (W.realistic x) (by unfold Sensor.tent; fun_prop) i known
      U (uv.trans vs) u t (fun k hk => (ht k hk).trans (side k (sub (uv hk))).ge)
    rw [profile,W.value_cut] at a
    rw [← p.eq,e_smaller u cell (uv.trans sub)]
    exact a

lemma Piece.pay (p : W.Piece m x f z) (h : Interior m x)
    (known : W.Known m x F) (e : W.Eval y z)
    (side : ∀ k ∈ f.side, m.tent x k.fst = b+(y-x)*k.fst)
    (low : Away {f} ∨ b < 0) {y'} (eq : y' = y + d) (e' : W.Eval y' z)
    {g} (hg : Integrable g (Λ F.M)) (nn : ∀ k, 0 ≤ g k)
    (ok : ∀ k : F.M, 0 < (slide m d).tent x k.fst → d*k.fst ≤ g k) :
    W.Can (∫ k, f.side.indicator g k ∂Λ F.M) (Lit z (rod (S.core y') b)) := by
  have a := p.tap.weak
  have c := p.endpoint h known e side
  rw [← site_core F] at a c
  have s := Path.single _ p.ne
  refine (keeps_singleton.mpr p.steep).guard.improve e' a c b low _
    (hg.indicator s.cell.isOpen.measurableSet)
    (indicator_nonneg (fun k _ => nn k)) ?_
  rw [s.eq]
  intro k hk
  rw [real_inner_smul_left, real_inner_smul_left, F.inner_H,indicator_of_mem hk, eq]
  by_cases ht : 0 < (slide m d).tent x k.fst
  · cash [ok k ht]
  · rw [slide_tent, side k hk] at ht
    cash [nn k]

lemma pay_sensor {w : Sig S L α} {r l : ℝ}
    (cz : W.Can r (Lit z (rod (S.core m.plus) (rightH m))))
    (cw : W.Can l (Lit w (rod (S.core m.minus) (leftH m))))
    (sum : reading v m = z+w) (pos : 0 < m.size) (le : r+l ≤ b) :
    W.eng.cost (W.c + Config.sensor m) W.tape ≤ W.eng.cost W.c W.tape + b := by
  have can := (cz.pair cw (fun _ _ h e => e.mono h)).weaken le
  have good := Config.good_add.mpr ⟨W.good,Config.good_sensor.mpr pos.le⟩
  simpa using can.finish good (t:=0) (by simp [Physical,used_zero]) (fun u _ h => by
    rw [add_zero]
    exact W.eng.free_sensor W.good pos w (by rw [sum,add_sub_cancel_right]; exact h.2.and h.1))

open Fence

lemma pay_slide (I : Integral v) (h : Interior m x) (hr : W.c.Holds (S.core x) m.read)
    (known : W.Known m x F) (hd : 0 ≤ d) (h' : Interior (slide m d) x) :
    W.eng.cost (W.c + Config.sensor (slide m d)) W.tape ≤ W.eng.cost W.c W.tape +
      ↑(d * max 0 (Real.log ((slide m d).hi x / (slide m d).lo x))) := by
  obtain ⟨z,w,r,l,sum⟩ := slice I hr F
  obtain ⟨g,hg,nn,ok,fee⟩ := toll F h' hd
  have rr {y} := r.steep.right r.tap.eval (y:=y)
  have ll {y} := l.steep.left l.tap.eval (y:=y)
  refine pay_sensor
    (r.pay (b:=rightH m) h known (rr h.2) ?_ (.inr (neg_lt_zero.mpr (mul_pos m.band.pos h.size)))
      (by simp [Sensor.plus]; ring) (rr h'.2) hg nn ok)
    (l.pay (b:=leftH m) h known (ll h.1) ?_ (.inl ⟨_, Finset.mem_singleton_self _,
        neg_lt_zero.mpr (peak_pos m)⟩)
      (by simp [Sensor.minus]; ring) (ll h'.1) hg nn ok)
    sum h'.size ?_
  · intro k hk
    cash [h.size,(east_side _ k).mp hk] unfold [Sensor.tent,Sensor.plus,Sensor.minus,peak,rightH]
  · intro k hk
    cash [h.size,(west_side _ k).mp hk] unfold [Sensor.tent,Sensor.plus,Sensor.minus,peak,leftH]
  apply le_trans _ fee
  have a := hg.indicator (Path.single _ r.ne).cell.isOpen.measurableSet
  have b := hg.indicator (Path.single _ l.ne).cell.isOpen.measurableSet
  rw [← integral_add a b]
  refine integral_mono (a.add b) hg (fun k => ?_)
  simp only [indicator,east_side,west_side]
  split_ifs <;> cash [nn k]

lemma install_sensor (I : Integral v) (h : Interior m x) (hr : W.c.Holds (S.core x) m.read)
    (known : W.Known m x F) :
    W.eng.cost (W.c + Config.sensor m) W.tape = W.eng.cost W.c W.tape := by
  apply le_antisymm _ (W.eng.mono W.good (Config.good_sensor.mpr h.size.le))
  have eq : slide m 0 = m := by ext <;> simp
  simpa [eq] using pay_slide I h hr known le_rfl (by rwa [eq])

lemma shift_sensor (I : Integral v) (mem : m ∈ W.c.sensors)
    (h : Interior m x) (hr : W.c.Holds (S.core x) m.read)
    (hd : 0 ≤ d) (h' : Interior (slide m d) x) :
    W.eng.cost (W.c + Config.sensor (slide m d)) W.tape ≤ W.eng.cost W.c W.tape +
      ↑(d * max 0 (Real.log ((slide m d).hi x / (slide m d).lo x))) :=
  pay_slide (F:=Classical.ofNonempty) I h hr (fun i _ _ => sensor I mem h hr _ i) hd h'

end World
end OAI.NumberTheory.RankCircuits.Virtual
