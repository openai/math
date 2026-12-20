module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Current
public import OAI.NumberTheory.RankCircuits.DeskTheory.Traffic
public import OAI.NumberTheory.RankCircuits.DeskTheory.Core

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Flow (Test Read Ctx Request)


namespace Kit

variable {k : Kit C} (c d : Ctx k.flow)


variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α}

section Bridge
variable (k : Kit C)

lemma desk_ht (hx : x.Ready) :
    (k.desk hx).ht = hx.ht :=
  ht_eq _

lemma desk_liquid (hx : x.Ready) (t : Ticket K α) :
    (k.desk hx).liquid t = hx.liquid (fun w => manifest S K (t w)) := rfl

lemma desk_H (hx : x.Ready) (f : α → β) :
    (k.desk hx).H f = x.H f :=
  H_eq _ _

lemma desk_e (hx : x.Ready) :
    (k.desk hx).e = x.e :=
  k.desk_H hx id

lemma desk_cold (hx : x.Ready) (t : Exact α) :
    (k.desk hx).ctx.Q none 0 t = x.price .cold (manifest S K t) :=
  Q_single_cold (k.desk hx) t

lemma desk_joint (hx : x.Ready) (z : Ctx k.flow) (f : α × z.Ω → β) :
    ((k.desk hx).ctx.prod z).ent f = (x.prod (rig z 0)).H f := by
  rw [ent_prod]
  exact ((single_iso (k.desk hx)).prod (.refl _)).H (hx.roll.prod (rig_ready z).roll) f

lemma desk_rebate (hx : x.Ready) (f : α → β) (a : Request k.flow) :
    a.rebate (k.desk hx).ctx f =
      ∑ v ∈ a.places, wt K *
        (a.depth v * x.H f - x.up (.fin v) (send (a.depth v) f)) := by
  unfold Request.rebate
  have e : (k.desk hx).ctx.ent f = x.H f := k.desk_H hx f
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [e,Q_single_exact (k.desk hx) _ _ f]

lemma dom_of_extension [Finite Ω'] [Nonempty Ω'] {y : Reel C Ω' β}
    (hx : x.Ready) (hy : y.Ready) {f : α → β} (e : x.Extension y f) :
    (k.desk hy).Dom id (k.desk hx) f := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a,rfl⟩
    exact e.onto a
  · intro z A g
    rw [desk_joint, desk_joint]
    exact e.dom (rig_ready z) (fun a => g a.1 a.2)

lemma fresh_desk [Finite α] [Nonempty α] :
    ∃ d : Desk k.setup α, d.e = Real.log (Nat.card α) ∧ d.ht = 0 :=
  ⟨k.desk Reel.fresh_ready,
    (k.desk_e _).trans Reel.fresh_e, (k.desk_ht _).trans Reel.fresh_ht⟩

end Bridge

lemma ticket_mono (d : Desk k.setup α) {t u : Ticket K α}
    (h : ∀ w, t w ≤ u w + Test.exact 0 id) : d.liquid t ≤ d.liquid u := by
  rw [liquid_eq,liquid_eq]
  apply Reel.Ready.liquid_mono
  intro w
  have r := (st d).ready.run
  have g := (simpleLab C (.arch w)).pay_mono r (h w)
  rw [Lab.pay_plain _ r (plain_tape _), Lab.pay_plain _ r (plain_tape _),
    Reel.up, Reel.up, map_add,manifest_exact,add_comm _ (send 0 id),
    (st d).ready.send_zero _ (good_manifest _ _ _)] at g
  exact (sub_le_sub_iff_right _).mp g

lemma rig_all (r : ℝ) : (rig c 0).placeAt r = rig c (fun _ => r) := by
  ext1
  · funext t
    simp only [Reel.placeAt_shot, rig_shot, Pi.zero_apply, Shot.shift_zero,
      map_sum, Shot.pull_shift]
  · funext a
    apply c.symbols.injective
    rw [Reel.placeAt_port, rig_port, rig_port]

/-- Desk formed by merge. -/
abbrev jointDesk := k.desk (rig_ready c)

lemma joint_Q (v) (r : ℝ) (s : d.I → ℝ) (t) :
    ((jointDesk c).ctx.prod d).Q v (Sum.elim (fun _ => r) s) t =
      (c.prod d).Q v (Sum.elim (fun _ => r) s) t := by
  have i := single_iso_start (jointDesk c) (fun _ => r)
  have eq : (st (jointDesk c)).reel = rig c 0 := rfl
  rw [eq,rig_all] at i
  rw [Q_prod,Q_prod]
  exact Lab.pay_iso_same _ (i.prod (.refl _)) ((rig_run c _).prod (rig_run d _)) t

lemma joint_liquid (t : ∀ i, Ticket K (c.desk i).1) :
    (jointDesk c).liquid (fun w => ∑ i, (t i w).pull (c.sym i)) ≤
      ∑ i, (c.desk i).2.liquid (t i) := by
  rw [jointDesk,desk_liquid]
  have h := Reel.Ready.liquid_pi (fun i => (item c i).ready)
    (fun i w => good_manifest S K (t i w))
  have g := (rig_ready c).liquid_iso
    (Reel.Ready.pi (fun i => (item c i).ready)) (rig_zero_iso c)
    (t := fun w => ∑ i, pull (proj i) (manifest S K (t i w)))
    (by simp [good_manifest])
  simp only [map_sum,pull_pull] at g
  simp only [map_sum,manifest_pull]
  exact g.le.trans h

lemma Traffic.merge (tr : k.Traffic) : Merge c (jointDesk c) where
  carry i := tr.inlet (item c i).ready (rig_ready c) (rig_zero_inlet c i)
  H f := (k.desk_H _ f).trans (ent_eq c f).symm
  joint z := joint_Q c z
  liquid := joint_liquid c

lemma Traffic.image (tr : k.Traffic) (hx : x.Ready) (f : α → β) :
    ∃ y, Image (k.desk hx) f y := by
  have s : Function.Surjective (Set.rangeFactorization f) := Set.rangeFactorization_surjective
  let r := hx.flight s good_zero
  refine ⟨k.desk r,
    (tr.flight hx s good_zero).comp Subtype.val,
    (k.dom_of_extension hx r (hx.flight_ext s good_zero)).comp Subtype.val,
    ?_,?_⟩
  · rw [desk_e,desk_H]
    exact (hx.flight_result s good_zero).2.trans (Reel.H_range f)
  · rw [desk_ht,desk_ht]; exact hx.short_ht s

lemma Traffic.kernel (tr : k.Traffic) (hx : x.Ready) (f : α → β) :
    Kernel (k.desk hx) f (k.desk (hx.residual f)) (hx.rate f) where
  dom := k.dom_of_extension _ _ (hx.residual_ext f)
  carry := (tr.residual hx f).1
  e := by rw [desk_e, desk_e, desk_H]; exact (hx.residual_result f).2
  trivial := by rw [desk_H]; exact hx.residual_trivial f
  vanish := (tr.residual hx f).2
  nonneg := hx.rate_nonneg f
  subgradient d hd t := by
    rw [desk_H, desk_cold, desk_cold,map_add,manifest_exact,add_comm _ (send d f)]
    exact le_sub_iff_add_le'.mp (hx.residual_bound _ f (good_manifest _ _ _) hd)
  budget t d hd a := by
    rw [desk_liquid, desk_liquid, desk_rebate,desk_H]
    simp only [map_add,manifest_exact]
    exact hx.kernel_rebate f (fun _ => good_manifest _ _ _) d hd _ _ a.ok

section Copies
variable (k : Kit C)
variable {n : ℕ}

abbrev replicas (hx : x.Ready) (n : ℕ) : Ctx k.flow :=
  .ofFamily (fun _ : Fin n => (k.desk hx).bundle)

lemma copies_iso (hx : x.Ready) (n : ℕ) :
    (rig (k.replicas hx n) 0).Iso (x.copies n) (.refl _) (.refl _) :=
  rig_zero_iso _

lemma copies_joint (hx : x.Ready) (z : Ctx k.flow) (g : (Fin n → α) × z.Ω → β) :
    ((k.replicas hx n).prod z).ent g = ((x.copies n).prod (rig z 0)).H g := by
  rw [ent_prod]
  exact ((k.copies_iso hx n).prod (.refl _)).H ((hx.copies n).roll.prod (rig_ready z).roll) g

variable {A : Type} [Finite Ω'] [Nonempty Ω'] {y : Reel C Ω' β}
variable (hx : x.Ready) {f : α → A} (hf : Function.Surjective f)
  (hy : y.Ready)
  {T : Config S K ((Fin n → α) × β)} (hT : T.Good)

lemma output_dom :
    (k.desk (hx.output_ready hf hy hT)).ctx.Dom id (k.replicas hx n)
      (Reel.batch n f) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a,rfl⟩; exact Reel.batch_onto hf a
  · intro z B g
    rw [desk_joint,copies_joint]
    exact hx.output_dom hf hy hT (rig_ready z) (fun p => g p.1 p.2)

lemma output_carry (tr : k.Traffic) (i : Fin n) :
    (k.desk hx).Carries f (k.desk (hx.output_ready hf hy hT)) (proj i) := by
  have p : x.Inlet ((x.copies n).prod y) (proj i ∘ Prod.fst) :=
    (Reel.inlet_pi i).trans Reel.inlet_left
  have s := (hx.copies n).prod hy
  exact ((tr.inlet hx s p).comp f).trans
    ((tr.flight s (hy.senders_onto hf) hT).comp (proj i))

end Copies

lemma Traffic.block (tr : k.Traffic) (hx : x.Ready) (f : α → β) (ε : ℝ) (hε : 0 < ε) :
    Nonempty (Block (k.desk hx) f (hx.rate f) ε) := by
  have s : Function.Surjective (Set.rangeFactorization f) := Set.rangeFactorization_surjective
  obtain ⟨n,z,T,hT,hn,h⟩ := hx.factory s ε hε
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨{
    I := Fin n
    y := k.desk (hx.output_ready s z.st.ready hT)
    carry := fun i => (k.output_carry hx s z.st.ready hT tr i).comp Subtype.val
    dom := k.output_dom hx s z.st.ready hT
    e := ?_
    ht := ?_ }⟩
  · rw [desk_e,desk_H,Fintype.card_fin,hx.output_e s z.st.ready hT,Reel.H_range]
  · rw [desk_ht,Fintype.card_fin,← hx.rate_range]
    exact h

theorem Traffic.grading (tr : k.Traffic) : Grading k.setup where
  laws := k.flow_laws
  fresh _ _ _ := k.fresh_desk
  liquid a := ticket_mono a
  merge c := ⟨jointDesk c, tr.merge c⟩
  image d f := tr.image (st d).ready f
  reveal d f := ⟨_,_,tr.kernel (st d).ready f,tr.block (st d).ready f⟩

end Kit

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
