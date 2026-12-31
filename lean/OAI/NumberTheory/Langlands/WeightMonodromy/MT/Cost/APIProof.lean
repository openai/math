module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Decouple
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Cost.Lift
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Solo
public import OAI.NumberTheory.Langlands.EN.Em.Lattice

/-!
# Proof of the price rules
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Set

variable {G : Geo finiteKit} {B : Bank} {A : AL} {X Y : L} {b c : Board}

open _root_.Filter

namespace Cost

variable [B.OK] [FiniteAPI B.geo] [TapAPI B]

private lemma solo [EmCore B.geo] [TransportAPI B]
    {δ : ℝ} (hd : 0 ≤ δ) (a : Solo)
    {r : Em B.geo a.A} (hr : Em.c B.geo a.A 0 ≤ r) {c : ℝ}
    (h : ∀ᶠ H in atTop,
       ∃ v, r ≤ v ∧ B.screen a.A a.sᶜ H ≤ v ∧
         (∀ w, r ≤ w → B.screen a.A a.sᶜ H ≤ w → v ≤ w) ∧
         cap δ v - cap δ (B.screen a.A a.sᶜ H) = c) :
    price δ (fun m : Model B => m.Read r a.eval) = c := by
  have su := Supported.singleton (test r a.eval) a.support
  have use : UsesCtx {a.i} (fun m : Model B => m.Read r a.eval) := .read a.uses
  have act (x : State B.geo a.A.lab) :
      Actual x a.tape.draw {test r a.eval} ↔ Sees r x id := by
    simp only [Actual,mem_singleton_iff, forall_eq]
    change Sees r x (a.eval ∘ a.tape.draw) ↔ _
    erw [a.tape_comp]
    rfl
  apply le_antisymm
  · obtain ⟨H,hh,v,rv,sv,_,vc⟩ := ((eventually_ge_atTop 0).and h).exists
    have b := bound hd a.tape su (fun _ => allTests_singleton.mp)
      ((a.ready_iff hh v.state).mpr ((Sees.self v).mono sv))
      ((act _).mpr ((Sees.self v).mono rv))
    rw [a.base_eq] at b
    exact b.trans_eq vc
  · refine le_of_forall_pos_le_add fun ε he => ?_
    have app := approx hd a.tape su use (fun _ => allTests_singleton.mpr) he
    obtain ⟨H,⟨v,rv,_,least,vc⟩,x,hx,ax,cx⟩ := (h.and app).exists
    have xs : Sees (r ⊔ B.screen a.A a.sᶜ H) x id :=
      Em.emit_sup.mpr ⟨(act _).mp ax, (a.ready_iff hx.nonneg x).mp hx⟩
    have xv := xs.mono (least _ le_sup_left le_sup_right)
    rw [a.base_eq] at cx
    rw [← vc]
    exact (sub_le_sub (fresh_le xv (hr.trans rv) hd) le_rfl).trans cx

variable [ShadeJoinAPI B] [CostBridge B.geo]

theorem transport : TransportAPI B where
  lift := lift
  retract := retract

attribute [local instance] transport

theorem api [EmCore B.geo] : PriceAPI B where
  near := Export.near
  bound hd _ T _ su _ h := bound hd T su h
  approx hd _ T _ su _ _ hc := approx hd T su hc
  nonneg := nonneg
  mono hd _ _ _ hc h := mono hd hc h
  top := top
  promote hd _ _ _ hc _ _ _ hu hr _ _ hf e h := promote_price hd hc hu hr hf e h
  indep hd _ _ _ _ hc he := indep hd hc he
  decouple hd _ _ _ _ _ _ hc hl he := decouple hd hc hl he
  fresh {_δ} hd {A} i {s} hs := solo hd ⟨i,s,hs,A⟩

end Cost
end OAI.NumberTheory.Langlands.WeightMonodromy.MT
