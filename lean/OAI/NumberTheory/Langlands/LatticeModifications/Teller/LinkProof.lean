module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.PierLaw.Pier
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Clearance.Fairway

/-!
# Voyages along both legs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open PIT Wall Supply Emission Lab _root_.Filter

section

variable {I D D' : Type} {M : Machine I} [AddCommGroup D] [Module ℚ D]
  [AddCommGroup D'] [Module ℚ D'] {R : M.Revision}
  {r : Reel M D} {r' : Reel (M.revise R) D'} {s : Station I}
  {x : Qty} {a : D} {a' : D'}

lemma Reel.Reflects.prints (h : r.Reflects r' s x a a')
    (cover : s.TwinCover M R) (n) :
    (r.forge n x a).Prints (R := R) s (r'.forge n x a').allow := by
  filter_upwards [cover] with i c k d A chip v ok
  have e := paste_spark v (c.obj (Housed.deg chip.legal))
  exact ⟨_,e,(h (mesh k) (mesh_pos k) i A _).mpr ⟨chip.legal,v,ok,e⟩⟩

lemma prints_self (p : Forge M) (s : Station I) :
    p.Prints (R := M.R) s p.allow :=
  Eventually.of_forall fun _ _ _ _ _ v ok => ⟨v,.rfl,ok⟩

end

variable [Serre.Available.{0}]

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R R' R'' : Roster} {S : Wall.Shape R} {S' : Wall.Shape R'} {S'' : Wall.Shape R''}
    {x : Years K T} {U : UFrame I} {F G : Face} {m n : T.Records} {p : x.Wide}
    {C : Counter S'' F} {P : Counter S F} {Q : Counter S' G}
    {D : Deposit (m.station U F) (x.wide p m) P}
    {E : Deposit (n.station U G) (x.wide p n) Q}
    {b : x.Buttons} {j : ℕ → ℕ}

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

lemma Shell.Opened.linked [Clearance.Law] [DepositLaw]
    {H : Shell (x.wharf m U F) C} {k} (o : H.Opened k)
    {d} (age : x.Age U b j d F m)
    (e : E.Fits b j)
    {g : Counter.Map C Q} (l : g.Incl)
    {r} (aug : Theme.Records.Augment U F m G n r)
    (welcome : (x.stage U).Includes F m G n →
      Nonempty (Welcome (M := x.machine m) (R := (x.machine n).R)
        H.paint.bill E.paint.bill g.yaw.toAddMonoidHom))
    (ray : (x.stage U).Includes F m G n →
      ∀ w a, C.ledger.live w a →
        Clearance.Ray H.paint E.paint g.yaw.toAddMonoidHom (rate w a)) :
    H.Linked E l e.healthy := by
  intro i
  let := Fintype.ofFinite C.footing.Ray
  let src := o.berth.polished
  let tgt := e.served.polished
  have c := o.berth.bond.healthy
  have rig : Clearance.Rigged H.paint E.paint g.yaw.toAddMonoidHom r (spokes I C) :=
    ⟨src.basic,tgt.basic,src.toSetup,aug,
      ⟨_,_,_,age⟩, e.age.choose_spec.sound, fun v => ray i _ _ (c.open_footing _ v.property)⟩
  exact ⟨r, rig.link src.toStocked tgt.toStocked (welcome i).some
    (spans_spokes C c) _ (fee_route l e.healthy (spokes I C) supports_spokes) i _⟩

variable [PierLaw] [Deposit.BillingLaw] [LoginLaw] [SwitchgearAPI] [DepositLaw] [Clearance.Law]

lemma Angle.links (l : D.Fits b j) (r : E.Fits b j)
    {f : Counter.Map C P} {g : Counter.Map C Q} (a : Angle D E f g) :
    a.Links l r := by
  obtain ⟨_,b⟩ := l.age
  have o := PierLaw.opened (a.honest l) b
  constructor
  · exact l.dim ▸ o.berth
  · have refl : Theme.Records.Augment U F m F m 1 := by
      refine ⟨Finset.Subset.rfl,rfl,.of_forall fun _ => .refl _,one_pos,fun _ _ => ?_⟩
      exact (tendsto_const_nhds (x := (1:ℝ))).congr fun i =>
        (div_self ((m.scale i).unit_pos _).ne').symm
    refine o.linked b l _ refl (fun _ => a.left_welcome o l.served) ?_
    intro i w y live
    obtain ⟨p,_,-,s,k,j,-⟩ := a.axis l r live
    refine ⟨_,_,s,k,?_,prints_self ..⟩
    rw [forward_rate]
    exact j
  · refine o.linked b r _ a.growth.choose_spec (a.right_welcome o r.served) ?_
    intro i w y live
    obtain ⟨p,q,t,s,k,_,j⟩ := a.axis l r live
    refine ⟨_,_,s,k,?_,t.prints i.covers _⟩
    rw [forward_rate]
    exact j

omit [Serre.Available] in
theorem angleLinkLaw : AngleLinkLaw where
  links l r a := Angle.links l r a

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
