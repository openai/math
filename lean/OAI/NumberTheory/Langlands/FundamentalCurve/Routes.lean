module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Rides
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
import OAI.NumberTheory.Langlands.ScalarQuotient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness

/-! Carriages to Lie and fixed systems. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections WireSys TimeGroup WireClass

variable [HaveSpectrum] [TowerCompletionAPI] [LevelCoverAPI]
    {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    {W : WireClass B.R}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [IsCompactLie G]
    {m : PrimeMotion B.P G} (hm : m.IsLevel)
    {f : T.Z →ₜ* TimeGroup G} (hf : T.Proj m f)

include hm hf

local notation "down" => Sub.restrictSpec m.D.sub T.D.sub

omit [TowerCompletionAPI] [LevelCoverAPI] in
theorem fiber_down (J : Subgroup G) (x y) :
    (∃ g ∈ J, m.D.actPoint (1,g) (down x) = down y) ↔
      ∃ u ∈ J.comap (compactPart f), T.D.actPoint (1,u) x = y := by
  have q := hf.quotientPoints hm
  constructor
  · rintro ⟨g,hg,e⟩
    obtain ⟨z,hz : f _ = _⟩ := q.surjective (1,g)
    obtain ⟨w,hw : f _ = _,k⟩ := q.fiber (x := T.D.actPoint z x)
      ((q.equivariant x z).trans (show m.D.actPoint (f z) (down x) = down y by rwa [hz]))
    have s : f (w*z) = (1,g) := by rw [map_mul,hz,hw,one_mul]
    have b : (1,(w*z).2) = w*z := Prod.ext (by
      change 1 = (w*z).1
      rw [← hf.timePreserving.fst,s]) rfl
    refine ⟨(w*z).2, ?_, by rwa [b,T.D.actPoint_mul]⟩
    change (f (1,(w*z).2)).2 ∈ J
    rw [b,s]
    exact hg
  · rintro ⟨u,hu,rfl⟩
    have a : (1, compactPart f u) = f (1,u) :=
      Prod.ext (hf.timePreserving.fst (1,u)).symm rfl
    exact ⟨compactPart f u,hu,by rw [a]; exact (q.equivariant x _).symm⟩

theorem route {U : B.R.wires.Sub}
    (hw : Boards W m) (J : Subgroup G)
    (q : m.Spec → W.spec U)
    (fix : T.D.fiber.fix (J.comap (compactPart f) : Subgroup T.K) = U)
    (commutes : ∀ x, q (m.D.restrictSpec x) =
      x.restrict (W.horiz U false).realize.toMap)
    (cont : Continuous q) (surj : Function.Surjective q)
    (fib : ∀ x y, q x = q y ↔ ∃ g ∈ J, m.D.actPoint (1,g) x = y) :
    Rides T W U (J.comap (compactPart f)) := by
  have d := hf.quotientPoints hm
  subst U
  refine ⟨{
    sub := T.D.fiber.fix_le _
    q := fun x => q (down x)
    commute := fun x => (congrArg q (HaveRestricts.realize d.toRestricts.le x)).trans (commutes x)
    cont := cont.comp (Sub.continuous_restrictSpec ..)
    surj := surj.comp d.onto
    H := _
    fiber := fun x y => (fib ..).trans (fiber_down hm hf J x y)
    fixed := fun {_} hg {_} _ hp => (T.D.fiber.mem_fix.mp hp).2 _ hg
  },rfl,rfl,?_,?_⟩
  · rw [← T.quotient_scalar.fix_fiber]
    intro X p hp
    obtain ⟨m,a⟩ := T.D.fiber.mem_fix.mp hp
    exact T.D.fiber.mem_fix.mpr ⟨m, fun g _ => a g trivial⟩
  · obtain ⟨t,_,ht,p,e⟩ := hw
    exact ⟨t,p.tape,ht,e⟩

public theorem routes [TransitionAPI] [StructureAPI] :
    HasRoutes T m (compactPart f) := by
  have d := (hf.quotient hm).fiber hf.timePreserving
  constructor
  · obtain ⟨t,l,ht,p⟩ := hm.exists_witness
    exact ⟨t,l,ht,p,fun _ => p.tape.neutral⟩
  · intro W hw
    obtain ⟨t,l,ht,p,e⟩ := hw
    obtain ⟨c⟩ := ((StructureAPI.lie hm ht p).2.2 W e).compare
    refine route hm hf ⟨t,l,ht,p,e⟩ ⊥ c.e d.fix_ker c.commutes c.e.continuous
      c.e.surjective ?_
    intro x y
    rw [c.e.injective.eq_iff]
    simp [show ((1,1) : TimeGroup G) = 1 from rfl]
  · intro _ W hw J
    obtain ⟨D,h⟩ := StructureAPI.fixed hm J
    rw [← h.sys]
    obtain ⟨t,l,ht,p,e⟩ := hw
    obtain ⟨c⟩ := (h.restricted ht p W e).compare
    have le : D.sub ≤ m.D.sub := by rw [h.sys]; exact m.D.fiber.fix_le _
    exact route hm hf ⟨t,l,ht,p,e⟩ J (fun x => c.e (D.sub.restrictSpec _ x))
      ((d.fix_preimage J J.one_mem).trans h.sys.symm)
      (fun x => (congrArg c.e (HaveRestricts.realize le x)).trans (c.commutes x))
      (c.e.continuous.comp (Sub.continuous_restrictSpec ..)) (c.e.surjective.comp h.surj)
      (fun x y => c.e.injective.eq_iff.trans (h.fibers x y))

end OAI.NumberTheory.Langlands.FundamentalCurve
