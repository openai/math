module
public import OAI.Yamabe.Winding.PathLift
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Contractible

namespace OAI

namespace Yamabe.Clutching.TorusLift

open Winding Topology
open scoped unitInterval

private abbrev T := UnitAddCircle
private def q (p : ℝ × ℝ) : T × T := (p.1,p.2)

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {p : G →* H} (hp : CoveringHom p)

private lemma qq : IsQuotientMap q := by
  have h : IsOpenQuotientMap (fun x : ℝ => (x : T)) := QuotientAddGroup.isOpenQuotientMap_mk
  exact (h.prodMap h).isQuotientMap

omit [Group G] [IsTopologicalGroup G] in
private lemma descend {g : ℝ × ℝ → G} (cg : Continuous g)
    (a : Function.Periodic g (1,0)) (b : Function.Periodic g (0,1)) :
    ∃ k : T × T → G, Continuous k ∧ ∀ x, k (q x) = g x := by
  choose r hr using qq.surjective
  have const {x y} (h : q x = q y) : g x = g y := by
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    obtain ⟨m,hm⟩ := QuotientAddGroup.eq.mp h₁
    obtain ⟨n,hn⟩ := QuotientAddGroup.eq.mp h₂
    have : x + m • (1,0) + n • (0,1) = y := by
      change m • (1 : ℝ) = -x.1 + y.1 at hm
      change n • (1 : ℝ) = -x.2 + y.2 at hn
      apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_zero, add_zero, hm, hn] <;> abel
    rw [← this, b.zsmul, a.zsmul]
  have eq (x) : (g ∘ r) (q x) = g x := const (hr _)
  refine ⟨g ∘ r, qq.continuous_iff.mpr ?_, eq⟩
  rwa [show (g ∘ r) ∘ q = g from funext eq]

include hp

omit [IsTopologicalGroup H] in
public theorem lift {f : UnitAddCircle × UnitAddCircle → H} (cf : Continuous f)
    (a : liftedEndpoint p (fun t => f ((t : ℝ), 0)) = 1)
    (b : liftedEndpoint p (fun t => f (0, (t : ℝ))) = 1) :
    ∃ g : UnitAddCircle × UnitAddCircle → G, Continuous g ∧ ∀ t, p (g t) = f t := by
  obtain ⟨g,cg,eq⟩ := hp.exists_lift (cf.comp qq.continuous)
  simp only [Function.comp_apply] at eq
  have per (v) (hv : ∀ x, q (x + v) = q x)
      (h : liftedEndpoint p (fun t => f (q ((t : ℝ) • v))) = 1) :
      Function.Periodic g v := by
    have c : Continuous (fun t : I => g ((t : ℝ) • v)) :=
      cg.comp (continuous_subtype_val.smul continuous_const)
    rw [hp.wind_of_lift c (fun t => eq _)] at h
    have e : g (0 + v) = g 0 := by simpa using (inv_mul_eq_one.mp h).symm
    have c' : Continuous (fun x => g (x + v)) := cg.comp (continuous_id'.add continuous_const)
    exact congrFun (hp.unique c' cg (by simp [eq, hv]) 0 e)
  obtain ⟨k,ck,hk⟩ := descend cg
    (per _ (by simp [q]) (by simpa [q] using a))
    (per _ (by simp [q]) (by simpa [q] using b))
  refine ⟨k,ck,fun t => ?_⟩
  obtain ⟨x,rfl⟩ := qq.surjective t
  rw [hk]
  exact eq x

private lemma null_loop {X : Type*} [TopologicalSpace X] {f : X → H}
    (hn : ∃ h : I × X → H, Continuous h ∧ (∀ x, h (0,x) = f x) ∧ ∀ x, h (1,x) = 1)
    {γ : I → X} (c : Continuous γ) (e : γ 0 = γ 1) :
    liftedEndpoint p (fun t => f (γ t)) = 1 := by
  obtain ⟨h,ch,h0,h1⟩ := hn
  have u := hp.const_wind (γ := fun s t => h (s,γ t))
    (ch.comp (continuous_fst.prodMk (c.comp continuous_snd))) (by simp [e]) 0 1
  simpa only [h0,h1,hp.wind_const] using u

public theorem null_iff
    (null : ∀ g : UnitAddCircle × UnitAddCircle → G, Continuous g →
      ∃ h : I × (UnitAddCircle × UnitAddCircle) → G, Continuous h ∧
        (∀ x, h (0,x) = g x) ∧ ∀ x, h (1,x) = 1)
    {f : UnitAddCircle × UnitAddCircle → H} (cf : Continuous f) :
    (∃ h : I × (UnitAddCircle × UnitAddCircle) → H, Continuous h ∧
      (∀ x, h (0,x) = f x) ∧ ∀ x, h (1,x) = 1) ↔
    liftedEndpoint p (fun t => f ((t : ℝ), 0)) = 1 ∧ liftedEndpoint p (fun t => f (0, (t : ℝ))) = 1 := by
  constructor
  · intro hn
    have c : Continuous (fun t : I => ((t : ℝ) : UnitAddCircle)) :=
      (AddCircle.continuous_mk' _).comp continuous_subtype_val
    exact ⟨null_loop hp hn (c.prodMk continuous_const) (by simp; symm; apply AddCircle.coe_period),
      null_loop hp hn (continuous_const.prodMk c) (by simp; symm; apply AddCircle.coe_period)⟩
  · rintro ⟨a,b⟩
    obtain ⟨g,cg,eq⟩ := lift hp cf a b
    obtain ⟨h,ch,h0,h1⟩ := null g cg
    exact ⟨p ∘ h, hp.covering.continuous.comp ch, by simp [h0,eq], by simp [h1]⟩

end Yamabe.Clutching.TorusLift

end OAI
