module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.PulseFrame

/-! # Clearing poles on a theta chart -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Pulse

open AlgebraicGeometry CategoryTheory Filter Topology
open Exponential.Siegel Theta AGp Matrix Groups Module
open scoped Matrix.Norms.Elementwise

variable {g : ℕ} {P : Power g} {τ : Mat g}


open PSpace


open TopologicalSpace in
/-- Clear a raw section by a high power on a qcqs open. -/
lemma clear {X : Scheme.{0}} [NoetherianSpace X] {U : X.Opens} {d z : X.Raw}
    (hd : X.RegOn U d)
    (hz : ∀ x ∈ U, IsUnit (d x) → X.RegAt x z) :
    ∃ (n : ℕ) (w : X.Raw), X.RegOn U w ∧
      ∀ p : X.pt ℂ, p.support ∈ U → p.eval d ^ n * p.eval z = p.eval w := by
  let V := X.basicOpen hd.sectionOf
  have hv (x : X) (hx : x ∈ U) : x ∈ V ↔ IsUnit (d x) := by
    rw [← hd.germOs_sectionOf _ hx]
    exact X.mem_basicOpen _ _ hx
  have hz' : X.RegOn V z := fun x hx =>
    have hu := X.basicOpen_le _ hx
    hz x hu ((hv x hu).mp hx)
  obtain ⟨n,s,h⟩ := exists_eq_pow_mul_of_isCompact_of_isQuasiSeparated X U
    (NoetherianSpace.isCompact _) (by unfold IsQuasiSeparated; intros; apply NoetherianSpace.isCompact)
    hd.sectionOf hz'.sectionOf
  refine ⟨n+1,d * X.rawOf U s,hd.mul (X.regOn_rawOf _ _),fun p hp => ?_⟩
  rw [pow_succ',mul_assoc,map_mul]
  by_cases e : p.eval d = 0
  · rw [e,zero_mul,zero_mul]
  rw [p.eval_def] at e
  have hvp := (hv _ hp).mpr ((isUnit_map_iff ..).mp (Ne.isUnit e))
  congr 1
  rw [p.eval_def,p.eval_def,p.eval_def,X.rawOf_apply _ hp,
      ← map_pow,← map_mul,
      ← X.germOs_res (homOfLE (X.basicOpen_le _)) _ hvp]
  let i := homOfLE (X.basicOpen_le hd.sectionOf)
  change X.presheaf.map i.op s =
    X.presheaf.map i.op hd.sectionOf ^ n * hz'.sectionOf at h
  rw [h,map_mul (X.germOs ..),map_pow,X.germOs_res,hd.germOs_sectionOf,hz'.germOs_sectionOf]

namespace Pack

variable (t : Pack P τ)

abbrev area (a : P.K) := t.projMap ⁻¹ᵁ chart a

def raw (a b : P.K) := t.projMap.rawMap ((PSpace P.K).rawOf _ (PSpace.ratio a b))

lemma reg (a b : P.K) : t.total.alg.X.RegOn (t.area a) (t.raw a b) :=
  fun _ hx => ((PSpace P.K).regOn_rawOf _ _ _ hx).map _

lemma unit (a b : P.K) {x} (h : x ∈ t.area a) :
    IsUnit (t.raw a b x) ↔ x ∈ t.area b := by
  rw [raw,Scheme.Hom.rawMap_apply,isUnit_map_iff,(PSpace P.K).rawOf_apply _ h]
  exact isUnit_germ_ratio ..

variable [ExpTheory]

lemma inChart {a : P.K} {v} (h : F τ a v ≠ 0) :
    InChart (t.projMap.pt (t.pt v).val) a :=
  (t.rep v).inChart_iff.mpr h.isUnit

lemma mem {a : P.K} {v} (h : F τ a v ≠ 0) :
    (t.pt v).val.support ∈ t.area a := by
  simpa only [Scheme.pt.support_pt] using! inChart_iff.mp (t.inChart h)

lemma raw_eq {a : P.K} {v} (h : F τ a v ≠ 0) (b : P.K) :
    F τ a v * t.eval (t.raw a b) v = F τ b v := by
  rw [eval,raw,← Scheme.pt.eval_pt,← (t.inChart h).normVec_eq_eval]
  exact (t.rep v).mul_normVec (t.inChart h) b

lemma compF (k) {a : P.K} (h : F τ a 0 ≠ 0) (b : P.K) :
    Compatible (t.dir k) (fun v => F τ b v / F τ a v) := by
  refine (t.compatible_eval k _ (t.reg a b _ (t.mem h))).congr ?_
  filter_upwards [(entire_F t.r.good _ _).continuousAt.eventually_ne h] with v hv
  exact (eq_div_iff hv).mpr ((mul_comm ..).trans (t.raw_eq hv b))

lemma poles_eval {b : P.K} {z : t.total.alg.X.Raw}
    (h : t.total.alg.X.RegOn (t.area b) z) : Poles (F τ b) (t.eval z) := by
  have : AlgebraicGeometry.IsNoetherian t.total.alg.X :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian t.total.alg.π
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace t.total.alg.π }
  have aux (a : P.K) : ∀ᶠ n : ℕ in atTop, ∀ v, F τ a v ≠ 0 →
      AnalyticAt ℂ (fun u => F τ b u ^ n * t.eval z u) v := by
    obtain ⟨m,w,r,e⟩ := clear (t.reg a b) (fun x hx hu => h x ((t.unit a b hx).mp hu))
    filter_upwards [eventually_ge_atTop m] with n hm v hv
    refine (((entire_F t.r.good b v).fun_pow (n-m)).fun_mul
      (((entire_F t.r.good a v).fun_pow m).fun_mul
        (t.analyticAt_eval w (r _ (t.mem hv))))).congr ?_
    filter_upwards [(entire_F t.r.good _ _).continuousAt.eventually_ne hv] with u hu
    rw [eval,← e _ (t.mem hu)]
    unfold eval
    rw [← mul_assoc (_ ^ m), ← mul_pow,← eval,t.raw_eq hu b,
        ← mul_assoc, ← pow_add,Nat.sub_add_cancel hm]
  filter_upwards [eventually_all.mpr aux] with n hn v
  obtain ⟨a,ha⟩ := (t.rep v).unimod.exists_isUnit
  exact hn a v ha.ne_zero

end Pack
end OAI.NumberTheory.Transcendence.MixedTate.Jets.Pulse
