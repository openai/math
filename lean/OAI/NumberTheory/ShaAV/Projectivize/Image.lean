module

public import OAI.NumberTheory.ShaAV.Projectivize.Coordinates
public import OAI.NumberTheory.ShaAV.Projectivize.Regular
public import OAI.NumberTheory.ShaAV.Projectivize.PVBridge
import OAI.NumberTheory.ShaAV.PV.Proj

/-!
# From coordinates to projective variety

The image is cut out by homogeneous equations, by the projection
property. It is irreducible by the chart formulas.
-/

@[expose] public section

noncomputable section

namespace SAV.Projectivize.Chart

open Filter Topology MvPolynomial

variable {G : Type} [AddCommGroup G] [TopologicalSpace G]

namespace Coordinates

variable {B : Chart G} (T : Coordinates B)

lemma cone (v : T.I → ℂ) (hv : ∀ x, ¬Cross (T.e x) v) :
    ∃ p : MvPolynomial T.I ℂ, eval v p ≠ 0 ∧
      ∀ x u, Cross (T.e x) u → eval u p = 0 := by
  refine B.projection T.I (fun x => Cross (T.e x)) ?_ v hv
  intro a x hx y hy
  obtain ⟨P, hp, hP⟩ := T.panel (x+a) (-a) (by simpa)
  have hc (u) (hu : u ∈ B.U) :
      Cross (T.e (u+a)) (fun i => eval (B.c u) (P i)) := by
    simpa using hP (u+a) (by simpa)
  have hn : ¬Cross (fun i => eval (B.c x) (P i)) y :=
    fun h => hy ((hc x hx).trans h (by simpa using hp))
  unfold Cross at hn
  push Not at hn
  obtain ⟨i, j, hij⟩ := hn
  refine ⟨rename Sum.inl (P i) * X (Sum.inr j) - rename Sum.inl (P j) * X (Sum.inr i),
    ?_, fun u hu w hw => ?_⟩
  · rw [map_sub, map_mul, map_mul, eval_rename, eval_rename, eval_X, eval_X]
    exact sub_ne_zero.mpr hij
  · rw [map_sub, map_mul, map_mul, eval_rename, eval_rename, eval_X, eval_X]
    exact sub_eq_zero.mpr ((hc u hu).symm.trans hw (T.norm _).ne_zero i j)

lemma cut {v : T.I → ℂ} (hv : PV.Normalized v)
    (h : ∀ d (p : MvPolynomial T.I ℂ), p.IsHomogeneous d →
      (∀ x, eval (T.e x) p = 0) → eval v p = 0) : ∃ x, T.e x = v := by
  by_contra! he
  obtain ⟨p, hp, hz⟩ := T.cone v (fun x hx => he x ((T.norm x).ext hv hx))
  let Y := PV.proj T.I
  let y : Y := ⟨v, hv⟩
  let c (z : Y) := Y.aff z (Y.lead y)
  obtain ⟨d, g, -, hg, hf⟩ := pv_eval (c := c)
    (Y.regAt_aff ((Y.coord_lead y).trans_ne one_ne_zero)) p
  obtain ⟨q, hq, eq⟩ := Y.mem_forms.mp hf
  have e (z : Y) : eval (Y.coord z) q = g z * eval (c z) p :=
    (Y.ev_apply q z).symm.trans (congrFun eq z)
  have van (x) : eval (T.e x) q = 0 := by
    let z : Y := ⟨T.e x, T.norm x⟩
    change eval (Y.coord z) q = 0
    rw [e, hz x, mul_zero]
    exact .of_mul _ (fun _ => div_eq_mul_inv ..)
  have ec : c y = v := by
    funext i
    unfold c
    rw [PV.aff, Y.coord_lead, div_one]
  exact mul_ne_zero hg hp (by rw [← ec, ← e]; exact h d q hq van)

abbrev pv : PV where
  pts := G
  ι := T.I
  coord := T.e
  coord_injective := T.inj
  normalized := T.norm
  cut := T.cut

lemma nhds (x : G) : 𝓝 x ≤ T.pv.nhds x := by
  obtain ⟨a, ha⟩ := B.move x
  obtain ⟨P, hn, hc⟩ := T.panel x a ha
  let v y i := eval (B.c (y+a)) (P i)
  intro s hs
  obtain ⟨d, f, hf, hx, hsub⟩ := T.pv.mem_nhds.mp hs
  obtain ⟨p, hp, rfl⟩ := T.pv.mem_forms.mp hf
  rw [T.pv.ev_apply] at hx
  have h : B.Reg x (fun y => eval (v y) p) :=
    Reg.eval (fun i => Reg.eval (B.reg_translate ha) (P i)) p
  have hv : eval (v x) p ≠ 0 := by
    obtain ⟨c, e⟩ := (hc x ha).symm.exists_smul hn
    change eval (T.e x) p ≠ 0 at hx
    rw [e, hp.eval_smul] at hx
    exact right_ne_zero_of_mul hx
  filter_upwards [h.eventually_ne hv,
    (B.continuous_translate a).continuousAt (B.isOpen.mem_nhds ha)] with y hy ha
  obtain ⟨c, e : v y = _⟩ := (hc y ha).exists_smul (T.norm y).ne_zero
  rw [e, hp.eval_smul] at hy
  apply hsub
  rw [Function.mem_support, T.pv.ev_apply]
  exact right_ne_zero_of_mul hy

lemma continuous : @Continuous G T.pv _ T.pv.top id :=
  (@continuous_iff_continuousAt G T.pv _ T.pv.top id).mpr fun x => tendsto_id'.mpr (T.nhds x)

lemma irred : T.pv.Irred := by
  exact @Function.Surjective.irreducibleSpace G T.pv _ T.pv.top id T.continuous
    Function.surjective_id B.irred

lemma generic (x : G) : B.generic ≤ T.pv.nhds x :=
  (B.generic_le x).trans (T.nhds x)

end Coordinates

end SAV.Projectivize.Chart
