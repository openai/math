module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.SparseGrade
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Stake
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sparse
import OAI.NumberTheory.Langlands.Portrait.PortraitFace
import OAI.NumberTheory.Langlands.VelocityTensor
import OAI.NumberTheory.Langlands.Length.WindowRank
import OAI.CategoryTheory.Langlands.ReductionTail
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Sb.SbPair
import OAI.NumberTheory.Langlands.Tits.TitsTangent
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Applying negative separation in residue

Use the sparse estimate at the residue of the sensor's basepoint. Through a
scratch extension by the probe's scratch base (also has a portrait), all
residue calculations lift; in particular the pruning cuts are velocity
cuts, and their residue reductions lift exactly to log cuts there too, by
the tensor formula for faces. Finally compare windows by monotonicity of
scaled rank, lifting the *joint* display of cuts by a single morphism.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open _root_.Filter Topology EN

attribute [local instance] BT.Flat.cat

variable [GenericKit.{0}] [ResidueKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

section Window

variable {A : FB C} {ι : Type}

omit [GenericKit] [ResidueKit] in
private theorem desc_range {X Y : Ac} [Abel Y] (F : AF X Y)
    {A B D : X} (f : Mor B A) (g : Mor D A) :
    (F.map (bip.desc f g)).range = (F.map f).range ⊔ (F.map g).range := by
  rw [← (F.bipIso _ _).inv_epic.range_seq, F.bipIso_desc, bip.range_desc]

private theorem win_sup (x : ι → Sb (gen C A)) (s : Finset ι) (d : ℝ) (hd : 0 ≤ d) :
    d * rk (s.sup fun i => (Portrait.base A).face (x i)) ≤
    rk (s.sup fun i => genRed d (x i)) := by
  classical
  have aux : ∃ B, ∃ f : Mor B A,
      ((res C).map f).range = s.sup (fun i => (Portrait.base A).face (x i)) ∧
      ((win d).map f).range = s.sup (fun i => genRed d (x i)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨A, 0, by simp, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨B,f,hf,kf⟩ := ih
      obtain ⟨D,g,hg,ge,gf⟩ := (Portrait.base A).face_spec (x i)
      have ge' : ((gen C).map g).range = x i := by
        change ((gen C).map g ≫ₐ aid _).range = _ at ge
        simpa using ge
      refine ⟨_, bip.desc g f, ?_, ?_⟩
      · rw [Finset.sup_insert, ← hf, gf]
        exact desc_range (res C).toAF _ _
      · rw [Finset.sup_insert, ← kf, ← ge', genRed_range hg]
        exact desc_range _ _ _
  obtain ⟨B,f,h,k⟩ := aux
  rcases eq_or_lt_of_le hd with e | pos
  · rw [← e, zero_mul]
    exact rk_nonneg _
  rw [← h, ← k, ← le_div_iff₀' pos]
  refine le_of_tendsto (rk_res f) ?_
  filter_upwards [Ioc_mem_nhdsGT pos] with t ht
  exact (len C).mono_wr f ht.2

end Window

variable [VelocityKit.{0}] {K : LabelKit}
  {R : KitRep K (FB C)} {G : Geo K} {V : Vocal R G}
  [BT.AptAPI.{0}] {A : Lab K}

open LForm.Cell

private theorem stretch (q : Studio V)
    {B : Lab K} {X Z : FB C}
    {o : State G A} {b : State G B}
    (a : Portrait (V.draw o) X) (c : Portrait (V.draw (o ⊗ₑ b)) Z) :
    ∃ e : BoundedLatticeHom (Sb (res C X)) (Sb (res C Z)),
      (∀ u, rk (e u) = rk u) ∧
      ∀ (ξ : Tits (State G A)) t,
        e ((a.resid.log (V.draw (ξ.ray o 1))).ge t) =
          (c.resid.log (V.draw (ξ.ray o 1 ⊗ₑ b))).ge t := by
  obtain ⟨Y, ⟨d⟩⟩ := q.portray b
  let h := a.tensor d
  let k := R.fiber.tensIso A B
  let l := (res C).mul X Y
  have base (x : State G A) :
      CForm.reframe k (tensor (V.draw x) (V.draw b)).val = (V.draw (x ⊗ₑ b)).val :=
    (q.good.tens x b).symm
  let g := (res C).iso (h.bridge c k (base o))
  let P := Sb.pair (res C X) (res C Y)
  refine ⟨.comp (l.sub.trans g.sub : BoundedLatticeHom _ _) P.left, ?_, ?_⟩
  · intro u
    change rk (g.hom.push (l.hom.push (P.left u))) = _
    refine ((len _).sb_push_monic g.hom_monic _).trans
      (((len _).sb_push_monic l.hom_monic _).trans ?_)
    change rk (P.left u) = _
    rw [P.rk_left, Sb.rk_top, len_res, ← len_gen, (len _).iso d.iso, q.good.length, mul_one]
  · intro ξ t
    let F := V.score ξ
    let M := (R.base A).tensor (R.base B)
    let H := FG.leftFlag F (R.fiber.wire B)
    have hor :
        (M.velocity H).ray (tensor (V.draw o) (V.draw b)) 1 =
        tensor (V.draw (ξ.ray o 1)) (V.draw b) := by
      apply EBT.Cell.ext
      rw [LForm.velocity_ray_one_val, val_tensor, val_tensor, CForm.advance_leftFlag,
        ← LForm.velocity_ray_one_val, q.good.ray]
    have top : d.face ⊤ = ⊤ := by
      refine eq_of_le_of_rk_ge le_top ?_
      rw [d.rk_face, Sb.rk_top, Sb.rk_top, len_res, ← len_gen, (len _).iso d.iso]
    rw [← h.ge_bridge c k (base o) (base (ξ.ray o 1)), ← hor, h.ge_velocity,
      FG.ge_leftFlag, ← Sb.tensor_top, a.face_tensor d, top, Sb.tensor_top,
      ← q.good.ray ξ o 1, a.ge_velocity]
    rfl

variable [TangentAPI.{0, 0}]

private noncomputable abbrev log {X : FB C} {o : State G A}
    (a : Portrait (V.draw o) X) (x : State G A) := a.resid.log (V.draw x)

private theorem pair (q : Studio V) {X : FB C} (a : Portrait (V.draw (0 : State G A)) X)
    (i j : Echo G A) :
    ∃ c, GaussianPair ((log a (i.point 1)).pairLaw (log a (j.point 1))) i.variance j.variance c ∧
      Tendsto (fun t => dist (i.point t) (j.point t)^2 / t^2) (𝓝[>] 0)
        (𝓝 (i.variance + j.variance - 2*c)) := by
  have e := q.good.pair_portrait a (i.point 1) (j.point 1)
  rw [dist_comm 0 _, ← i.variance_eq, dist_comm 0 _, ← j.variance_eq] at e
  refine ⟨_, e, ?_⟩
  let f := (R.base A).velocity (V.score i.dir)
  let g := (R.base A).velocity (V.score j.dir)
  have t := a.resid.good.tpair f g
  rw [q.good.ray, q.good.ray, i.dir_ray zero_le_one, j.dir_ray zero_le_one] at t
  rw [t, ← i.speed, ← j.speed, ← q.good.velocity_speed, ← q.good.velocity_speed j.dir,
    ← Tits.tangent_dist_sq]
  refine ((Tits.tendsto_tangent_dist ..).pow 2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [q.good.ray, q.good.ray, i.dir_ray hx.le, j.dir_ray hx.le,
    (q.good.isometry _).dist_eq, div_pow]

omit [VelocityKit] in
private theorem pulse (q : Studio V) (z : Thorn G A) {Y : FB C}
    (b : Portrait (V.draw ((0 : State G A) ⊗ₑ z.base)) Y) (i : Echo G A) :
    ∃ c, GaussianPair ((log b (i.point 1 ⊗ₑ z.base)).pairLaw (log b z.test))
      i.variance (z.energy 0) c ∧
      Tendsto (fun t => z.pulse 0 (i.point t) / t) (𝓝[>] 0) (𝓝 c) := by
  have e := q.good.pair_portrait b (i.point 1 ⊗ₑ z.base) z.test
  rw [dist_tens_tens_right, dist_comm 0 _, ← i.variance_eq] at e
  refine ⟨_, e, ?_⟩
  have h := b.resid.good.first_variation (V.draw (i.point 1 ⊗ₑ z.base)) (V.draw z.test)
  have h' := ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const i.variance).sub h
  have h'' := h'.div_const 2
  simp only [zero_mul, zero_sub, neg_mul, neg_neg,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h''
  refine h''.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ⟨ht, ht'⟩
  have d : dist 0 (i.point t)^2 = t^2 * i.variance := by
    simpa [i.start] using i.ray le_rfl ht.le
  rw [← q.good.draw_interp, (q.good.isometry _).dist_eq, (q.good.isometry _).dist_eq,
    interp_tens, interp_self, ← i.dir_ray zero_le_one, Tits.interp_one_ray _ _ ht.le ht',
    i.dir_ray ht.le, Thorn.pulse, d]
  simp only [id, Thorn.energy]
  field_simp
  ring

private theorem sparseResidue (q : Studio V) (m : Micro) (n : Net G A) {E k : ℝ}
    (hk : 0 ≤ k) (en : ∀ i, (n.ray i).energy m = E)
    (low : ∀ i, n.loss i ≤ k)
    (neg : Negative (workerClock m) E k 0 (fun i => (n.ray i).point)) :
    let x i := (V.score (n.ray i).dir).ge (E - n.loss i)
    let y i := (Portrait.base (R.wire A)).face (x i)
    (∑ i, rk (y i)) - rk (Finset.univ.sup y) ≤
      (Fintype.card n.Idx : ℝ)^2 * Real.exp (-workerClock m * (E/2+k)) := by
  intro x y
  let a : Portrait (V.draw (0 : State G A)) (R.wire A) :=
    ⟨.refl _, by rw [q.good.cold]; rfl⟩
  rw [← Finset.card_univ]
  refine neg.sparse (workerClock_pos m).le hk
    (fun i => (log a ((n.ray i).point 1)).toScore) (fun i => (n.ray i).variance)
    (fun i => (en i).le.trans (le_add_of_nonneg_right hk))
    (fun i j => pair q a _ _) ?_ y ?_ _
  · intro z
    obtain ⟨Y, ⟨b⟩⟩ := q.portray ((0 : State G A) ⊗ₑ z.base)
    obtain ⟨e, rk, h⟩ := stretch q a b
    refine ⟨_, _, _, inferInstance, e, rk, (log b z.test).toScore, fun i => ?_⟩
    obtain ⟨c, hc, hc'⟩ := pulse q z b (n.ray i)
    refine ⟨_, c, fun t => ?_, hc, hc'⟩
    rw [← (n.ray i).dir_ray zero_le_one]
    exact h _ _
  · intro i
    have eq := a.ge_velocity (V.score (n.ray i).dir) (E - n.loss i)
    rw [q.good.ray, RayBeam.dir_ray _ zero_le_one] at eq
    have eqf : ∀ (z : R.space A) (hz : z = 0)
        (b : Portrait z (R.wire A)), b.iso = .refl _ → y i = b.face (x i) := by
      rintro _ rfl b hb
      rw [show b = Portrait.base _ from Portrait.ext hb]
    rw [eqf _ (q.good.cold A) a rfl]
    exact eq.ge.trans (Score.ge_antitone _ (sub_le_sub_left (low i) _))

public theorem sparseGrade (q : Studio V)
    {r : RateAtlas K} {p : Nat.Primes} {choir : Choir r G p} {tuner : Tuner} :
    SparseGrade (V.vox choir tuner) := by
  intro L m n E H a hH ha en sp
  obtain ⟨k, hk, low, neg⟩ := sp
  let x i := pruning (V.vox choir tuner) (n.ray i) E (n.loss i)
  have h := mul_le_mul_of_nonneg_left (sparseResidue q m n (ha.trans hk) en low neg) hH
  refine le_trans ?_ (h.trans ?_)
  · rw [mul_sub]
    apply sub_le_sub _ (win_sup x _ _ hH)
    apply le_of_eq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rk_genRed, max_eq_left hH, Portrait.rk_face]
    rfl
  · refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)) hH
    exact mul_le_mul_of_nonpos_left (by gcongr) (neg_nonpos.mpr (workerClock_pos m).le)

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
