module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Touchstone
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hummed.HumNear
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage.Well
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStageExist

/-! # Finding centers -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
    {I : Type} {U : UFrame I} (T : TwoStage F U)

open UFrame Filter
open scoped Ultra
open MulOpposite _root_.Topology

variable {i : Fin d}

attribute [local instance] perfAO


private lemma slack_twin {t} (ht : N.Level i.val t) (F : FieldOver R.toGround)
    (p q : Face H) :
    ∀ᶠ s in 𝓝 (1 : ℝ), ∀ {a : p.A ⟶ F.ring} {b},
      p.sight a i = s →
      (∀ j, j < i → p.sight a j ≤ Real.exp (-t j) * p.sight a i) →
      p.Twin q N a b F.lustre.shade →
      ∀ j, j < i → q.sight b j ≤ Real.exp (-t j) * q.sight b i := by
  have log : Tendsto (fun x => -Real.log x) (𝓝 1) (𝓝 0) := by
    simpa using! ((Real.continuousAt_log one_ne_zero).neg.tendsto)
  filter_upwards [log.eventually (eventually_nhdsWithin_iff.mp (ht.step i.isLt 1)),
    lt_mem_nhds zero_lt_one] with s h pos a b e sl tw
  let v := Cone.step i.val t 1 (-Real.log s)
  have g j (hj : j ≤ i) : Real.exp (-v j) = Real.exp (-t j) * p.sight a i := by
    rw [e]
    rcases hj.lt_or_eq with l|rfl
    · simp [v,Cone.step,Fin.lt_def.mp l,mul_comm,Real.exp_add,Real.exp_log pos]
    simp [v,Cone.step,mul_comm,Real.exp_add,Real.exp_log pos]
  have f : Real.exp (-v i) = p.sight a i := by
    rw [g i le_rfl,ht.zero le_rfl,neg_zero,Real.exp_zero,one_mul]
  obtain ⟨m,mi,hv⟩ : ∃ m, i.val ≤ m ∧ N.Level m v := by
    rcases (show s ≤ 1 from e ▸ F.lustre.le_one _).lt_or_eq with l|rfl
    · exact ⟨_,Nat.le_succ _,h (neg_pos.mpr (Real.log_neg pos l))⟩
    exact ⟨_,le_rfl,by rwa [show v = t from funext (by simp [v,Cone.step])]⟩

  have pa (j) : p.sight a j ≤ Real.exp (-v j) := by
    rcases lt_trichotomy j i with l|rfl|l
    · rw [g j l.le]; exact sl j l
    · exact f.ge
    have e := Fin.lt_def.mp l
    simp [v,Cone.step,e.not_gt,e.ne',ht.zero e.le]; exact F.lustre.le_one _
  have qb : q.sight b i = Real.exp (-v i) :=
    tw.choose_spec.1.exact_val hv i mi pa f.symm
  intro j l
  rw [qb,f,← g j l.le]
  exact tw.pass hv pa j

private lemma crown {δ} (pos : 0 < δ) {c : Alto B i}
    (a : I → (c.a.A ⟶ F.ring)) (l : I → (c.K.Reg c.L ⟶ F.ring))
    (inj : Function.Injective (T.stub l)) (e : T.stub a = c.g ≫ T.stub l)
    (x : I → Touch ct c δ)
    (hx : ∀ᶠ n in U.f, (x n).lift = a n ∧ (x n).loc = l n) :
    Touch.Crown (map x U.f) where
  pos := pos
  ne := by infer_instance
  near b := by
    have h : T.drip (fun n => a n b - l n (c.g b)) = 0 := by
      convert sub_eq_zero.mpr (ConcreteCategory.congr_hom e b)
      exact map_sub T.vO.hom (U.cls (fun n => a n b)) (U.cls (fun n => l n (c.g b)))
    have g := (T.reduce_zero _).mp h
    rw [F.vIn_cls,F.faint_cls] at g
    obtain ⟨r,hr,b⟩ := g
    exact ⟨_,hr,eventually_map.mpr ((hx.and b).mono fun n k => by rw [k.1.1,k.1.2]; exact k.2)⟩
  full z hz := by
    rw [tendsto_map'_iff]
    refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => .of_forall fun n =>
      lt_of_le_of_lt ((x n).loc z).2 hb⟩
    by_contra h
    apply hz
    apply inj
    rw [map_zero]
    refine T.drip_zero (a := fun n => l n z) hb ?_
    filter_upwards [Ultrafilter.eventually_not.mpr h,hx] with n h k
    rw [← k.2]; exact le_of_not_gt h


lemma Workshop.gleam [NeZero O.level] [ChartDimAPI R.k] [UltraCharted R.k]
    [Raster R] [AccessAPI R] [ThirdAccessAPI R] [S.OrbitLaw] [TubeAPI]
    (v : Atrium H) (axles : Axled B)
    (w : Workshop W ct P Z B N ℓ m u)
    {p : Face H} (hp : p ∈ B) {y : ℕ → Rider W ct ℓ p}
    {t k} (ht : N.Level i.val t) (kick : Kick u m i t k y) :
    ∃ c : Alto B i, Gleaming ct W ℓ u t c k := by
  let U : UFrame ℕ := ⟨Ultrafilter.of atTop⟩
  have hu : U.f ≤ atTop := Ultrafilter.of_le _
  obtain ⟨T⟩ := TwoStage.nonempty F U
  obtain ⟨c,g,inj,j,event,z,hum,_,h,e⟩ := w.alto v axles T hu ht kick
  obtain ⟨l,rfl⟩ := T.reg_well c.L.finite_toSet g
  have loc := hum.act T v.charted w.world w.compat h
  rw [e] at loc
  obtain ⟨_,denom⟩ := denom_objective c.b.main.badge U C l
  obtain ⟨f,r,has,wash,δ,pos,ag⟩ := loc.align v.charted w.world w.compat _
    (clad_objective T c.b.main.badge l) denom
  obtain ⟨a,stub,eq⟩ := T.wash_lift_chart v.charted c.a.chart (c.g ≫ T.stub l) (by
    rw [show (ofPoint c.a.x).app _ = _ from Y.space.map_comp ..]
    change T.Wash (Y.space.map _ (c.a.point c.g)) _
    rw [c.renders,←Y.spIncl.naturality]
    exact wash)

  have sx : ∀ᶠ n in U.f, ∃ x : Touch ct c δ, (x.lift = a n ∧ x.loc = l n) ∧
      ∀ b, u (y n).site < b → x.Seed W ℓ u t b := by
    filter_upwards [has,event,ag,eq,
      hu (kick.next.eventually (slack_twin ht F p c.a.toFace))]
      with n h ev g q tw
    have h' := w.world.has_smul h (j n)
    rw [smul_inv_smul] at h'
    refine ⟨⟨_,_,_,_,q,_,g⟩,⟨rfl,rfl⟩,fun b hb =>
      ⟨ev,⟨_,rfl,_,h,by rwa [smul_inv_smul]⟩,
        tw (a := (y n).lift) rfl (kick.slack n)
        (w.twin_orig (y n).has h' (kick.low n) hp c.bank (y n).eq
          (by rw [ct.pt_smul]; exact q))⟩⟩
  have : Nonempty (Touch ct c δ) := ⟨sx.exists.choose_spec.choose⟩
  obtain ⟨x,hx⟩ := U.eventually_exists.mp sx
  exact ⟨c,δ,_,crown T pos a l inj stub x (hx.mono fun _ => And.left),
    fun b hb => eventually_map.mpr ((hx.and (hu (kick.upper b hb))).mono fun _ k =>
      k.1.2 _ k.2)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
