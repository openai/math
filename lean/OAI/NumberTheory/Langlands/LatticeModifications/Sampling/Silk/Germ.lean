module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Silk.Stem
import OAI.AlgebraicGeometry.Langlands.DegreeRegular
import OAI.AlgebraicGeometry.Langlands.Affinoid.Rational
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# A bouquet over each nearby shell of classical radius
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands.Affinoid

namespace Silk

open AlgebraicGeometry.Langlands
open Shell

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] {r : ℕ}
variable {S : Shell r K} {d : Vec r ℝ} {a : Vec r K} {D : Detector r K}


private def radii (d : Vec r ℝ) := fun i => Real.exp (-d i)

private lemma size_iff {x : Vec r K} :
    sizes x = radii d ↔ (∀ i, x i ≠ 0) ∧ heights x = d := by
  constructor
  · intro h
    have e i : ‖x i‖ = Real.exp (-d i) := congrFun h i
    exact ⟨fun i => norm_pos_iff.mp (by rw [e]; exact Real.exp_pos _),
      funext fun i => by simp [heights,e]⟩
  · rintro ⟨h,rfl⟩
    ext i
    simp [sizes,radii,heights,Real.exp_log (norm_pos_iff.mpr (h i))]

private lemma continuous_radii : Continuous (@radii r) := by unfold radii; fun_prop

variable {P : Polybox K (Fin r)} {B : Stem S P} {y : Berk B.R}
  {I : Ingress (K := K) B.Y y}

open Filter

private lemma collar (C : Ringlet B.f I a) :
    ∃ ω > 0, ∀ x, Around ω x → I.Q.Mem (C.b * spoke C.N x) := by
  have h1 : radii (r := r) 0 = 1 := by ext; simp [radii]
  have hc : ContinuousAt (fun e => sizes C.b * spoke C.N (radii e)) 0 :=
    continuousAt_const.mul ((continuousAt_spoke_real _
      (fun _ => Real.exp_ne_zero _)).comp continuous_radii.continuousAt)
  have ht : Tendsto (fun e => sizes C.b * spoke C.N (radii e))
      (nhds 0) (nhds (sizes C.b)) := by
    simpa [ContinuousAt,h1,show spoke C.N (1 : Vec r ℝ) = 1 by ext; simp [spoke]] using hc
  obtain ⟨ω,hω,h⟩ := Metric.mem_nhds_iff.mp (ht C.interior.2)
  refine ⟨ω,hω,fun x hx => ?_⟩
  change I.Q.Allows (sizes _)
  rw [sizes_mul,sizes_spoke,size_iff.mpr ⟨hx.1,rfl⟩]
  exact h (by
    rw [Metric.mem_ball,dist_pi_lt_iff hω]
    simpa [Real.dist_eq] using hx.2)

private lemma bud (C : Ringlet B.f I a) (ha : sizes a = radii d)
    (h : ∀ z ∈ I.U, B.Retains z) :
    ∃ U : Petal S d a, U.n = C.n ∧ ∀ x,
      U.node x = B.node ((x.comp C.tap).comp I.bind) := by
  classical
  let j := C.tap.comp I.bind
  obtain ⟨ω,hω,ok⟩ := collar C
  let path x := if hx : Around ω x then
    B.node ((I.Q.eval _ (ok _ hx)).comp I.bind)
    else ⟨0,0⟩
  have root (u : I.Q.A →ₐ[K] K) : S.Has (B.node (u.comp I.bind)) :=
    (B.has_iff _).mpr (h _ (I.dom.mem (Berk.pt u)))
  have dye (x : Leaf K r) :
      (B.node (x.comp j)).y = a * coords (x.comp C.color) := by
    ext i
    simp [Stem.node,j,Stem.Y,C.paint,coords]
  have run (x) (hx : Around ω x) (u : I.Q.A →ₐ[K] K)
      (hu : u ∘ I.Q.X = C.b * spoke C.N x) :
      path x = B.node (u.comp I.bind) := by
    have eq : I.Q.eval _ (ok x hx) = u := I.Q.hom_ext fun i =>
      (I.Q.eval_X ..).trans (congrFun hu i).symm
    simp [path,hx,eq]
  refine ⟨⟨fun x => B.node (x.comp j),?_,⟨j ∘ B.Y,j B.t,fun _ => rfl⟩,_,dye,
    _,C.glass.degree,_,_,C.slip,_,C.pos, by simpa using C.factor,
    1,fun _ => norm_one, fun x => by rw [one_mul]; exact C.tint x,
    ω,hω,path,?_,?_,?_⟩,rfl,fun _ => rfl⟩
  · intro x
    refine ⟨root (x.comp C.tap), (size_iff.mp ?_).2⟩
    rw [dye,sizes_mul,show sizes _ = 1 from funext (spin _),mul_one, ha]
  · intro A _ _ _ _ _ x hx
    obtain ⟨u,hu⟩ := spoke_family C.N (x := x) (fun z => (hx z).1)
    let w i := C.b i • u i
    have hw (z : A →ₐ[K] K) : z ∘ w = C.b * spoke C.N (z ∘ x) := by
      rw [← hu]; ext; simp [w]
    obtain ⟨l,hl⟩ := I.Q.exists_hom (x := w) (Polybox.fits_pt (fun z =>
      hw z ▸ ok _ (hx z)))
    refine ⟨l ∘ I.bind ∘ B.Y,l (I.bind B.t),fun z =>
      run _ (hx z) (z.comp l) (by rw [←hw]; ext; simp [hl])⟩
  · intro x
    refine run _ (around_of_spin hω (spin x)) ((x.comp C.enlarge).comp C.tap) ?_
    unfold coords
    rw [← C.stamp]
    ext; simp [C.rim]
  · intro x hx
    let u := I.Q.eval _ (ok x hx)
    have hu : u ∘ I.Q.X = C.b * spoke C.N x := I.Q.coord_eval ..
    rw [run x hx u hu]
    refine ⟨root u,fun i => ?_⟩
    have hsize := (I.stir C.scale u hu i).2
    rw [spoke_power _ _ C.stretch hx.1, Pi.pow_apply,norm_pow] at hsize
    obtain ⟨hn,rfl⟩ := size_iff.mp ha
    unfold heights
    rw [show (B.node _).y i = u (I.bind (B.f (P.X i))) from rfl,hsize,
      Real.log_mul (norm_ne_zero_iff.mpr (hn _))
        (pow_ne_zero _ (norm_ne_zero_iff.mpr (hx.1 i))),Real.log_pow]
    ring

private lemma cost (H : S.Good) (D : B.Spray a) :
    ∑ j, ((D.curl j).n : ℝ) ≤ S.degree := by
  classical
  obtain ⟨u,hu⟩ := hoop_pt (K := K) (ι := Fin r) (x := 1) (fun _ => norm_one)
  let F j := PtFiber (D.curl j).color u
  have fin j : Finite (F j) := (D.curl j).glass.degree.finite_ptFiber u
  let fint j := Fintype.ofFinite (F j)
  let pt (x : Σ j, F j) : B.R →ₐ[K] K :=
    (x.2.val.comp (D.curl x.1).tap).comp (D.piece x.1).bind
  have mem (x) : Berk.pt (pt x) ∈ (D.piece x.1).U :=
    (D.piece _).dom.mem (Berk.pt (x.2.val.comp (D.curl x.1).tap))
  let t x := pt x B.t
  have node x : B.node (pt x) = ⟨a,t x⟩ := by
    unfold Stem.node
    congr 1
    ext i
    have he := DFunLike.congr_fun x.2.property (rim K i)
    rw [AlgHom.comp_apply,hu,Pi.one_apply] at he
    simp [pt,Stem.Y,(D.curl _).paint,he]
  have inj : Function.Injective t := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    have eq : pt ⟨i,x⟩ = pt ⟨j,y⟩ := B.injective (by rw [node,node,e])
    obtain rfl := D.uniq _ i j (mem ⟨i,x⟩) (by rw [eq]; exact mem ⟨j,y⟩)
    have xy : x = y := Subtype.ext ((D.curl i).unique (.of K K) _ _ ((D.piece i).dom.ext eq))
    subst y; rfl
  let s := Finset.univ.map ⟨t,inj⟩
  have hs : (s.card : ℝ) ≤ S.degree := H.bound a s (by
    intro b hb
    obtain ⟨x,-,rfl⟩ := Finset.mem_map.mp hb
    change S.Has ⟨a,t x⟩
    rw [← node x]
    exact (B.has_iff _).mpr (D.keep _ _ (mem x)))
  have card j : Fintype.card (F j) = _ :=
    Nat.card_eq_fintype_card.symm.trans ((D.curl j).glass.card u)
  simpa [s,Fintype.card_sigma,card] using hs

private lemma bouquet (H : S.Good) (D : B.Spray a) (ha : sizes a = radii d) (hm : P.Mem a) :
    Nonempty (Bouquet S d a) := by
  choose U hn hu using fun j => bud (D.curl j) ha (D.keep j)
  refine ⟨⟨_, U,fun x hx => ?_,by simpa [hn] using cost H D⟩⟩
  have e := (size_iff.mpr ⟨hx.1.1.1,hx.2⟩).trans ha.symm
  obtain ⟨z,rfl⟩ := B.surj hx.1 (show P.Allows (sizes x.y) by rw [e]; exact hm)
  obtain ⟨j,hj⟩ := D.surround (Berk.pt z) e ((B.has_iff z).mp hx.1)
  obtain ⟨u,rfl⟩ := (D.piece j).dom.exists_lift z (fun x => by
    have e' : Berk.map z x = Berk.pt z := Berk.ext (fun a => Berk.eq_norm K x _)
    rwa [e'])
  obtain ⟨v,rfl⟩ := (D.curl j).catches u e
  exact ⟨j,v,hu j v⟩

open Set Topology

private def plane (m : Vec r ℤ) (d : Vec r ℝ) := ∑ i, (m i : ℝ) * (-d i)

private lemma avoid {m : Vec r ℤ} (hm : m ≠ 0) (c : ℝ) :
    Dense {d | plane m d ≠ c} := by
  refine dense_iff_inter_open.mpr ?_
  rintro U ho ⟨d,hd⟩
  by_cases e : plane m d = c
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hm
    have hh : Continuous (fun t : ℝ => d + Pi.single i t) := continuous_const.add (by
      apply continuous_pi; intro j; by_cases h : j = i <;> simp [h] <;> fun_prop)
    have hh' : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
    obtain ⟨t,hne,ht⟩ := (hh'.and (show ∀ᶠ t in 𝓝[≠] (0:ℝ), d + Pi.single i t ∈ U from
      hh.continuousWithinAt (ho.mem_nhds (by simpa)))).exists
    exact ⟨_,ht,by
      change plane _ _ ≠ _
      simp [← e,plane,neg_add_rev,mul_add,Finset.sum_add_distrib,Pi.single_apply,hne,show m i ≠ 0 from hi]⟩
  · exact ⟨_,hd,e⟩

private lemma dense_wild (hc : (Set.range (norm : K → ℝ)).Countable) :
    Dense {d : Vec r ℝ | WildRadii K (radii d)} := by
  have := hc.to_subtype
  let I := {m : Vec r ℤ // m ≠ 0} × (Set.range (norm : K → ℝ))
  refine (dense_iInter_of_isOpen ?_ (fun i : I => avoid i.1.property (Real.log i.2.val))).mono ?_
  · exact fun _ => isOpen_ne_fun (by unfold plane; fun_prop) continuous_const
  · intro d hd
    refine ⟨fun _ => Real.exp_pos _,fun c m h => ?_⟩
    by_contra hm
    apply mem_iInter.mp hd ⟨⟨m,hm⟩,⟨_,c,rfl⟩⟩
    change plane m d = Real.log ‖c‖
    rw [← h]
    unfold radii
    rw [Real.log_prod (fun _ _ => zpow_ne_zero _ (Real.exp_ne_zero _))]
    simp [plane, Real.log_zpow]

theorem opens (p : ℕ) [Fact p.Prime] [CharP K p] (stab : Stability.ValueThm)
    (hc : (Set.range (norm : K → ℝ)).Countable) (H : S.Good) : Opens S := by
  intro U hU ho hne
  obtain ⟨d,hd,hr⟩ := (dense_wild (r := r) hc).inter_open_nonempty U ho hne
  change WildRadii K (radii d) at hr
  let ht (s : Vec r ℝ) (i) := -Real.log (s i)
  have hh : ContinuousAt ht (radii d) :=
    continuousAt_pi.mpr fun i => ((continuous_apply i).continuousAt.log
      (a := radii d) (f := fun (y : Vec r ℝ) => y i) (hr.1 i).ne').neg
  have eh : ht (radii d) = d := by ext; simp [ht,radii]
  obtain ⟨P,hP,hs⟩ := inside K hr.1
    (show ht ⁻¹' U ∈ nhds (radii d) from hh (ho.mem_nhds (eh.symm ▸ hd)))
  obtain ⟨B⟩ := stem H (P := P) (fun x hx =>
    ⟨fun i => norm_pos_iff.mp ((norm_pos_iff.mpr (hP.1 i)).trans_le (hx i).1),hU (hs hx)⟩)
  have hi : ∀ᶠ d' in nhds d, (∀ i, vg K (d' i)) → ∃ a, Nonempty (Bouquet S d' a) := by
    filter_upwards [continuous_radii.continuousAt.eventually (B.sprays p stab hr hP),
      continuous_radii.continuousAt.eventually hP.2] with d' hs hm hv
    choose a ha using hv
    have e : sizes a = radii d' := funext ha
    exact ⟨a,bouquet H (hs a e).some e (show P.Allows (sizes a) by rw [e]; exact hm)⟩
  obtain ⟨W,hW,hWo,hdW⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hd) hi)
  exact ⟨W,hW.trans inter_subset_left,hWo,⟨_,hdW⟩,fun _ hx => (hW hx).2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Silk
