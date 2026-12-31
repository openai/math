module

import OAI.NumberTheory.Langlands.Harmonic.UnaryPole
import Mathlib.Analysis.Normed.Operator.Extend

public import OAI.NumberTheory.Langlands.Harmonic.Sectors
public import OAI.NumberTheory.Langlands.Arena.Camp.CampDual

/-!
# Actions without time scaling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open Arena HeckeLFunctions RAct

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)
  {Γ : Type} [Group Γ] {n : ℕ} (s : Routine K Γ n)

open scoped InnerProductSpace ComplexConjugate

namespace Routine
omit [TopologicalSpace K]

/-- All pose entries have trivial scaling. -/
def Flat := ∀ g i, TimeGroup.scale ((s.sub g).label i).z = 1

lemma Flat.orientation {s : Routine K Γ n} (h : s.Flat) (g) :
    (s.orientation g : ℂ) = 1 := by simp [s.orientation_apply,h _ _]

lemma Flat.complementary {s : Routine K Γ n} (h : s.Flat)
    {E} [NormedAddCommGroup E] [NormedSpace ℂ E] (r : RAct Γ E) :
    s.complementary r = r.dual := by
  ext
  rw [complementary_apply,h.orientation,dual_run,inv_one,one_mul]

lemma Flat.gain {s : Routine K Γ n} (h : s.Flat) (a g) :
    (s.gain a g : ℂ) = 1 := by
  rw [gain_apply]
  refine Finset.prod_eq_one fun i _ => ?_
  have : (s.part i g).1.toAdd = 0 := Real.exp_injective ((h g i).trans Real.exp_zero.symm)
  simp [this]

end Routine

private lemma tight_cover {G F E : Type} [Group G] [Group F]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (r : RAct G E)
    {q : F →* G} (hq : Cover q) (x) (h : Tight (fun g => r (q g) x)) :
    Tight (fun g => r g x) := by
  obtain ⟨s,hs,hs'⟩ := hq
  obtain ⟨u,hu,h⟩ := h
  refine ⟨⋃ a ∈ s, r a '' u, hs.isCompact_biUnion fun _ _ => hu.image (r _).continuous,
    fun g => ?_⟩
  obtain ⟨a,ha,b,rfl⟩ := hs' g
  exact Set.mem_biUnion ha ⟨_, h b, (r.step ..).symm⟩

/-- Projective-completion setting for invariants without time scaling. -/
def venue (h : H.TightForms) (hs : s.Flat) :
    (H.R n).Camp Γ (H.jR n) (H.integrate n) where
  pull g := H.pullR (s.sub g)
  start _ := by simp [s.one]
  step _ _ _ := by simp [s.mul,pullR_comp]
  flip _ := H.jR_pull _
  sq := H.jR_sq
  vol _ _ := by rw [integrate_pullR,hs.orientation,one_mul]
  tight x := by
    rw [← H.sector_sum x]
    generalize (Finset.univ : Finset (Row n)) = u
    induction u using Finset.induction with
    | empty => simp; exact Tight.const _
    | insert a _ ha ih =>
      simp only [Finset.sum_insert ha,map_add]
      refine Tight.add (tight_cover (H.action s) (cover_ker s.permutation) _ ?_) ih
      have p := (H.sector_panel s h a).tight x
      simp [twist_run,hs.gain] at p
      exact p

lemma ell_invariant (hs : s.Flat) (g) :
    H.pullR (s.sub g) (H.ellR fun _ => 1) = H.ellR fun _ => 1 := by
  simp [ellR,pullR_e,hs _ _]
  exact (s.permutation g).symm.sum_comp _

private lemma unary_ip (hs : s.Flat) (g i x y) :
    let f := H.unaryPull ((s.sub g).label i).z
    ⟪f x,f y⟫_ℂ = ⟪x,y⟫_ℂ := by
  simp [inner_unary,inner_pull,hs _ _]

private lemma unary_orth {i j : Fin 3} {x y}
    (hx : H.unary.gr.Homog i.val x) (hy : H.unary.gr.Homog j.val y)
    (hne : i ≠ j) : ⟪x,y⟫_ℂ = 0 := by
  rw [← hx.proj_self,← hy.proj_self]
  fin_cases i <;> fin_cases j <;> first
    | contradiction
    | simp [inner_unary,H.q.proj_eq]

private lemma order_prod {I : Type} {A : Arena} {l r : List I}
    (p : l.Perm r) (d : I → ℤ) :
    ∃ z : ℂ, conj z * z = 1 ∧
      ∀ f : I → A, (∀ i, A.gr.Homog (d i) (f i)) →
        (l.map f).prod = z • (r.map f).prod := by
  induction p with
  | nil => exact ⟨1,by simp⟩
  | cons i _ ih =>
    obtain ⟨z,hz,h⟩ := ih
    refine ⟨z,hz,fun f hf => ?_⟩
    simp [h f hf]
  | trans _ _ ih ih' =>
    obtain ⟨z,hz,h⟩ := ih
    obtain ⟨w,hw,k⟩ := ih'
    exact ⟨z*w,by rw [map_mul,mul_mul_mul_comm,hz,hw,mul_one],
      fun f hf => by rw [h f hf,k f hf,smul_smul]⟩
  | swap i j _ =>
    refine ⟨Hyper.sgn ℂ (d j*d i),?_,fun f hf => ?_⟩
    swap
    · simp only [List.map_cons,List.prod_cons, ← mul_assoc]
      rw [A.comm (hf j) (hf i),smul_mul_assoc]
    · rw [show conj (Hyper.sgn ℂ (d j*d i)) = Hyper.sgn ℂ (d j*d i) by simp [Hyper.sgn],
        Hyper.sgn_sq]

private def shuttle (g : Γ) (x : Fin n → H.unary) (i : Fin n) : H.unary :=
  H.unaryPull ((s.sub g).label (s.permutation g i)).z (x (s.permutation g i))

private lemma pull_tuft (g) (a : Row n) :
    ∃ z : ℂ, conj z * z = 1 ∧
      ∀ x, (∀ i, H.unary.gr.Homog (a i).val (x i)) →
        H.pullR (s.sub g) (H.tuft x) = z • H.tuft (H.shuttle s g x) := by
  let b := s.permutation g
  obtain ⟨z,hz,k⟩ := order_prod (A := H.R n)
    (Equiv.Perm.ofFn_comp_perm b id).symm (fun i => (a i).val)
  refine ⟨z,hz,fun x hx => ?_⟩
  specialize k (fun i => H.pullR (s.sub g) (H.unary.leg i (x i))) (fun i =>
    (H.pullR _).homog ((H.unary.leg i).homog (hx i)))
  simp only [List.map_ofFn,Function.comp_def,id_eq] at k
  rw [tuft,map_list_prod,List.map_ofFn]
  refine k.trans ?_
  have leg i : ((s.sub g).label (b i)).leg = i := b.symm_apply_apply i
  simp only [pullR_leg, leg]
  rfl

variable {C : H.CrystalR n}

private lemma ip_tuft (hc : H.Tufted C) (hs : s.Flat) (g)
    (a b : Row n) {x y} (hx : ∀ i, H.unary.gr.Homog (a i).val (x i))
    (hy : ∀ i, H.unary.gr.Homog (b i).val (y i)) :
    ⟪C.i (H.pullR (s.sub g) (H.tuft x)), C.i (H.pullR (s.sub g) (H.tuft y))⟫_ℂ =
    ⟪C.i (H.tuft x),C.i (H.tuft y)⟫_ℂ := by
  choose z hz p using H.pull_tuft s g
  rw [p _ _ hx,p _ _ hy,map_smul,map_smul,inner_smul_left,inner_smul_right,hc,hc]
  simp only [shuttle,H.unary_ip s hs g _ _ _]
  rw [Equiv.prod_comp (s.permutation g) (fun i => ⟪x i,y i⟫_ℂ)]
  by_cases h : a = b
  · rw [h, ← mul_assoc,hz,one_mul]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (H.unary_orth (hx i) (hy i) hi),mul_zero,mul_zero]

private lemma ip (hc : H.Tufted C) (hs : s.Flat) (g x y) :
    ⟪C.i (H.pullR (s.sub g) x), C.i (H.pullR (s.sub g) y)⟫_ℂ =
    ⟪C.i x, C.i y⟫_ℂ := by
  have := map_continuous C.i
  have := map_continuous (H.pullR (s.sub g))
  induction x using H.tuft_induction with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ hx hy => simp only [map_add,inner_add_left,hx,hy]
  | smul _ _ hx => simp only [map_smul,inner_smul_left,hx]
  | tuft x =>
    induction y using H.tuft_induction with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ hx hy => simp only [map_add,inner_add_right,hx,hy]
    | smul _ _ hx => simp only [map_smul,inner_smul_right,hx]
    | tuft y =>
      rw [← H.sector_sum (H.tuft x),← H.sector_sum (H.tuft y)]
      simp only [map_sum,sum_inner,inner_sum,sector_tuft]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        H.ip_tuft s hc hs g b a (fun _ => H.unary.gr.homog_proj _ _) (fun _ => H.unary.gr.homog_proj _ _)

/-- Existence of a compatible group action on the Hilbert version. -/
theorem venue_big (h : H.TightForms) (hc : H.Tufted C) (hs : s.Flat) :
    ∃ camp : C.toArena.Camp Γ C.op C.vol, ∀ g x,
      camp.pull g (C.i x) = C.i (H.pullR (s.sub g) x) := by
  let c := H.venue s h hs
  let i := C.i.L.toLinearMap
  have one (g) :
      ∃ p : C.toArena.Hom C.toArena,
      ‖p.L‖ ≤ 1 ∧ ∀ x, p (C.i x) = C.i (c.pull g x) := by
    let u := (C.i.comp (c.pull g)).L.toLinearMap
    let f := u.extendOfNorm i
    have b (x) : ‖u x‖ ≤ 1 * ‖i x‖ := by
      rw [one_mul,norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) (i x)]
      exact le_of_eq (congrArg _ (congrArg _ (H.ip s hc hs g x x)))
    have e (x) : f (C.i x) = C.i (c.pull g x) :=
      LinearMap.extendOfNorm_eq (f := u) (e := i) C.dense ⟨_,b⟩ x
    refine ⟨⟨f, ?_, ?_, ?_⟩,
      LinearMap.opNorm_extendOfNorm_le (e := i) C.dense zero_le_one b, e⟩
    · rw [← map_one C.i,e,map_one]
    · refine C.dense.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) ?_
      intro x y
      rw [← map_mul,e,e,e,map_mul,map_mul]
    · intro d x hx
      refine C.induction x hx ((C.gr.isClosed d).preimage f.continuous) fun y hy => ?_
      rw [e]
      exact C.i.homog ((c.pull _).homog hy)
  choose p b e using one
  have con (g) := map_continuous (p g)
  have := map_continuous C.op
  refine ⟨⟨p, ?_, ?_, ?_, ?_, ?_, ?_⟩, e⟩
  · exact fun x => C.dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop))
      (fun _ => by rw [e,c.start])
  · exact fun _ _ x => C.dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop))
      (fun _ => by rw [e,e,e,c.step])
  · exact fun _ x => C.dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop))
      (fun _ => by rw [e,C.op_i,C.op_i,e,c.flip])
  · exact fun x => C.dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop))
      (fun _ => by rw [C.op_i,C.op_i,c.sq,SHom.scale])
  · exact fun _ x => C.dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop))
      (fun _ => by rw [e,C.vol_i,C.vol_i,c.vol])
  · intro x
    refine C.dense.induction_on x
      (closed_tight (p := fun g => (p g).L) ⟨1,b⟩) fun x => ?_
    simp only [e]
    exact (c.tight x).map (map_continuous _)

lemma single_perfect : (H.R 1).Perfect (H.integrate 1) 1 :=
  (H.unaryPole zero_lt_one).perfect (Pearl.focus H)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma venue_part (h : H.TightForms) (hs : s.Flat) (r : RAct Γ E) (d : ℤ) :
    (H.venue s h hs).part r d = H.invarPiece s.sub r d := rfl

lemma venue_pair (n : ℕ) :
    Camp.pair (E := E) (H.integrate n) = H.pairing n := rfl

end OAI.NumberTheory.Langlands.Harmonic
