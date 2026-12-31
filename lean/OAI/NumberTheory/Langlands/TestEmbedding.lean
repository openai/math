module

public import OAI.NumberTheory.Langlands.Jensen.PrimitiveWorks.Primitive
public import OAI.NumberTheory.Langlands.LMSPull
public import OAI.NumberTheory.Langlands.LMS.Family
import OAI.NumberTheory.Langlands.TestsBasic
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.HasBound.Bounded
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# Transport along embeddings

Apply to embedding evaluated lattices in larger formal-bundle systems.
The word tests themselves transport with no hypotheses on the systems,
then in a scalar target we apply the primitive theorem.
-/

public section

namespace OAI.NumberTheory.Langlands.Jensen

open Geometry.Langlands

open Rack BLine Filter

universe u v

variable {C D : Ac.{u}} [Tensor C] [Rows C] [Tensor D] [Rows D]
  {S : LMS C} {T : LMS D} {F : RowFun C D}
  {A : Row C} {B : Row D}
  (e : S.Embedding (T.pull F))

section
variable (j : (F.row A).Iso B)

private lemma rank_act_emb (x : S A) : rk (T.act j (e x)) = rk x :=
  (T.rk_act ..).trans (e.rk_map _)

private lemma gap_act (x y : S A) :
    gap (T.act j (e x)) (T.act j (e y)) = gap x y :=
  (T.gap_act ..).trans (e.gap_map ..)

private lemma displ (x y : S A) :
    displacement (T.act j (e x)) (T.act j (e y)) = displacement x y := by
  apply displacement_eq _ _ (integrable_displacement ..)
  intro t
  rw [callPayoff_displacement, ← T.act_shift, ← e.map_shift, gap_act]

private lemma bound (i : Side) (x y : S A) :
    T.act j (e (i.bound x y)) = i.bound (T.act j (e x)) (T.act j (e y)) := by
  cases i
  · rw [Side.pos_bound, Side.pos_bound, e.map_sup, T.act_sup]
  · rw [Side.neg_bound, Side.neg_bound, e.map_inf, T.act_inf]

private lemma gap_side (i : Side) (x y : S A) :
    i.gap (T.act j (e x)) (T.act j (e y)) = i.gap x y := by
  cases i <;> exact gap_act e j _ _

end

section
variable {Ω : Type v} {g : Gens S Ω} {g' : Gens T Ω}

lemma Word.lift {y : Ω → T B} (hy : Word T g' y)
    {P : Ω → Prop}
    (h : ∀ {B} {y}, y ∈ g' B → ∃ A, ∃ x ∈ g A, ∃ j : (F.row A).Iso B,
      ∀ z, P z → y z = T.act j (e (x z))) :
    ∃ A, ∃ x : Ω → S A, Word S g x ∧ ∃ j : (F.row A).Iso B,
      ∀ z, P z → y z = T.act j (e (x z)) := by
  induction hy with
  | var hy =>
    obtain ⟨_,_,hx,k⟩ := h hy
    exact ⟨_,_,.var hx,k⟩
  | mul _ _ il ir =>
    obtain ⟨_,_,hx,j,ex⟩ := il
    obtain ⟨_,_,hx',j',ex'⟩ := ir
    refine ⟨_,_,.mul hx hx', (F.mulIso _ _).symm.trans (j.mul j'), fun z hz => ?_⟩
    dsimp only
    rw [ex z hz, ex' z hz, ← T.act_mul, e.map_mul, T.pull_mul,
      T.act_trans, T.act_symm_act]

variable {J : JensenTest Ω} {t : Finset Ω} {i : Side}

lemma OrderTest.of_embedding (he : OrderTest J t S g i) (ht : t.Nonempty)
    (h : ∀ {B} {y}, y ∈ g' B → ∃ A, ∃ x ∈ g A, ∃ j : (F.row A).Iso B,
      ∀ z, y z = T.act j (e (x z))) :
    OrderTest J t T g' i := by
  intro B y hy f hf w hw
  obtain ⟨A,x,hx,j,q⟩ := hy.lift e (g := g) (P := fun _ => True) (by simpa using @h)
  let u z := shift (x z) (f z)
  let v := i.collect ht u
  let r (a : S A) := T.act j (e a)
  have q' z : shift (y z) (f z) = r (u z) := by
    rw [q z trivial, ← T.act_shift, ← e.map_shift]
  have hl : i.LE (r (u J.center)) (r v) :=
    i.gap_eq_zero.mp ((gap_side e j i ..).trans (i.gap_eq_zero.mpr (he.collect ht hx hf)))
  rw [q']
  refine i.trans hl ?_
  dsimp only [v]
  rw [i.map_collect ht i r (bound e j i)]
  exact i.collect_le ht (fun z hz => by rw [← q']; exact hw z hz)

lemma _root_.OAI.NumberTheory.Langlands.Rack.Joint.of_embedding [PrimitiveWorks.{u,v}]
    (ho : Joint J S g) (hf : FiniteTest J t) (hc : T.Convolution)
    (h : ∀ {B} {y}, y ∈ g' B → ∃ A, ∃ x ∈ g A, ∃ j : (F.row A).Iso B,
      ∀ z, y z = T.act j (e (x z))) :
    Joint J T g' := by
  refine PrimitiveWorks.joint hc hf ?_ ?_
    ((ho.orderTest hf .pos).of_embedding e hf.nonempty h)
  · intro _ _ hy
    obtain ⟨_,_,hx,j,q⟩ := h hy
    rw [funext q]
    exact ((ho.bounded hx).afterLip (e.isometry _).lipschitzWith).afterLip
      (T.isometry_act j).lipschitzWith
  · intro _ _ hy
    obtain ⟨_,_,hx,_,q⟩ := h hy
    simp_rw [q, rank_act_emb]
    exact ho.rank hx

end

variable {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K]
  {U : Set (BLine K)} {g : Gens S K} {g' : Gens T K}

lemma SampleTestOn.of_embedding [IsAlgClosed K] {i : Side} (he : SampleTestOn S U g i) (hU : IsOpen U)
    (h : ∀ {B} {y}, y ∈ g' B → ∃ A, ∃ x ∈ g A, ∃ j : (F.row A).Iso B,
      ∀ z, pt z ∈ U → y z = T.act j (e (x z))) :
    SampleTestOn T U g' i := by
  intro _ _ hy _ hw p hp f hf
  obtain ⟨_,x,hx,j,q⟩ := hy.lift e h
  obtain ⟨v,hv,rfl⟩ := hw.lift (x := x) (fun v w => w = T.act j (e v))
    (fun _ hz _ => by rw [q _ hz, e.map_shift, T.act_shift])
    (by rintro _ _ _ _ rfl rfl; exact (bound e j i ..).symm)
  refine (he hx hv p hp hf).congr ?_
  filter_upwards [(tendsto_pt_cn p).eventually (hU.eventually_mem hp)] with z hz
  rw [q z hz, ← T.act_shift, ← e.map_shift, gap_side]


lemma TameOn.of_embedding {x : K → S A} {y : K → T B} (hx : TameOn U x)
    (hU : IsOpen U) (j : (F.row A).Iso B)
    (h : ∀ z, pt z ∈ U → y z = T.act j (e (x z))) :
    TameOn U y where
  tail p hp := by
    obtain ⟨c,hc,M,k⟩ := hx.tail p hp
    refine ⟨c,hc,M,?_⟩
    filter_upwards [(tendsto_pt_cn p).eventually (hU.eventually_mem hp), k] with z hz hw
    rw [h z hz, ← T.act_zero j, ← e.map_zero, displ]
    exact hw
  small z hz c hc M hM := by
    have k := (tendsto_pt_cn _).eventually (hU.eventually_mem hz)
    rw [cn_pt] at k
    filter_upwards [k, hx.small z hz c hc M hM] with w hw hm
    rw [h z hz, h w hw, displ]
    exact hm

lemma On.of_embedding [IsAlgClosed K] [CompleteSpace K] [PrimitiveWorks.{u,v}]
    (ho : On S U g) (hU : IsOpen U)
    (ht : ∀ {A} {x}, x ∈ g A → TameOn U x) (hc : T.Convolution)
    (e : S.Embedding (T.pull F))
    (h : ∀ {B} {y}, y ∈ g' B → ∃ A, ∃ x ∈ g A, ∃ j : (F.row A).Iso B,
      ∀ z, pt z ∈ U → y z = T.act j (e (x z))) :
    On T U g' := by
  refine PrimitiveWorks.on hc hU ?_ ?_ ((ho.sampleTestOn .pos).of_embedding e hU h)
  · intro _ _ hy
    obtain ⟨_,_,hx,j,q⟩ := h hy
    exact (ht hx).of_embedding e hU j q
  · intro _ _ hy p hp
    obtain ⟨_,_,hx,j,q⟩ := h hy
    refine (ho.rank hx p hp).congr ?_
    filter_upwards [(tendsto_pt_cn p).eventually (hU.eventually_mem hp)] with z hz
    rw [q z hz, rank_act_emb]

end OAI.NumberTheory.Langlands.Jensen
