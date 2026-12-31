module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.LimAll
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.TestCone

/-!
# Price ceilings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open Entangle Filter Topology
variable {I : Type} {F : Filter I} {f g : I → ℝ} {a b : ℝ}

/-- Upper bound to the limit. -/
def Ceiling (F : Filter I) (f : I → ℝ) (a : ℝ) : Prop := ∀ b > a, ∀ᶠ i in F, f i < b

lemma Ceiling.weaker (h : Ceiling F g b) (le : b ≤ a) (h' : f ≤ᶠ[F] g) : Ceiling F f a :=
  fun k hk => (h k (le.trans_lt hk)).mp (h'.mono fun _ e v => e.trans_lt v)

lemma ceiling (h : Tendsto f F (𝓝 a)) : Ceiling F f a :=
  (tendsto_order.1 h).2

namespace Ceiling

lemma ge [F.NeBot] (h : Ceiling F g b) (hf : Tendsto f F (𝓝 a)) (v : f ≤ᶠ[F] g) : a ≤ b := by
  refine le_of_forall_gt_imp_ge_of_dense (fun k hk => le_of_tendsto hf ?_)
  filter_upwards [h k hk,v] with i hi vi using vi.trans hi.le

lemma bound [F.NeBot] (h : Ceiling F g b) (hg : Tendsto g F (𝓝 a)) : a ≤ b :=
  h.ge hg (Eventually.of_forall (fun _ => le_rfl))

lemma add (hf : Ceiling F f a) (hg : Ceiling F g b) :
    Ceiling F (fun i => f i + g i) (a+b) := by
  intro k hk
  obtain ⟨x,y,z⟩ := exists_between hk
  filter_upwards [hf (x-b) (by linarith),hg (k-x+b) (by linarith)] with i hi vi
  linarith

lemma tight (hf : Ceiling F f a) (hg : Ceiling F g b)
    {h : I → ℝ} (hl : Tendsto h F (𝓝 (a+b))) (v : ∀ᶠ i in F, h i ≤ f i + g i) :
    Tendsto f F (𝓝 a) := by
  refine tendsto_order.2 ⟨fun k hk => ?_,hf⟩
  obtain ⟨x,kx,xa⟩ := exists_between hk
  filter_upwards [hg (x-k+b) (by linarith), (tendsto_order.1 hl).1 (x+b) (by linarith),v]
    with i hi li vi
  linarith

lemma nonneg (hf : Ceiling F f 0) (v : ∀ᶠ i in F, 0 ≤ f i) : Tendsto f F (𝓝 0) :=
  tendsto_order.2 ⟨fun _ h => v.mono fun _ i => h.trans_le i, hf⟩

lemma mul {t : ℝ} (hf : Ceiling F f a) (ht : 0 < t) :
    Ceiling F (fun i => t * f i) (t*a) :=
  fun _ hk => (hf _ ((lt_div_iff₀' ht).mpr hk)).mono fun _ => (lt_div_iff₀' ht).mp

lemma lower (hg : Ceiling F g b)
    {k : ℝ} (v : ∀ᶠ i in F, k ≤ f i + g i) :
    ∃ z, ∀ᶠ i in F, z ≤ f i := by
  refine ⟨k - (b+1), ?_⟩
  filter_upwards [hg (b+1) (by linarith),v] with i hi vi
  linarith

end Ceiling

open scoped Matrix.Norms.Elementwise
variable {U : UFrame I} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  {R : Type} [CompleteLattice R] [Ranked R]
  {q : RankLimit U L (fun _ => 1) R}
  {J : Type} [Fintype J]
  {c : ∀ i, Chart (L i) J} {d : Chart R J}
  {x y : ∀ i, L i}

namespace Match

lemma tends (h : Got q c d x) (A) :
    Tendsto (fun i => (c i).deg (x i) A) U.f (𝓝 (d.deg (q x) A)) := by
  simpa only [one_mul,Chart.d] using h.tendsto A

lemma congr (h : Got q c d x) (e : ∀ᶠ i in U.f, x i = y i) : Got q c d y where
  regular := (h.regular.and e).mono fun _ i => i.2 ▸ i.1
  reg := by rw [← q.congr e]; exact h.reg
  tendsto A := by rw [← q.congr e]; exact (h.tendsto A).congr' (e.mono fun _ i => by rw [i])

variable (h : LimAll q c d)
include h

lemma cap {A} (hA : A ∈ tests J) (s : ∀ᶠ i in U.f, (c i).reg (x i)) (k : d.reg (q x)) :
    Ceiling U.f (fun i => (c i).deg (x i) A) (d.deg (q x) A) := by
  intro b hb
  simpa only [one_mul,Chart.d] using s.mp (h.upper A hA x k b hb)

lemma reg {A} (hA : A ∈ interior (tests J)) (s : ∀ᶠ i in U.f, (c i).reg (x i))
    (lb : ∃ b, ∀ᶠ i in U.f, b ≤ (c i).deg (x i) A) : d.reg (q x) := by
  by_contra k
  obtain ⟨b,hb⟩ := lb
  obtain ⟨t,lt,lim⟩ := (h.relax A hA).upper x
  simp [Chart.extD,k] at lt
  have : (b : EReal) ≤ t := by
    refine ge_of_tendsto lim ?_
    filter_upwards [s,hb] with i hi bi
    simpa [Chart.extD,hi,Chart.d]
  exact EReal.coe_ne_bot b (le_bot_iff.mp (this.trans lt.le))

lemma reg_lim {A} (hA : A ∈ interior (tests J)) (s : ∀ᶠ i in U.f, (c i).reg (x i))
    {v} (hv : Tendsto (fun i => (c i).deg (x i) A) U.f (𝓝 v)) : d.reg (q x) :=
  reg h hA s ⟨v-1,hv.eventually (le_mem_nhds (by linarith))⟩

lemma via {A} (hA : A ∈ interior (tests J)) (s : ∀ᶠ i in U.f, (c i).reg (x i))
    (hv : Tendsto (fun i => (c i).deg (x i) A) U.f (𝓝 (d.deg (q x) A))) :
    Got q c d x := by
  have k := reg_lim h hA s hv
  refine ⟨s,k,fun B => ?_⟩
  simp only [one_mul,Chart.d]
  suffices f : ∀ C ∈ tests J, Tendsto (fun i => (c i).deg (x i) C) U.f (𝓝 (d.deg (q x) C)) by
    obtain ⟨C,p,E,r,rfl⟩ := (tests_cone J).exists_sub B
    simp only [map_sub]
    exact (f C p).sub (f E r)
  intro C p
  have ex : ∃ t : ℝ, 0 < t ∧ A - t • C ∈ tests J := by
    have u : Tendsto (fun t : ℝ => A - t • C) (𝓝[>] 0) (𝓝 A) := by
      simpa using ((tendsto_const_nhds (x := A)).sub
        ((tendsto_id' (α := ℝ)).mpr (nhdsWithin_le_nhds (a := 0) (s := Set.Ioi 0)) |>.smul
          (tendsto_const_nhds (x := C))))
    exact ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (u.eventually (mem_interior_iff_mem_nhds.mp hA))).exists
  obtain ⟨t,tp,ht⟩ := ex
  have w : Tendsto (fun i => t * (c i).deg (x i) C) U.f (𝓝 (t * d.deg (q x) C)) := by
    refine ((cap h p s k).mul tp).tight (cap h ht s k) ?_ ?_ (h := fun i => (c i).deg (x i) A)
    · simpa using hv
    · simp
  simpa [inv_mul_cancel_left₀ tp.ne'] using w.const_mul t⁻¹

end Match

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
