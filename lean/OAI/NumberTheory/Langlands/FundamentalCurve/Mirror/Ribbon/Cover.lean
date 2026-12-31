module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Isolate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Full
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tape.Weave

/-! Degree comparison along curve covers. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


variable {C : Ac.{0}} [Abel C] [Space C] {X Y : C}
variable [Phases] [Division] [TorsionData] [UnaryLaws] [PhaseLaws]

namespace Ribbon

/-- Inclusion under pullback to a cover. -/
def Covered (R S : Ribbon X) (n : ℤ) :=
  ∀ ⦃d u f⦄, f ∈ R.tape d u → (fun s => f (n*s)) ∈ S.tape (n^2*d) (n*u)

/-- Decode a grid-indexed tuple using phases. -/
def rollUp (n : ℤ) [NeZero n] {V : Type} [AddCommMonoid V] [SMul K0 V]
    (f : Code.Grid n → P → V) (s : P) :=
  ∑ i, phase (-grid n 0 i) (n*s) • f i (n*s)

namespace Covered

variable {R S : Ribbon X} {n : ℤ} [NeZero n] (h : R.Covered S n)
variable {d : ℤ}

lemma separate (hr : R.Law) (f : Code.Grid n → P → El X)
    (hf : ∀ i, f i ∈ R.tape d (grid n 0 i)) {A : Sb X} (s)
    (hz : ∀ x, red (n*x) = red s → rollUp n f x ∈ A) (i) :
    f i s ∈ A := by
  refine deck_isolate_cut (grid_injective 0) d f s (fun l hl i => hr.deck (hf i) _ hl)
    (fun x hx => ?_) i
  have hm : (n : P) * (x/n) = x := mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n)
  simpa [rollUp,hm] using hz (x/n) (by rwa [hm])

lemma zero (hr : R.Law) (f : Code.Grid n → P → El X)
    (hf : ∀ i, f i ∈ R.tape d (grid n 0 i)) (hz : ∀ s, rollUp n f s = 0) (i) :
    f i = 0 :=
  funext fun s => by simpa using separate hr f hf (A := ⊥) s (by simp [hz]) i

include h

lemma roll_mem (hs : S.Law) (f : Code.Grid n → P → El X)
    (hf : ∀ i, f i ∈ R.tape d (grid n 0 i)) :
    rollUp n f ∈ S.tape (n^2*d) 0 := by
  refine Tape.sum_values (f := fun i s => phase (-grid n 0 i) (n*s) • f i (n*s))
    (fun i _ => ?_)
  have hp : Period (n * -grid n 0 i) := red_eq_zero.mp (by rw [mul_neg,map_neg,grid_red_mul]; simp)
  have hp' : phase (n * -grid n 0 i) ∈ code 0 (n * -grid n 0 i) := by
    rw [code_zero hp]
    exact Submodule.subset_span (Set.mem_singleton _)
  have := hs.mul (h (hf i)) hp'
  simpa only [← phase_int, add_zero, mul_neg, add_neg_cancel] using this

omit h
variable {U : Code.Grid n → Tape P X} {V : Tape P X}

def load (U : Code.Grid n → Tape P X) :=
  rollUp n (fun i s => bipro.proj (fun i => (U i).src) i ≫ₐ (U i).val s)

omit [Division] [TorsionData] [UnaryLaws] in
lemma load_apply (U : Code.Grid n → Tape P X) (x s) :
    load U s x = rollUp n (fun i => (U i).read
      (bipro.proj (fun i => (U i).src) i x)) s := by
  simp [load,rollUp,Tape.read]

lemma load_inj (hr : R.Law) (hu : ∀ i, U i ≤ R.tape d (grid n 0 i))
    (x y) (he : ∀ s, load U s x = load U s y) : x = y := by
  have he' : ∀ s, load U s (x-y) = 0 := by simp [he]
  simp_rw [load_apply] at he'
  rw [← sub_eq_zero]; apply bipro.el_ext
  intro i
  apply (U i).read_injective
  rw [Mor.map_zero,Tape.read_zero]
  exact zero hr _ (fun j => hu j (Tape.read_mem ..)) he' i

variable [Measured C]

lemma load_rank (hr : R.Law) (hu : ∀ i, U i ≤ R.tape d (grid n 0 i))
    (hv : V.has (load U)) :
    ∑ i, (U i).mass ≤ V.mass := by
  simpa only [Length.apply_bipro,Tape.mass] using hv.mass (load_inj hr hu)

include h

omit [Measured C] in
lemma has_tape (hs : S.Law) (hu : ∀ i, U i ≤ R.tape d (grid n 0 i)) :
    (S.tape (n^2*d) 0).has (load U) := fun _ => by
  simp only [load_apply]
  exact h.roll_mem hs _ (fun i => hu i (Tape.read_mem ..))

def Exact (R S : Ribbon X) (n : ℤ) [NeZero n] (d : ℤ) :=
  ∑ i, (R.tape d (grid n 0 i)).mass = (S.tape (n^2*d) 0).mass

lemma decode (hr : R.Law) (hs : S.Law) (he : Exact R S n d)
    {g : P → Mor Y X} (hg : (S.tape (n^2*d) 0).has g) :
    ∃ f : Code.Grid n → P → Mor Y X, (∀ i, (R.tape d (grid n 0 i)).has (f i)) ∧
      ∀ (y : El Y) s, rollUp n (fun i t => f i t y) s = g s y := by
  obtain ⟨r,rfl⟩ := hg.lift
  have hu := h.has_tape hs (d := d) (fun _ => le_rfl)
  obtain ⟨m,hm,hv⟩ := hu.lift_monic (load_inj hr (fun _ => le_rfl))
  have epi : m.Epic := (len_faithful C).epic_of_rk (by
    rw [(len C).rk_monic hm,Length.apply_bipro]; exact he)
  obtain ⟨t,rfl⟩ := hm.exists_lift r (by rw [epi.range]; exact le_top)
  refine ⟨_, fun i => Tape.has.comp (Tape.has_val _) (t ≫ₐ bipro.proj _ i),
    fun y s => ?_⟩
  dsimp only
  rw [Mor.seq_assoc, show m ≫ₐ _ = _ from congrFun hv s,Mor.seq_apply,load_apply]
  simp only [Mor.seq_apply]; rfl

variable [LengthComplete C] (A : DeckMod → Sb X)

lemma has_cloud_up (hs : S.Law) (d : ℤ) :
    (S.cloud (n^2*d) 0 (fun t => A (n • t))).has
      (load fun i => R.cloud d (grid n 0 i) A) := by
  refine has_cloud.mpr ⟨h.has_tape hs (fun _ => cloud_le), fun s y => ?_⟩
  rw [load_apply, ← map_zsmul, zsmul_eq_mul, rollUp]
  exact Sb.sum_mem _ (fun _ _ => Space.smul_mem _ (cloud_mem (Tape.read_mem ..) _))

lemma cloud_le' (hr : R.Law) (hs : S.Law) (d) :
    ∑ i, (R.cloud d (grid n 0 i) A).mass ≤
      (S.cloud (n^2*d) 0 (fun t => A (n • t))).mass :=
  load_rank hr (fun _ => cloud_le) (h.has_cloud_up A hs d)

lemma cloud_mass (hr : R.Law) (hs : S.Law) (he : Exact R S n d) :
    ∑ i, (R.cloud d (grid n 0 i) A).mass =
      (S.cloud (n^2*d) 0 (fun t => A (n • t))).mass := by
  refine (h.cloud_le' A hr hs d).antisymm ?_
  let T := S.cloud (n^2*d) 0 (fun t => A (n • t))
  obtain ⟨f,hf,hv⟩ := h.decode hr hs he (Tape.le_iff.mp (show T ≤ _ from cloud_le))
  have hfc (i) : (R.cloud d (grid n 0 i) A).has (f i) := by
    refine has_cloud.mpr ⟨hf i, fun s y =>
      separate hr (fun j x => f j x y) (fun j => hf j y) s (fun x hx => ?_) i⟩
    rw [hv, ← hx, ← zsmul_eq_mul, map_zsmul]
    exact cloud_mem (T.read_mem y) x
  suffices T.mass ≤ len C (bipro fun i => (R.cloud d (grid n 0 i) A).src) by
    rw [Length.apply_bipro] at this; exact this
  refine (h.has_cloud_up A hs d).le_mass (fun y => ?_)
  choose x hx using fun i => hfc i y
  exact ⟨bipro.tuple x, fun s => by rw [load_apply]; simp [hx,hv]; rfl⟩

open Filter Topology

omit h [UnaryLaws] [PhaseLaws] [LengthComplete C] in
lemma exact_high {c : ℝ} (hr : R.Full c) (hs : S.Full ((n:ℝ)^2*c)) :
    ∀ᶠ d in atTop, Exact R S n d := by
  have tend : Tendsto (fun d => n^2*d) atTop atTop :=
    tendsto_id.const_mul_atTop' (sq_pos_of_ne_zero (NeZero.ne n))
  filter_upwards [hr.high,tend.eventually hs.high] with d hd hd'
  simp [Exact, hd,hd']; ring

omit h [UnaryLaws] [PhaseLaws] in
lemma flat (hr : R.Law) (hd : d ≠ 0) (u) (B : Sb X) :
    (R.cloud d u (fun _ => B)).mass = (R.cloud d 0 (fun _ => B)).mass := by
  have hz : (d:P) ≠ 0 := by exact_mod_cast hd
  simpa [mul_div_cancel₀ u hz,inst] using (hr.mass_shift d 0 (fun _ => B) (u/d)).symm

lemma degree [TorsionLaws] [Random.API] {c : ℝ}
    (hr : R.Full c) (hs : S.Full ((n:ℝ)^2*c)) (B : Sb X) :
    S.deg B = ↑((n:ℝ)^2) * R.deg B := by
  have tend : Tendsto (fun d => n^2*d) atTop atTop :=
    tendsto_id.const_mul_atTop' (sq_pos_of_ne_zero (NeZero.ne n))
  refine tendsto_nhds_unique ((hs.lim B).comp tend) <|
    (EReal.Tendsto.const_mul (hr.lim B) (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _))).congr' ?_
  filter_upwards [exact_high hr hs,eventually_gt_atTop 0] with d he hd
  have hm := h.cloud_mass (fun _ => B) hr.toLaw hs.toLaw he
  simp_rw [flat hr.toLaw hd.ne'] at hm
  dsimp only [Function.comp_apply]
  rw [← EReal.coe_mul,← hm]
  congr 1
  simp; ring



end Covered
end Ribbon

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
