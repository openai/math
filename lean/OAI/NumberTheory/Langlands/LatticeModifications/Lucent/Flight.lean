module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Venue
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.See

/-!
# Double limit apertures
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology


open Crystal MeasureTheory

namespace Sky
abbrev T := ℕ × ℕ
abbrev S := UFrame.omega
abbrev W : UFrame T := S.prod S

def δ (n : ℕ) : ℝ := 1/(n+1)
lemma δ_pos (n) : 0 < δ n := by unfold δ; positivity
lemma δ_le (n) : δ n ≤ 1 := by unfold δ; rw [div_le_one (by positivity)]; simp
lemma δ_lim : Tendsto δ S.f (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left UFrame.omega_le_atTop

lemma iter {α : Type*} [TopologicalSpace α]
    {f : T → α} {g : ℕ → α} {x : α} (h : ∀ n, Tendsto (fun m => f (n,m)) S.f (𝓝 (g n)))
    (hg : Tendsto g S.f (𝓝 x)) :
    Tendsto f W.f (𝓝 x) := by
  rw [tendsto_def]
  intro u hu
  change ∀ᶠ i in W.f, f i ∈ u
  apply (S.eventually_prod).mpr
  exact (hg.eventually (eventually_eventually_nhds.mpr hu)).mono fun n hn => (h n).eventually hn

lemma fst_lim {α : Type*} [TopologicalSpace α]
    {g : ℕ → α} {x : α} (hg : Tendsto g S.f (𝓝 x)) :
    Tendsto (fun i => g i.1) W.f (𝓝 x) := iter (fun _ => tendsto_const_nhds) hg

def r (n) := δ n * δ n
lemma r_pos (n) : 0 < r n := mul_pos (δ_pos _) (δ_pos _)
lemma r_lim : Tendsto r S.f (𝓝 0) := by unfold r; simpa using δ_lim.mul δ_lim

def e : Sliver W where
  η i := δ i.1 * δ i.2
  s i := δ i.1
  pos _ := mul_pos (δ_pos _) (δ_pos _)
  le _ := mul_le_of_le_one_right (δ_pos _).le (δ_le _)
  zero := fst_lim δ_lim

lemma slim (n) : Tendsto (fun m => e.η (n,m)) S.f (𝓝 0) := by
  simpa [e] using δ_lim.const_mul (δ n)

lemma spare (B : ℝ) : ∀ᶠ i in W.f, r i.1 * B ≤ e.s i := by
  have hlim : Tendsto (fun i => δ i.1 * B) W.f (𝓝 0) := by
    simpa using (fst_lim δ_lim).mul_const B
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with i hi
  rw [r, mul_assoc]
  exact mul_le_of_le_one_right (δ_pos _).le hi.le

end Sky
open Sky

variable {ι : Type} {K : Set (ι → ℝ)}

/-- Tuple sampling interior coordinates and common fee scale.
Density will choose it avoiding certain exceptional sets. -/
structure Flight (o : Venue K) where
  sample : ℕ → (ι → ℝ) × ℝ
  mem (n) : (sample n).1 ∈ K
  lower (n) : r n • o.z ≤ (sample n).1
  upper (n) : (sample n).1 ≤ (r n * (1 + δ n)) • o.z
  band (n) : (sample n).2 ∈ Ioo (r n * (1-δ n)) (r n)

namespace Flight
variable {o : Venue K} (f : Flight o)

def y (i : T) := (f.sample i.1).1
def b (B : ℝ) (i : T) := (f.sample i.1).2 * B

lemma b_add (A B) : f.b (A+B) = f.b A + f.b B := funext fun _ => mul_add ..

lemma b_small (B) : Tendsto (f.b B) W.f (𝓝 0) := by
  have h := tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => r n * (1-δ n))
    (by simpa using (r_lim.mul (tendsto_const_nhds (x := 1) |>.sub δ_lim))) r_lim
    (fun n => (f.band n).1.le) (fun n => (f.band n).2.le)
  exact fst_lim (g := fun n => (f.sample n).2 * B) (by simpa using h.mul_const B)

lemma b_bound {B} (hB : 0 < B) (w : ℝ) :
    ∀ᶠ i in W.f, f.b B i + e.η i * w ≤ r i.1 * B := by
  apply (S.eventually_prod).mpr
  refine .of_forall fun n => ?_
  have h : Tendsto (fun m => f.b B (n,m) + e.η (n,m) * w) S.f
      (𝓝 ((f.sample n).2 * B)) := by
    simpa [b] using ((slim n).mul_const w).const_add ((f.sample n).2 * B)
  exact h.eventually (ge_mem_nhds (mul_lt_mul_of_pos_right (f.band n).2 hB))

lemma aim {B : ℝ} (hB : 0 < B) :
    Aim e.zoom K o.z B f.y (f.b B) (fun i => (r i.1)⁻¹) where
  depth := o.pos
  height := hB
  scale _ := inv_pos.mpr (r_pos _)
  point := fst_lim (g := fun n => (r n)⁻¹ • (f.sample n).1) (by
    rw [tendsto_pi_nhds]
    intro i
    have h : Tendsto (fun n => (1 + δ n) * o.z i) S.f (𝓝 (o.z i)) := by
      simpa using (δ_lim.const_add 1).mul_const (o.z i)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n => (le_inv_mul_iff₀ (r_pos _)).mpr (f.lower n i)) ?_
    intro n
    exact (inv_mul_le_iff₀ (r_pos _)).mpr (by rw [← mul_assoc]; exact f.upper n i))
  fee := fst_lim (g := fun n => (r n)⁻¹ * ((f.sample n).2 * B)) (by
    have h : Tendsto (fun n => (r n)⁻¹ * (f.sample n).2) S.f (𝓝 1) := by
      have lo : Tendsto (fun n => 1 - δ n) S.f (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := 1)).sub δ_lim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo tendsto_const_nhds
        (fun n => (le_inv_mul_iff₀ (r_pos _)).mpr (f.band n).1.le) ?_
      intro n
      rw [inv_mul_le_iff₀ (r_pos _), mul_one]; exact (f.band n).2.le
    simpa only [one_mul, mul_assoc] using h.mul_const B)
  thin := by
    refine iter ?_ tendsto_const_nhds
    intro n
    change Tendsto (fun m => (r n)⁻¹ * e.η (n,m)) _ _
    simpa using (slim n).const_mul (r n)⁻¹
  tight g hg u := by
    apply (S.eventually_prod).mpr
    refine .of_forall fun n => ?_
    have h : Tendsto (fun m => (f.sample n).1 + e.η (n,m) • u) S.f
        (𝓝 (f.sample n).1) := by
      simpa using ((slim n).smul_const u).const_add (f.sample n).1
    exact (h.eventually (hg _ (f.mem n))).mono fun _ hm => ⟨f.mem _, hm⟩

lemma wide {B} (hB : 0 < B) : e.zoom.Wide K f.y (f.b B) :=
  (f.aim hB).wide o.valid e.slim ⟨_, (f.b_small B).eventually (ge_mem_nhds zero_lt_one)⟩

lemma exists_good [Fintype ι] (o : Venue K)
    (p : ((ι → ℝ) × ℝ) → Prop) (hp : ∀ᵐ x ∂volume, p x) :
    ∃ f : Flight o, ∀ n, p (f.sample n) := by
  have aux (n) : ∃ᵐ x : (ι → ℝ) × ℝ ∂volume, x.1 ∈ K ∧
      r n • o.z ≤ x.1 ∧ x.1 ≤ (r n * (1 + δ n)) • o.z ∧
      x.2 ∈ Ioo (r n * (1-δ n)) (r n) := by
    have hlo := mul_lt_of_lt_one_right (r_pos n) (sub_lt_self 1 (δ_pos n))
    have hhi : r n < r n * (1 + δ n) := by
      simpa using mul_lt_mul_of_pos_left (lt_add_of_pos_right (a := (1:ℝ)) (δ_pos n)) (r_pos n)
    obtain ⟨u, hu1, hu2⟩ := exists_between hlo
    obtain ⟨b, hb1, hb2⟩ := exists_between hhi
    obtain ⟨a, ha, hab⟩ := exists_between hb1
    obtain ⟨z, hz, hz1, hz2⟩ := o.valid.between o.hz ((r_pos _).trans hb1) hab
    let q := (z, u)
    apply frequently_ae_iff.mpr
    refine (volume.measure_pos_of_mem_nhds (x := q) ?_).ne'
    have ev (i) : ∀ᶠ x in 𝓝 q,
        r n * o.z i ≤ x.1 i ∧ x.1 i ≤ (r n * (1+δ n)) * o.z i :=
      (((continuous_apply i).comp continuous_fst).tendsto q).eventually
        (Icc_mem_nhds
          ((mul_lt_mul_of_pos_right ha (o.pos i)).trans_le (hz1 i))
          ((hz2 i).trans_lt (mul_lt_mul_of_pos_right hb2 (o.pos i))))
    filter_upwards [(continuous_fst.tendsto q) (o.valid.isOpen.mem_nhds hz),
      eventually_all.mpr ev, (continuous_snd.tendsto q) (Ioo_mem_nhds hu1 hu2)]
      with x hx hx' hx''
    exact ⟨hx, fun i => (hx' i).1, fun i => (hx' i).2, hx''⟩
  choose sample hs using fun n => ((aux n).and_eventually hp).exists
  exact ⟨⟨sample, fun n => (hs n).1.1, fun n => (hs n).1.2.1, fun n => (hs n).1.2.2.1,
    fun n => (hs n).1.2.2.2⟩, fun n => (hs n).2⟩

def standard [Fintype ι] (o : Venue K) : Flight o :=
  (exists_good o (fun _ => True) (.of_forall fun _ => trivial)).choose

end Flight

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
