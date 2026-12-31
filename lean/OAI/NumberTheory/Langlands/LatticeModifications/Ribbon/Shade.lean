module
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Lead
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.ContactDefs
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Contact
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width

public import OAI.NumberTheory.Langlands.LatticeModifications.StencilForm
public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Charge

/-!
# Extracting a power of the fee in every contact coefficient
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

variable {X : Type*} [TopologicalSpace X]

/-- f is c times some continuous function. -/
def Has (c f : X → ℝ) : Prop :=
  ∃ g, Continuous g ∧ ∀ x, f x = c x * g x

namespace Has

variable {c f g : X → ℝ}

lemma zero : Has c (fun _ => 0) :=
  ⟨fun _ => 0,continuous_const,fun _ => (mul_zero _).symm⟩

lemma of_zero (h : ∀ x, f x = 0) : Has c f :=
  ⟨fun _ => 0,continuous_const,fun x => (h x).trans (mul_zero _).symm⟩

lemma add (h : Has c f) (k : Has c g) : Has c (fun x => f x + g x) := by
  obtain ⟨a,ha,fa⟩ := h
  obtain ⟨b,hb,gb⟩ := k
  exact ⟨_,ha.add hb,fun x => by dsimp; rw [mul_add,fa,gb]⟩

lemma mul_left (h : Has c f) (k : Continuous g) : Has c (fun x => g x * f x) := by
  obtain ⟨a,ha,fa⟩ := h
  exact ⟨_,k.mul ha,fun x => by dsimp; rw [fa,mul_left_comm]⟩

lemma congr (h : Has c f) (eq : ∀ x, g x = f x) : Has c g := by
  rwa [funext eq]

lemma sum {ι : Type*} (s : Finset ι) {f : ι → X → ℝ} (h : ∀ i ∈ s, Has c (f i)) :
    Has c (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h i <| Finset.mem_insert_self ..)
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end Has

variable {d m : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {F : StencilForm d (V × ℝ)}
  {y : X → V} {z : X → ℝ}

private lemma raise
    (tan : ∀ ls : List V, d < ls.length + m →
      ∀ ks, F.table (ls.map (fun x => (x,0)) ++ ks) = 0)
    (hy : Continuous y) (hz : Continuous z)
    (n : ℕ) (hs : List (X → V)) (hh : ∀ f ∈ hs, Continuous f) (k : ℕ) :
    Has (fun x => z x ^ m) (fun x =>
      z x ^ k *
        F.table (List.replicate n (y x,z x) ++
          hs.map (fun f => (f x,0)) ++ List.replicate k (0,1))) := by
  induction n generalizing hs k with
  | zero =>
    simp only [List.replicate_zero,List.nil_append]
    rcases lt_or_ge k m with klt|kge
    · refine Has.of_zero fun x => ?_
      by_cases e : hs.length + k = d

      · have t := tan (hs.map (· x)) (by rw [List.length_map]; omega)
        simp only [List.map_map,Function.comp_def] at t
        rw [t,mul_zero]
      rw [F.vanish (by simpa),mul_zero]
    · have ct := F.continuous_table (hs.map (fun f x => (f x, 0))) (by
        intro g hg
        obtain ⟨f,hf,rfl⟩ := List.mem_map.1 hg
        exact (hh f hf).prodMk continuous_const) (List.replicate k (0,1))
      simp only [List.map_map,Function.comp_def] at ct
      exact ⟨_,(hz.pow (k-m)).mul ct,
        fun x => by dsimp; rw [← mul_assoc,← pow_add,Nat.add_sub_of_le kge]⟩
  | succ n ih =>
    have h₁ := ih (y::hs) (by simpa using And.intro hy hh) k
    have h₂ := ih hs hh (k+1)
    refine (h₁.add h₂).congr (fun x => ?_)
    simp only [List.replicate_succ,List.map_cons,List.append_assoc,List.cons_append]
    have eq : (y x,z x) = (y x,0) + z x • ((0,1) : V × ℝ) := by ext <;> simp
    nth_rw 1 [eq]
    rw [F.add,F.smul,mul_add,← F.move,
      ← List.append_assoc, ← F.move (List.replicate n _ ++ _),pow_succ, mul_assoc]
    simp only [List.append_assoc]

lemma table_factor
    (tan : ∀ ls : List V, d < ls.length + m →
      ∀ ks, F.table (ls.map (fun x => (x,0)) ++ ks) = 0)
    (hy : Continuous y) (hz : Continuous z)
    (n : ℕ) (hs : List V) :
    Has (fun x => z x ^ m) (fun x =>
      F.table (List.replicate n (y x,z x) ++ hs.map (fun t => (t,0)))) := by
  simpa [Function.comp_def] using raise tan hy hz n (hs.map (fun t _ => t)) (by simp [continuous_const]) 0

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

/-!
# Homogenization in the fees and widths
 -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open Finset Vol

variable {ι : Type*} [Fintype ι] {d : ℕ} {V : Type*}

lemma tooth_zero (n : ℕ) : tooth n 0 = 1 := by simp [tooth]

def factor (n : ι → ℕ) (s : ι → ℝ) (j : ℝ) : ℝ :=
  dp (∑ i, n i) j * ∏ i, (s i)⁻¹^(n i)

section
variable [AddCommGroup V] [Module ℝ V]
  (n : ι → ℕ) (s : ι → ℝ) (e : ι → V) (F : StencilForm d V)

lemma moment_top (x : V) :
    moment n e F x d 0 = F.vol x := by
  simp [moment,tooth_zero,slots_zero,StencilForm.vol,div_eq_inv_mul]

lemma moment_smul (x : V) (t : ℝ) (r a) :
    moment n e F (t • x) r a = t^r * moment n e F x r a := by
  rw [moment,F.replicate_smul,mul_left_comm,moment]

def shade (x : V) (j u : ℝ) : ℝ := by
  classical
  exact expansion n d s (fun r a => u^(d-r) * moment n e F x r a) j

lemma shade_zero (x : V) (j : ℝ) :
    shade n s e F x j 0 = factor n s j * F.vol x := by
  classical
  rw [shade,expansion,sum_range_succ', sum_eq_zero, zero_add]
  · simp [moment_top,factor]
  · intro q hq
    have ne : d-(d-(q+1)) ≠ 0 := by
      simp only [mem_range] at hq
      omega
    simp only [zero_pow ne,zero_mul,smul_zero,sum_const_zero]

lemma shade_scale (x : V) (j u : ℝ) :
    shade n s e F (u • x) j u = u^d * charge n s e F x j := by
  classical
  rw [shade,charge,expansion,expansion,mul_sum]
  refine sum_congr rfl (fun q hq => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun a _ => ?_)
  rw [moment_smul, ← mul_assoc, ← pow_add,Nat.sub_add_cancel (Nat.sub_le ..)]
  rw [smul_eq_mul,smul_eq_mul,mul_left_comm]

lemma shade_inv (x : V) (j : ℝ) {u : ℝ} (h : u ≠ 0) :
    u^d * charge n s e F (u⁻¹ • x) j = shade n s e F x j u := by
  rw [← shade_scale,smul_smul,mul_inv_cancel₀ h,one_smul]

end

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type*} [TopologicalSpace X] {u j : X → ℝ}
  (n : ι → ℕ) (s : ι → ℝ)

lemma shade_continuous (e : ι → V) (F : StencilForm d V) {x : X → V}
    (hx : Continuous x) (hj : Continuous j) (hu : Continuous u) :
    Continuous (fun t => shade n s e F (x t) (j t) (u t)) := by
  classical
  unfold shade expansion
  refine continuous_finsetSum _ (fun q _ => continuous_finsetSum _ (fun a _ => ?_))

  simp only [smul_eq_mul,moment]
  apply Continuous.mul
  · unfold dp; fun_prop
  apply Continuous.mul
  · fun_prop
  apply Continuous.mul
  · exact continuous_const
  simpa using F.continuous_table (List.replicate (d-q) x)
    (fun f hf => (List.mem_replicate.1 hf).2.symm ▸ hx) (slots e a)

lemma shade_has {m : ℕ} (e : ι → V) (F : StencilForm d (V × ℝ))
    (tan : ∀ ls : List V, d < ls.length + m →
      ∀ ks, F.table (ls.map (fun x => (x,0)) ++ ks) = 0)
    {x : X → V} {z : X → ℝ}
    (hx : Continuous x) (hz : Continuous z)
    (hj : Continuous j) (hu : Continuous u) :
    Has (fun t => z t ^ m)
      (fun t => shade n s (fun i => (e i,0)) F (x t,z t) (j t) (u t)) := by
  classical
  unfold shade expansion

  refine Has.sum _ (fun q _ => Has.sum _ (fun a _ => ?_))
  simp only [smul_eq_mul,moment,slots_map (fun x : V => (x,(0:ℝ)))]
  refine Has.mul_left ?_ (by unfold dp; fun_prop)
  refine Has.mul_left ?_ (hu.pow _)
  exact (table_factor tan hx hz _ _).mul_left continuous_const


lemma charge_continuous (e : ι → V) (F : StencilForm d V) {x : X → V}
    (hx : Continuous x) (hj : Continuous j) :
    Continuous (fun t => charge n s e F (x t) (j t)) := by
  refine (shade_continuous n s e F hx hj
    (continuous_const (y := (1 : ℝ)))).congr (fun t => ?_)
  simp only [← shade_inv n s e F _ _ one_ne_zero,inv_one,one_smul,one_pow,one_mul]

open Exchange.Rink

lemma charge_excLead {m : ℕ} (e : ι → V) (F : StencilForm d (V × ℝ))
    (tan : ∀ ls : List V, d < ls.length + m →
      ∀ ks, F.table (ls.map (fun x => (x,0)) ++ ks) = 0)
    (j : ℝ) :
    ExcLead d m (factor n s j) (fun x z => F.vol (x,z))
      (fun x z => charge n s (fun i => (e i,0)) F (x,z) j) := by
  obtain ⟨g,hg,eq⟩ := shade_has (X := ℝ × V × ℝ) n s e F tan continuous_snd.fst
    continuous_snd.snd (continuous_const (y := j)) continuous_fst
  refine ⟨fun u v z => g (u,v,z), hg, fun u hu x z => ?_, fun x z => ?_⟩
  · exact (shade_inv _ _ _ _ (x,z) _ hu.ne').trans (eq (u,x,z))
  · exact (eq (0,x,z)).symm.trans (shade_zero ..)

lemma clock_lead {L : Type} [Fintype L] (c : ClockData L)
    (w : c.Panel → ℝ) (hw : ∀ i, w i ≠ 0) (j : ℝ) :
    Lead c.totalDim (factor c.dim w j) c.volume
      (fun x => c.contact w x j) := by
  refine ⟨fun u x => j^c.totalDim * c.contactRed w x (u*j), ?_,
    fun u hu x => ?_, fun x => ?_⟩
  · refine continuous_const.mul <| continuous_iff_continuousAt.2 fun x =>
      c.tendsto_contactRed tendsto_const_nhds continuousAt_snd
        (continuousAt_fst.mul continuousAt_const) hw
  · dsimp only
    rw [ClockData.contact,mul_left_comm,← c.contactRed_smul,smul_smul,
      mul_inv_cancel₀ hu.ne',one_smul]
  · dsimp only
    rw [zero_mul,c.contactRed_zero,factor,dp,smul_eq_mul]
    rw [show ∑ i, c.dim i = c.totalDim from rfl]
    ring

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon
