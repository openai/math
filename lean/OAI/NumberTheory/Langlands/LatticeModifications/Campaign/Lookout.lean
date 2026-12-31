module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Tail

/-!
# Toll bridge — finite detector from lag

For a given aspiration h over baseline g, one may test pressure up
to a small gap (after small lowering) by testing coverage at a **finite**
set of good bills. The same list works for every surface with suitably
uniform lag criterion and cost bounds.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

open Filter Topology Set

variable {I : Type*} {S : I → Type*} {U : UFrame I}
  {X D : Type} {A : Type*}

open Sampling

variable {J F : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
  {G : Plaques J D}

variable [SMul J X]
variable [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
  {P : Surface (U.Sky S) A} {W : Wharf P X D F}
  {p : Port G X F}


/-- Detector list. -/
structure Lookout (X D F : Type) where
  watch : Finset (Bill X D F)
  R : ℝ
  pos : 0 < R

/-- Supply with control on bad area. -/
def Port.Looped (p : Port G X F) (area : F → ℝ) (good : Bill X D F → Prop) (r : ℕ) :=
  ∃ wt ω ok, (∀ x : X, (1 : J) • x = x) ∧
    p.booth.Sellable p.depth wt r ω ∧
    (∀ b, ok b → p.honest b) ∧
    ∀ c, Canvas p.booth p.bounded wt area ok good c

namespace Lookout
variable (l : Lookout X D F)

structure Ready (p : Port G X F) (good : Bill X D F → Prop) : Prop where
  honest : ∀ b ∈ l.watch, p.honest b
  good : ∀ b ∈ l.watch, good b
  sel : ∀ b ∈ l.watch, b.sel.Nonempty

def Accepts (W : Wharf P X D F) (h g : D → X → ℝ) (δ : ℝ) (a : A) :=
  ∀ b ∈ l.watch, ∀ z ∈ b.sel,
    max (g z b.x) 0 < h z b.x →
    P.Covers a (W.pole b l.R) (fun _ => h z b.x - δ)


/-- Certificate for uniform use. -/
def Alert (p : Port G X F) (area : F → ℝ) (r : ℕ) (K H T ε μ : ℝ) :=
  0 ≤ H ∧
  ∃ ξ c d j M, p.Cleared μ ξ c d j M ∧ d ≤ l.R ∧ T*j*l.R ≤ μ/2 ∧
    ∃ keep : M.Id → Prop, (∀ i, keep i → M i ∈ l.watch) ∧
      ∃ cap, H * (K * (H / l.R)^r * cap) ≤ ε ∧
        Exceptions (fun i => area (M i).foot) keep cap

variable {l} {area : F → ℝ} {r : ℕ} {K H T ε μ : ℝ}

lemma Alert.rescue (alert : l.Alert p area r K H T ε μ)
    {h g : D → X → ℝ} (high : ∀ z x, h z x ≤ H) {t : ℝ} (low : t ≤ T)
    (bank : W.Bankable p area r K)
    (tuned : W.Tuned p h g t ε μ)
    {a : A} (ha : W.registry.Strikes P a g) (acc : l.Accepts W h g (μ/2) a) :
    ∃ b ≥ a, W.registry.Strikes P b (fun z x => h z x - ε) ∧ gap b a ≤ ε := by
  obtain ⟨hH,_,_,_,_,_,cM,dl,lag,keep,kept,cap,small,exc⟩ := alert
  have sl : t * _ * l.R ≤ μ/2 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right low cM.j_pos.le) l.pos.le).trans lag

  obtain ⟨b,hb,s,cost⟩ := tuned.rescue bank cM dl hH
    (fun z x => by linarith [high z x,cM.μ_pos]) keep exc a ha
    (fun i k _ hz act => (acc _ (kept i k) _ hz act).down fun _ _ => by linarith)
  exact ⟨b,hb,s,cost.trans small⟩

lemma Alert.use (alert : l.Alert p area r K H T ε μ)
    (he : 0 ≤ ε)
    {h g : D → X → ℝ} (high : ∀ z x, h z x ≤ H) {t : ℝ} (low : t ≤ T)
    (bank : W.Bankable p area r K)
    (rich : P.Rich (W.registry.country U))
    (tuned : W.Tuned p h g t ε μ)
    {a : A} (ha : W.registry.Strikes P a g) (acc : l.Accepts W h g (μ/2) a) :
    gap (lower ε (W.registry.bid P h)) a ≤ ε := by
  obtain ⟨b,-,s,cost⟩ := alert.rescue high low bank tuned ha acc
  exact (gap_mono_left ((Registry.lower_bid_le rich ⟨H,high⟩ he).mpr s) a).trans cost

end Lookout

lemma Budget.trim {ι : Type*} {fee : ι → ℝ} {cap bad δ : ℝ}
    (budget : Budget fee cap) {good : ι → Prop}
    (exc : Exceptions fee good bad) (margin : bad < δ) :
    ∃ s : Finset ι, (∀ i ∈ s, good i) ∧ Exceptions fee (· ∈ s) δ := by
  classical
  let costs := range fun s : Finset ι => ∑ i ∈ s, fee i
  have bd : BddAbove costs := ⟨cap, by rintro _ ⟨s,rfl⟩; exact budget s⟩

  obtain ⟨_,⟨s,rfl⟩,hs⟩ := exists_lt_of_lt_csSup (s := costs) (range_nonempty _)
    (sub_lt_self (sSup costs) (sub_pos.mpr margin))
  refine ⟨s.filter good, fun _ h => (Finset.mem_filter.mp h).2, ?_⟩
  intro t disj
  have e := le_csSup bd (mem_range_self (t ∪ s.filter good))
  rw [Finset.sum_union (Finset.disjoint_left.mpr (fun _ h h' => disj _ h h'))] at e
  have b := exc (s.filter (fun i => ¬good i)) (fun i h => (Finset.mem_filter.mp h).2)
  linarith [Finset.sum_filter_add_sum_filter_not s good fee]


namespace Port

lemma Looped.spot {area : F → ℝ} {r : ℕ} {good : Bill X D F → Prop}
    (loop : p.Looped area good r) {H ε μ : ℝ} (hH : 0 ≤ H)
    (he : 0 < ε) (hm : 0 < μ) (K T C : ℝ) :
    ∃ l : Lookout X D F, C ≤ l.R ∧ l.Ready p good ∧ l.Alert p area r K H T ε μ := by
  classical
  obtain ⟨wt,ω,ok,one,sell,hon,canvas⟩ := loop
  obtain ⟨c,d,hc,cd,cv,dv,sold⟩ := sell μ hm 1 zero_lt_one μ⁻¹
  let R := max C d
  have rp : 0 < R := (((inv_pos.mpr hm).trans hc).trans cd).trans_le (le_max_right ..)
  obtain ⟨cap,cp,small⟩ : ∃ cap > 0, H * (K * (H / R)^r * cap) ≤ ε := by
    apply Eventually.exists (f := 𝓝[>] (0 : ℝ))
    have cont : Continuous fun cap => H * (K * (H / R)^r * cap) := by fun_prop
    exact eventually_mem_nhdsWithin.and
      (cont.continuousWithinAt.eventually (ge_mem_nhds (by simpa)))
  have smallLag : ∀ᶠ j in 𝓝[>] (0 : ℝ), T*j*R ≤ μ/2 := by
    have cont : Continuous fun j => T*j*R := by fun_prop
    exact cont.continuousWithinAt.eventually (ge_mem_nhds (by simpa))
  obtain ⟨j,jp,js,sl⟩ := (eventually_mem_nhdsWithin.and (sold.and smallLag)).exists
  obtain ⟨M,o⟩ := dispatch_of_canvas one (canvas c) js jp (lt_add_one _) (half_pos cp)

  have cM : p.Cleared μ μ c d j M :=
    ⟨hm,le_rfl,hc.le,cd,cv,dv,jp,o.dispatch,o.safe,o.sel,fun i => hon _ (o.ok' i)⟩
  obtain ⟨s,G,ex⟩ := o.cost.trim o.exceptions (half_lt_self cp)
  refine ⟨⟨s.image M,R,rp⟩, le_max_left .., ?_, hH,_,_,_,_,_,cM,le_max_right ..,sl,
    (· ∈ s),fun i hi => Finset.mem_image_of_mem _ hi,cap,small,ex⟩
  constructor <;> intro _ hb <;> obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
  exacts [cM.honest i,G i hi,cM.sel i]

end Port
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
