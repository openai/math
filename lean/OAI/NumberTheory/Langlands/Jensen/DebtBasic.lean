module

public import OAI.NumberTheory.Langlands.Jensen.Debt
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.BLine.HarmBasic

/-! # Debt transport operations -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Jensen

open Filter BLine Rack
open scoped Topology

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {J : Type*} {F : Filter J} {U V : Set (BLine K)}

namespace Spry

variable {X Y Z : J → Type*} [∀ j, Dist (X j)] [∀ j, Dist (Y j)] [∀ j, Dist (Z j)]
  {x : ∀ j, K → X j} {y : ∀ j, K → Y j} {z : ∀ j, K → Z j}

theorem mono (hx : Spry F U x) (h : V ⊆ U) : Spry F V x where
  bound p hp := hx.bound p (h hp)
  equi t ht := hx.equi t (h ht)

theorem op₂ (hx : Spry F U x) (hy : Spry F U y)
    (h : ∀ j a b, dist (z j a) (z j b) ≤ dist (x j a) (x j b) + dist (y j a) (y j b)) :
    Spry F U z where
  bound p hp := by
    obtain ⟨s,hs,m,k⟩ := hx.bound p hp
    obtain ⟨t,ht,n,l⟩ := hy.bound p hp
    refine ⟨_, inter_mem hs ht, m+n, ?_⟩
    filter_upwards [k,l] with j kj lj b hb a ha
    exact (h j a b).trans (add_le_add (kj b hb.1 a ha.1) (lj b hb.2 a ha.2))
  equi b hb ε hε := by
    filter_upwards [hx.equi b hb (ε/2) (by positivity), hy.equi b hb (ε/2) (by positivity)] with d k l
    filter_upwards [k,l] with j kj lj
    filter_upwards [kj,lj] with a xa ya
    linarith [h j a b]

theorem of_le (hx : Spry F U x)
    (h : ∀ᶠ j in F, ∀ a b, dist (y j a) (y j b) ≤ dist (x j a) (x j b)) :
    Spry F U y where
  bound p hp := by
    obtain ⟨s,hs,m,k⟩ := hx.bound p hp
    exact ⟨s,hs,m,(k.and h).mono fun _ ⟨hj,h⟩ b hb a ha => (h a b).trans (hj b hb a ha)⟩
  equi b hb ε hε := (hx.equi b hb ε hε).mono fun _ k =>
    (k.and h).mono fun _ ⟨k,h⟩ => k.mono fun a ha => (h a b).trans ha

theorem of_le_on (hx : Spry F U x) (ho : IsOpen U)
    (h : ∀ᶠ j in F, ∀ a, pt a ∈ U → ∀ b, pt b ∈ U →
      dist (y j a) (y j b) ≤ dist (x j a) (x j b)) : Spry F U y where
  bound p hp := by
    obtain ⟨s,hs,m,k⟩ := hx.bound p hp
    exact ⟨_, inter_mem hs (ho.mem_nhds hp), m, (k.and h).mono fun _ ⟨k,h⟩ b hb a ha =>
      (h a ha.2 b hb.2).trans (k b hb.1 a ha.1)⟩
  equi b hb ε hε := by
    have nh : ∀ᶠ y in 𝓝 b, pt y ∈ U := continuous_pt.continuousAt (ho.mem_nhds hb)
    filter_upwards [hx.equi b hb ε hε, buds_fronds nh] with d k m
    filter_upwards [k,h] with j kj hj
    filter_upwards [kj,m] with a ka ha
    exact (hj a ha b hb).trans ka

end Spry

theorem Spry.const {X : J → Type*} [∀ j, MetricSpace (X j)] (x : ∀ j, X j) :
    Spry F U (fun j _ => x j) where
  bound _ _ := ⟨_, univ_mem, 0, by simp⟩
  equi _ _ _ h := by simp [h.le]

theorem RegOn.spry {X : Type*} [MetricSpace X] [Zero X] {x : K → X} (hx : RegOn U x) :
    Spry F U (fun _ => x) where
  bound p hp := by
    obtain ⟨m,s,hs,h⟩ := hx.bounded p hp
    exact ⟨s,hs,m+m,.of_forall fun _ _ hb _ ha =>
      (dist_triangle_right _ _ 0).trans (add_le_add (h ha) (h hb))⟩
  equi z hz ε hε :=
    have h : ∀ᶠ y in 𝓝 z, dist (x y) (x z) ≤ ε := (hx.cont z hz) (Metric.closedBall_mem_nhds _ hε)
    (buds_fronds h).mono fun _ hd => .of_forall fun _ => hd

section Debt

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {g : Gens S K}
  {A B : Row C} {x : K → S A} {b : K → ℝ} {m : ℝ}

theorem MarkOn.debt (hx : MarkOn S U g x) : DebtOn S U g x 0 0 :=
  fun _ h T => .mark (hx.mark h T)

theorem DebtOn.act (hx : DebtOn S U g x b m) (e : A.Iso B) :
    DebtOn S U g (fun z => S.act e (x z)) b m :=
  fun _ h T => .act (hx h T) e

theorem DebtOn.mono (hx : DebtOn S U g x b m) (h : V ⊆ U) :
    DebtOn S V g x b m := fun _ t => hx (t.trans h)

theorem DebtOn.congr (hx : DebtOn S U g x b m) {x' : K → S A}
    (h : ∀ z, pt z ∈ U → x z = x' z) : DebtOn S U g x' b m := by
  intro t ht T
  have e : (fun z : t.Sample => x z) = (fun z : t.Sample => x' z) := funext fun (z : t.Sample) => h z (ht z.2)
  rw [← e]
  exact hx ht T

theorem DebtOn.le (hx : DebtOn S U g x b m) {n} (h : m ≤ n) :
    DebtOn S U g x b n := fun _ ht T => .mono (hx ht T) h

theorem DebtOn.shift (hx : DebtOn S U g x b m) {f} (hf : HarmOn U f) :
    DebtOn S U g (fun z => BT.shift (x z) (f z)) b m :=
  fun _ ht T => .shift (hx ht T) ((T.mem_h _).mpr ⟨_, hf.mono ht, rfl⟩)

end Debt

namespace Funded

variable {C : J → Ac} [∀ j, Tensor (C j)] [∀ j, Rows (C j)]
  {S : ∀ j, LMS (C j)} {g : ∀ j, Gens (S j) K}
  {A B : ∀ j, Row (C j)} {x : ∀ j, K → S j (A j)}

theorem mark (hx : ∀ᶠ j in F, MarkOn (S j) U (g j) (x j)) (hs : Spry F U x) :
    Funded F S U g x where
  spry := hs

  debt := ⟨0,0,0,hx.mono fun _ h => h.debt, Spry.const (fun _ => 0), harmOn_const 0,
    fun _ _ => tendsto_const_nhds⟩

theorem mono (hx : Funded F S U g x) (h : V ⊆ U) : Funded F S V g x where
  spry := hx.spry.mono h
  debt :=
    let ⟨m,a,b,p,s,k,t⟩ := hx.debt
    ⟨m,a,b,p.mono fun _ e => e.mono h,s.mono h,k.mono h,fun z hz => t z (h hz)⟩

theorem act (hx : Funded F S U g x) (e : ∀ j, (A j).Iso (B j)) :
    Funded F S U g (fun j z => (S j).act (e j) (x j z)) where
  spry := hx.spry.of_le (by simp)
  debt :=
    let ⟨m,a,b,p,s,k,t⟩ := hx.debt
    ⟨m,a,b,p.mono fun j h => h.act (e j),s,k,t⟩

theorem congr (hx : Funded F S U g x) (ho : IsOpen U) {y : ∀ j, K → S j (A j)}
    (h : ∀ᶠ j in F, ∀ z, pt z ∈ U → x j z = y j z) :
    Funded F S U g y where
  spry := hx.spry.of_le_on ho (h.mono fun _ e _ ha _ hb => by rw [e _ ha, e _ hb])
  debt :=
    let ⟨m,a,b,p,s,k,t⟩ := hx.debt
    ⟨m,a,b,(p.and h).mono fun _ ⟨d,e⟩ => d.congr e,s,k,t⟩

theorem mul (hx : Funded F S U g x) {y : ∀ j, K → S j (B j)}
    (hy : Funded F S U g y) :
    Funded F S U g (fun j z => (S j).mul (x j z) (y j z)) where
  spry := hx.spry.op₂ hy.spry (fun _ _ _ => LMS.dist_mul_le ..)
  debt :=
    let ⟨m,a,b,p,s,k,t⟩ := hx.debt
    let ⟨m',a',b',p',s',k',t'⟩ := hy.debt
    ⟨m+m',a+a',b+b',(p.and p').mono fun _ ⟨d,e⟩ _ h T => .mul (d h T) (e h T),
      s.op₂ s' (fun _ _ _ => dist_add_add_le ..), k.add k', fun z hz => (t z hz).add (t' z hz)⟩

end Funded

end OAI.NumberTheory.Langlands.Jensen
