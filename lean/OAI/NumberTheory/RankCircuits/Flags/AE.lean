module
public import OAI.NumberTheory.RankCircuits.Tally.NSA

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open Tally Growth HMeasure Filter Classical
set_option synthInstance.maxSize 1024

universe u v
variable {I : Obj.{u}} [Testable I]

def Scale.ae (G : Scale) (μ : HMeasure I) [G.ModMass μ] : Filter I where
  sets := {s | ∃ q : I → Prop, Legal q ∧
    reval μ (fun i => if q i then 0 else (1 : G.R)) ≤ 0 ∧ (∀ i, q i → i ∈ s)}
  univ_sets := ⟨fun _ => True,by legal,by simp,by simp⟩
  sets_of_superset := fun ⟨q,l,e,h⟩ k => ⟨q,l,e,fun i b => k (h i b)⟩
  inter_sets := by
    rintro _ _ ⟨q,l,e,h⟩ ⟨q',l',e',h'⟩
    refine ⟨fun i => q i ∧ q' i,by legal,?_,fun i b => ⟨h i b.1,h' i b.2⟩⟩
    refine le_trans ?_ (add_nonpos e e')
    focus_sum
    intro i
    by_cases a : q i <;> by_cases b : q' i <;> simp [a,b]

variable {G : Scale} {μ : HMeasure I} [G.ModMass μ]

theorem ae_interval {p : I → Prop} (hp : ∀ᶠ i in G.ae μ, p i)
    {f : I → G.R} (hf : Legal f) :
    (G.res (mass μ) = 0 ∧ reval μ f = 0) ∨
    (0 < G.res (mass μ) ∧ ∃ i, p i ∧ reval μ f ≤ G.res (mass μ) * f i) := by
  obtain ⟨q,l,e,h⟩ := hp
  rcases Tally.interval μ hf with k|⟨pos,x,_,_⟩
  · exact .inl k
  have : Nonempty I := ⟨x⟩
  obtain ⟨a,b⟩ := hf.exists_max
  obtain ⟨c,d⟩ := hf.exists_min
  let n := f a - f c + 1
  let g i := f i - n * (if q i then 0 else 1)
  have fg : reval μ f ≤ reval μ g := by
    unfold g
    atom_sum
    unfold n; trop +ring only [e,b c]
  rcases Tally.interval μ (f := g) (by unfold g; legal) with k|⟨_,i,_,k⟩
  · exact (pos.ne' k.1).elim
  have lo : G.res (mass μ) * f c ≤ reval μ f := by focus_sum; simpa using d
  have qi : q i := by
    by_contra z
    have : g i < f c := by unfold g; rw [ite_eq_right z]; unfold n; trop only [b i]
    exact (mul_lt_mul_of_pos_left this pos).not_ge (lo.trans (fg.trans k))
  exact .inr ⟨pos,i,h i qi, fg.trans (by simpa [g,qi] using k)⟩

instance : Attains (reval (G:=G) μ) true (fun p => ∀ᶠ i in G.ae μ, p i) where
  sure h := Eventually.of_forall h
  bound h k := ae_interval h k

theorem ae_iff_legal {p : I → Prop} (lp : Legal p) :
    (∀ᶠ i in G.ae μ, p i) ↔
      reval μ (fun i => if p i then 0 else (1 : G.R)) ≤ 0 := by
  refine ⟨fun h => ?_,fun h => ⟨p,lp,h,fun _ b => b⟩⟩
  focus_sum +full
  exact h.mono fun i hi => (ite_eq_left hi).le

theorem Scale.ae_supp (G : Scale) (μ : HMeasure I) [G.ModMass μ] :
    ∀ᶠ i in G.ae μ, i ∈ supp μ := by
  rw [ae_iff_legal (by legal)]
  focus_sum +ae; intro i h; simp [h]

theorem ae_neBot_iff : (G.ae μ).NeBot ↔ 0 < G.res (mass μ) := by
  rw [← frequently_true_iff_neBot]
  change (¬∀ᶠ _ in G.ae μ, ¬True) ↔ _
  rw [ae_iff_legal (by legal)]
  simp

instance (P : HDist I) : (G.ae (HDist.measure P)).NeBot := by simp [ae_neBot_iff]

/-! ## Detecting almost equality -/

theorem ae_tiny_of_nonneg {f : I → ℝˢ} (lf : Legal f) (p : ∀ i, 0 ≤ f i)
    (m : G.Tiny (heval μ f)) :
    ∀ᶠ i in G.ae μ, G.Tiny (f i) := by
  obtain ⟨ε,e,t⟩ := G.exists_tiny
  let b := hsqrt (heval μ f + ε)
  have n : 0 ≤ heval μ f := by focus_sum; exact p
  have B : 0 < b ∧ b*b = heval μ f + ε ∧ G.Tiny b := by unfold b; trop +ring
  let g (i) : ℝˢ := if f i ≤ b then 0 else 1
  have k : b * heval μ g ≤ heval μ f := by
    unfold g
    focus_sum; intro i
    split <;> trop [p i]
  have u : heval μ g < b :=
    lt_of_mul_lt_mul_left ((k.trans_lt (by trop)) : _ < b*b) B.1.le
  have nn : 0 ≤ heval μ g := by unfold g; focus_sum; intro; split <;> norm_num
  refine ⟨fun i => f i ≤ b,by legal,?_,fun i h => ?_⟩
  · have := reval_approx μ (g := g) (by unfold g; legal)
      (f := fun i => if f i ≤ b then 0 else (1 : G.R))
      (by intro i; unfold g; split <;> rtrop only)
    rtrop only [this,u,B,nn]
  · change G.Tiny (f i)
    trop only [B,p i,h]

theorem reval_eq_zero_iff {f : I → G.R} (lf : Legal f)
    (p : ∀ᶠ i in G.ae μ, 0 ≤ f i) :
    reval μ f = 0 ↔ ∀ᶠ i in G.ae μ, f i = 0 := by
  refine ⟨fun e => ?_,fun h => by focus_sum +full; exact h⟩
  obtain ⟨g,u⟩ := lf.approxRes
  have a : reval μ (fun i => |f i|) = reval μ f := by
    focus_sum +full
    exact p.mono fun _ hi => abs_of_nonneg hi
  have m : G.Tiny (heval μ (fun i => |g i|)) := by
    have k := reval_approx μ (g := fun i => |g i|) (f := fun i => |f i|) (by legal)
      (fun i => by rtrop only [u i])
    rw [a,e] at k; rtrop only [k]
  exact (ae_tiny_of_nonneg (by legal) (fun _ => abs_nonneg _) m).mono
    fun i h => by rtrop only [h,u i]

theorem ae_eq_of_reval_ge {f g : I → G.R} (lf : Legal f) (lg : Legal g)
    (h : ∀ᶠ i in G.ae μ, f i ≤ g i) (e : reval μ g ≤ reval μ f) :
    ∀ᶠ i in G.ae μ, f i = g i := by
  have b : reval μ f ≤ reval μ g := by focus_sum +full; exact h
  exact ((reval_eq_zero_iff (f := fun i => g i - f i) (by legal)
    (h.mono fun _ hi => sub_nonneg.mpr hi)).mp (by rw [reval_sub _ lg lf,e.antisymm b,sub_self])).mono
    fun _ hi => (sub_eq_zero.mp hi).symm

theorem ae_iff_tiny {p : I → Prop} (lp : Legal p) :
    (∀ᶠ i in G.ae μ, p i) ↔ G.Tiny (heval μ (fun i => if p i then 0 else 1)) := by
  rw [ae_iff_legal lp]
  have n : 0 ≤ reval μ (fun i => if p i then 0 else (1 : G.R)) := by
    focus_sum; intro; split <;> norm_num
  have k := reval_approx μ (f := fun i => if p i then 0 else (1 : G.R))
    (g := fun i => if p i then 0 else 1) (by legal) (by intro; split <;> rtrop only)
  constructor <;> intro h <;> rtrop only [n,k,h]

theorem ae_mono {g : Scale} [g.ModMass μ] (h : g ≤ G) :
    g.ae μ ≤ G.ae μ := by
  rintro s ⟨q,l,e,r⟩
  have m := (ae_iff_tiny l).mp ((ae_iff_legal l).mpr e)
  exact ((ae_iff_tiny (G := g) (μ := μ) l).mpr (by trop only [m,h])).mono r

end OAI.NumberTheory.RankCircuits.NSA
