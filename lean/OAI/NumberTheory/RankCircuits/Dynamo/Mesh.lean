/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Picker

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {I K : NSA.Obj.{0}}

def Mesh (i : ℕ) (R : I → I → Prop) : Prop :=
  ∃ g : HFinset I, (HFinset.card g : ℝˢ) ≼ₐ[chip (i+1)] 1 ∧ ∀ x, ∃ y ∈ g, R x y

namespace Mesh

variable {i : ℕ} {R : I → I → Prop} {T : K → K → Prop}

theorem prod (p : Mesh i R) (q : Mesh i T) :
    Mesh i (fun x y : I ×ᵢ K => R (ifst x) (ifst y) ∧ T (isnd x) (isnd y)) := by
  obtain ⟨g,b,h⟩ := p
  obtain ⟨k,d,l⟩ := q
  let u : HFinset (I ×ᵢ K) := ★(g ×ˢ k)
  refine ⟨u,?_,?_⟩
  · have e : HFinset.card u = HFinset.card g * HFinset.card k := by
      unfold u; standardize; simp
    rw [e,hnatCast_mul]; trop
  intro x
  obtain ⟨a,ea,ra⟩ := h (ifst x)
  obtain ⟨c,ec,tc⟩ := l (isnd x)
  exact ⟨ipair a c, by unfold u; standardize with ea ec; simp [ea,ec], by simp [ra,tc]⟩

open Classical in
theorem lift (p : Mesh i R) (decode : I ⟶ᵢ K)
    (h : ∀ x, ∃ a, ∀ b, R a b → T x (decode b)) : Mesh i T := by

  obtain ⟨g,c,r⟩ := p
  let k : HFinset K := ★(g.image decode)
  refine ⟨k,?_,?_⟩
  · have e : HFinset.card k ≤ HFinset.card g := by
      unfold k; standardize; exact Finset.card_image_le
    xrtrop +cash
  intro x
  obtain ⟨a,t⟩ := h x
  obtain ⟨b,s,rb⟩ := r a
  exact ⟨decode b,by unfold k; standardize with s; exact Finset.mem_image_of_mem _ s,
    t b rb⟩

theorem picker (p : Mesh i R) {j} (g : i+2 < j) {a : Bay}
    (f : Bay → I → 𝕜) (l : Legal f) (cf : Code f)
    (bounds : ∀ b, a.Basin j b → ∀ x, 0 ≤ f b x ∧ f b x ≤ rQ i)
    (approx : ∀ b, a.Basin j b → ∀ x y, R x y → f b x =ₐ[rQ i] f b y)
    (step : ∀ b, a.Basin j b → ∀ c, a.Basin j c → b.Step c → ∀ x, f c x ≤ₐ[rQ j] f b x) :
    ∃ b : Bay, (∀ c, b.Basin i c → a.Basin j c) ∧
      (∀ c, b.Basin i c → ∀ d, b.Basin i d → ∀ x, f c x =ₐ[rQ i] f d x) := by
  obtain ⟨k,c,r⟩ := p
  refine pick g f l cf bounds k c ?_ step
  intro x
  obtain ⟨y,s,h⟩ := r x
  exact ⟨y,s,fun b e => approx _ e x y h⟩


private theorem rounded {N : ℕ} (p : 0 < N) {H : ℝ} (u : 0 < H) :
    ∃ g : Finset ℝ, g.card ≤ N+1 ∧ ∀ x, |x| ≤ H → ∃ y ∈ g, |x-y| ≤ 2*H/N := by
  let δ := 2*H/N
  refine ⟨(Finset.range (N+1)).image (fun j : ℕ => j * δ - H),
    Finset.card_image_le.trans (by simp),?_⟩
  intro x b
  have n : 0 < (N : ℝ) := by positivity
  let z := (x+H)/δ
  let j := ⌊z⌋₊
  have k : (j : ℝ) ≤ z := Nat.floor_le (by cash)
  have t : z < (j : ℝ) + 1 := Nat.lt_floor_add_one z
  have h : j ≤ N := by exact_mod_cast (show (j:ℝ) ≤ N by cash)
  have dp : 0 < δ := by positivity
  have e : z * δ = x+H := by cash only [dp]
  exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le h)),by
    change |x - ((j:ℝ) * δ - H)| ≤ δ
    cash -zeta only [k,t,dp,e]⟩

end Mesh

def delta (i : ℕ) := 2 * horizon / chip (i+1)

@[trop_trigger delta] theorem delta_floor (i) : 1 / Q 300000 ≤ delta i := by
  unfold delta; trop

theorem delta_small (i) : ρ (delta i) ≺ₐ[rQ i] 1 ∧ 0 ≤ delta i ∧ delta i ≤ 1 := by
  have h : W ≼ₐ[chip i] 1 := by
    rcases Nat.eq_zero_or_pos i with e|p
    · rw [e]; trop
    trop [show W ≼ₐ[chip 0] 1 by trop,chip_gap p]
  xrtrop [chip_gap (show i < i+1 by omega)] unfold [rQ,delta]

theorem timeMesh (i) : Mesh i (fun x y : ℝˢ => |clipTime x - clipTime y| ≤ delta i) := by

  let n := chipN (i+1)
  obtain ⟨g,c,r⟩ : ∃ g : HFinset (fixed ℝ), HFinset.card g ≤ n+1 ∧
      ∀ x, |x| ≤ horizon → ∃ y ∈ g, |x-y| ≤ 2*horizon/n := by
    have p : 0 < n := chipN_pos _
    have u : 0 < horizon := by trop
    standardize with p u
    exact Mesh.rounded p u
  refine ⟨g, by xrtrop +cash, ?_⟩
  intro x
  obtain ⟨y,s,h⟩ := r _ (clipTime_le x)
  change |clipTime x - y| ≤ delta i at h
  exact ⟨y,s,by cash unfold [clipTime]⟩

end OAI.NumberTheory.RankCircuits.Dynamo
