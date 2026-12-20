module
public import OAI.NumberTheory.RankCircuits.Dynamo.Power.Refine
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth
set_option synthInstance.maxSize 4096
namespace Power
set_option autoImplicit false
variable {g : Scale} {A : Arena g}
variable {V : A.Obj}

variable {b : g.R}

theorem simple_seg (X Y Z : V.Pt) {t} (l : 0 ≤ t) (u : t ≤ 1) :
    (X.seg Y t).d Z ^ 2 ≤ (1-t)*X.d Z ^ 2 + t*Y.d Z ^ 2 := by
  simpa using X.d_seg_diag_sq Y Z Z l u

/-- Get a running average by minted path, then telescope.
Used for taking descent steps for a sum. -/
theorem mean [A.BoxStock] {I : NSA.Obj.{3}} {n : ℕˢ} [g.Small (HFin n)]
    (p : 0 < n) (h : 0 ≤ b)
    (X : I ×ᵢ HFin n → Ball V b) (hx : Richly X) :
    ∃ Y : I → Ball V b, Richly Y ∧ ∀ i z,
      g.res n * (Y i).1.d z ^ 2 ≤ Scale.sum (fun j => (X (ipair i j)).1.d z ^ 2) := by
  obtain ⟨s,e⟩ : ∃ s : fixed ℕ ⟶ᵢ HFin n, ∀ j, s (hval j) = j := by
    standardize with p
    refine ⟨fun k => ⟨min k (n-1),lt_of_le_of_lt (min_le_right ..) ?_⟩,?_⟩
    · exact Nat.sub_lt p (by decide : 0 < 1)
    · intro j; apply Fin.ext; dsimp; omega
  have m := g.small_mod (HFin n)
  rw [hcard_hFin] at m
  let v (k : ℕˢ) := min (k:ℝˢ) n
  have vm (k) : 0 ≤ v k ∧ g.Mod (v k) := by unfold v; trop
  let N k := g.res' (v k) (vm k).2
  have nz (k) : 0 ≤ N k := by unfold N Scale.res'; rtrop [(vm k).1,(vm k).2]
  have l : Legal N := by unfold N v; legal
  let t (j : HFin n) := Scale.invNZ (N (hval j) + 1) (by cash [nz (hval j)])
  have lt : Legal t := by unfold t; legal
  let step i (k : ℕˢ) (x : Ball V b) : Ball V b :=
    ⟨_,x.property.seg (X (ipair i (s k))).property (t (s k))⟩
  obtain ⟨y,hy,_,stepEq⟩ := (minted (V:=V) I h).path (fun _ => ⟨0,Pt.box_zero h⟩)
    (by rich) (fun i k x y => y = step i k x) (by
      intro J u a k d x r
      refine ⟨fun j => step (u j) (k j) (x j),?_,fun _ => rfl⟩
      unfold step; rich)
  refine ⟨fun i => y i n, ?_, fun i z => ?_⟩
  · simpa using hy.pull (fun i => ipair i n)
  dsimp only
  have ly : Legal (y i) := by
    let Y (q : I ×ᵢ fixed ℕ) := y (ifst q) (isnd q)
    have : Legal Y := hy.legal
    simpa [Y] using (show Legal (fun k => Y (ipair i k)) by legal)
  have := hx.legal
  have N0 : N 0 = 0 := by
    simp [N,v,Scale.res']
    rw [min_eq_left (by trop),Scale.res_zero]
  have Nn : N n = g.res n := by simp [N,v,Scale.res']
  have bnd : Legal (fun k => N k * (y i k).1.d z ^ 2) := by legal
  have eq := bnd.sum_step n
  rw [Nn,N0,zero_mul,sub_zero] at eq
  rw [← eq]
  refine Scale.sum_mono (by legal) (by legal) ?_
  intro j
  have eN : N (hval j + 1) = N (hval j)+1 := by
    have d : v (hval j+1) = v (hval j)+1 := by
      unfold v; standardize; norm_cast; omega
    unfold N Scale.res'
    rtrop only [d, (vm (hval j)).2]
  rw [stepEq,eN]
  simp only [step,t,e]
  unfold Scale.invNZ
  have := nz (hval j)
  cash -zeta only [this,
    simple_seg (y i (hval j)).1 (X (ipair i j)).1 z (t:=(N (hval j)+1)⁻¹)
      (by cash -zeta only [this]) (by cash -zeta only [this])]

end Power
end OAI.NumberTheory.RankCircuits.Arena
