module
public import OAI.NumberTheory.RankCircuits.Dynamo.ArcLaw

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

/-- Interpolation upper bound across an overlap:
central value c, left comfortably bounded by x at distance a,
right y at distance b. -/
def Across (a b : ℕˢ) (c x y : 𝕜) :=
  ∀ (D u : 𝕜), x ≤ D - u * rn a → y ≤ D + u * rn b →
    c ≤ D + (rn a + rn b)^2 * (|u| * drift)

theorem Across.cap {a b c x y D} (h : Across a b c x y) (l : x ≤ D) (r : y ≤ D) : c ≤ D := by
  simpa using h D 0 (by simpa) (by simpa)

namespace Voice
variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)

variable {e : Template} {K : ℕˢ} (h : Short e) (s : Size K) (t : ℝˢ)
include h s

private theorem window {i a b : ℕˢ} (l : a ≤ i) (r : i+b ≤ K) :
    ∃ f, v.ArcLaw (a+b) (t+a*tick) f ∧
      f a = v.guess e K i t ∧
      f 0 = v.guess e K (i-a) (t+a*tick) ∧
      f (a+b) = v.guess e K (i+b) (t-b*tick) := by
  have k : i ≤ K := by xrtrop +cash
  have z := (v.law h s (t+i*tick) k).subarc (show i-a+(a+b) ≤ K by xrtrop +cash)
  have time : t+i*tick - ((i-a:ℕˢ):ℝˢ)*tick = t+a*tick := by xrtrop +cash
  rw [time] at z
  refine ⟨_,z,?_,?_,?_⟩

  · rw [tsub_add_cancel_of_le l, v.segment_guess h s _ k k, add_sub_cancel_right]
  · rw [add_zero,v.segment_guess h s _ k (show i-a ≤ K by xrtrop +cash),time]
  rw [← add_assoc,tsub_add_cancel_of_le l,v.segment_guess h s _ k r,
    show t+i*tick - ((i+b:ℕˢ):ℝˢ)*tick = t-b*tick by push_cast; ring]

theorem overlap {z : Template} {L} (hz : Short z) (q : Size L)
    {i j a b} (il : a ≤ i) (ir : i+b ≤ K) (jl : a ≤ j) (jr : j+b ≤ L) :
    Across a b
      ((v.guess e K i t).d (v.guess z L j t))
      ((v.guess e K (i-a) (t+a*tick)).d (v.guess z L (j-a) (t+a*tick)))
      ((v.guess e K (i+b) (t-b*tick)).d (v.guess z L (j+b) (t-b*tick))) := by
  obtain ⟨f,hf,c,l,r⟩ := v.window h s t il ir
  obtain ⟨g,hg,c',l',r'⟩ := v.window hz q t jl jr
  rw [← c,← c',← l,← l',← r,← r']
  intro D u x y
  have p : a+b ≤ spanMax := by xrtrop +cash [s.2]
  have add : rn (a+b) = rn a + rn b := by xrtrop +cash only [p]
  have w := hf.compare hg p (u:=u) x (by cash) (show a ≤ a+b by xrtrop +cash)
  rwa [add,sub_add_cancel] at w

theorem same_interval {z : Template} (hz : Short z) {i} (k : i ≤ K) :
    Across i (K-i)
      ((v.guess e K i t).d (v.guess z K i t))
      ((v.knot e (t+i*tick)).d (v.knot z (t+i*tick)))
      ((v.knot e (t-((K-i:ℕˢ):ℝˢ)*tick)).d (v.knot z (t-((K-i:ℕˢ):ℝˢ)*tick))) := by
  have r : i+(K-i) = K := by xrtrop +cash
  simpa [r] using v.overlap h s t hz s le_rfl r.le le_rfl r.le

theorem ordered {i j} (d : i ≤ j) (k : j ≤ K) :
    Across i (K-j)
      ((v.guess e K i t).d (v.guess e K j t))
      (v.defect e K (j-i) (t+i*tick))
      (v.defect e K (i+(K-j)) (t-((K-j:ℕˢ):ℝˢ)*tick)) := by
  have r : j+(K-j) = K := by xrtrop +cash
  have a := v.overlap h s t h s (le_refl i)
    (show i+(K-j) ≤ K by xrtrop +cash) d r.le
  rw [tsub_self,r,guess_left,guess_right,Pt.d_comm (v.guess _ _ (i+_) _)] at a
  exact a

end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
