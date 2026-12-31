module

public import OAI.RepresentationTheory.Langlands.SCusp.Discord
public import OAI.RepresentationTheory.Langlands.SCusp.Hoist
public import OAI.RepresentationTheory.Langlands.SCusp.Vanish

/-!
# Crossing the hoist walls
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open IsLocalRing

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n : Type} [Fintype n] [DecidableEq n]

open ResidueMatrix Filter Topology

namespace Hoist

section
variable {k : Type} [Field k]

def kick (A : M n k) (h : A*A = 0) : GP n k where
  val := 1+A
  inv := 1-A
  val_inv := by simp [mul_sub,add_mul,h]
  inv_val := by simp [sub_mul,mul_add,h]

end

variable {b : n → Bool} {w : n → ℝ} {s t : ℝ}

lemma lift (hs : 0 ≤ s) {X : M n (resField K)} (hl : Lower b X)
    (hx : Graded (slot (hoist b w s)) 0 X) :
    ∃ g ∈ shed (K := K) w, Film (hoist b w s) (hoist b w s) 0 g.val (1+X) := by
  obtain ⟨A,ha,e⟩ := lift_ready (t := 0) (show Ready _ 0 X by rwa [Ready,AddCircle.coe_zero])
  have la : Lower b A := fun i j h => hl _ _ fun k => h (e i j k)
  have hk : Clears w w 0 A := by
    refine clears_iff.mpr fun i j => ?_
    by_cases h : A i j = 0
    · rw [h,norm_zero]; exact (radius_pos K _).le
    · refine (ha i j).le.trans ((radius_anti K).antitone ?_)
      simpa [rest] using rising (w := w) (t := 0) (la i j h).le hs
  obtain ⟨_,hk⟩ := hk
  exact ⟨kick A (la.zero_mul la),
    ⟨(Film.one.add hk).clears,(Film.one.sub hk).clears⟩,Film.one.add ha⟩

variable {Y : M n (resField K)} {π : SmRep (GP n K)}
    {v : π} {p : Pulse (resField K)}

lemma across (hf : Fork b Y) (hy : Ready w (-t) Y)
    (ht : 0 < t) {r : ℝ} (hr : r ≤ s) (hs : 0 ≤ s)
    (hn : Near K (hoist b w s) t (hoist b w r) t)
    (hv : Ringing p (hoist b w r) t Y v)
    (l : π →ₗ[ℂ] ℂ) (hl : l v ≠ 0) :
    ∃ c ∈ shed w, ∃ v', Ringing p (hoist b w s) t Y v' ∧ l (π.ρ c v') ≠ 0 := by
  have k : StrictFixed (hoist b w s) t v := fun _ hg => hv.strict (hn.forward hg)
  obtain ⟨Z,hZ⟩ := Dapple.extracted ht p k l hl
  have lo := lower hf hy ht hr hv k Z (fun h => hZ (h ▸ map_zero _))
  obtain ⟨X,hX,lX,e⟩ := hf.lift (ready hf hy) Z.property lo
  obtain ⟨g,hg,fg⟩ := lift hs hX lX
  let u := kick X (hX.zero_mul hX)
  have : inFrame u Z.val = Y := by
    unfold inFrame
    rw [show Z.val * u.val = u.val * Y from e.symm, ← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨g,hg,_, this ▸ (Dapple.beam_eigen ht p k Z).frame (u := u) fg,?_⟩
  rwa [← π.ρ_mul,mul_inv_cancel,π.ρ_one]

end Hoist

/-- Coinvariants vanish on (at least a subgroup of) every rectangular radical. -/
def Hollow (π : SmRep (GP n K)) : Prop :=
  ∀ b : n → Bool, (∃ i, b i = false) → (∃ i, b i = true) →
    ∃ U, Vanishes π U ∧ ∀ g ∈ U, ∀ i j, (g.val - 1) i j ≠ 0 → b i < b j

namespace Hoist

variable {b : n → Bool} {w : n → ℝ} {t : ℝ}

lemma exhaust (g : GP n K)
    (h : ∀ i j, (g.val - 1) i j ≠ 0 → b i < b j) :
    ∀ᶠ s in atTop, Leap (hoist b w s) t g 0 := by
  simp only [Leap, stricter_iff,eventually_all]
  intro i j
  by_cases hn : (g.val - 1) i j = 0
  · exact .of_forall fun s => by rw [hn,norm_zero]; exact radius_pos K _
  · obtain ⟨m,hm⟩ := exists_radius hn
    filter_upwards [eventually_gt_atTop (cost w w t i j - m)] with s hs
    rw [hm,falling (h i j hn), (radius_anti K).lt_iff_gt]
    linarith

lemma deny {Y : M n (resField K)} {π : SmRep (GP n K)} {p : Pulse (resField K)}
    (hu : π.Unitarizable) (hh : Hollow π)
    (ht : 0 < t) (hy : Occurs π p w t Y) : ¬ Fork b Y := by
  intro hf
  obtain ⟨U,hU,e⟩ := hh b hf.falseSide hf.trueSide
  obtain ⟨hy,v,hv,h⟩ := hy
  let R (s) : Set π := {v | Ringing p (hoist b w s) t Y v}
  have h0 : v ∈ R 0 := by simpa [R,rest] using h
  apply hv
  refine hU.sliding hu _ (compact_shed w) R ?_ ?_ ?_ v h0
  · intro g hg
    filter_upwards [exhaust (w := w) (t := t) g (e g hg)] with s hs
    exact fun _ hv => Ringing.strict hv hs
  · intro s _
    filter_upwards [(nearby (K := K) b w s t).filter_mono nhdsWithin_le_nhds]
      with r hr
    exact fun _ hv => press hf hr hv
  · intro s hs
    filter_upwards [(nearby (K := K) b w s t).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r hr hrs
    exact fun _ hv => across hf hy ht (le_of_lt hrs) hs hr hv

end Hoist

lemma Occurs.joint {Y : M n (resField K)} {π : SmRep (GP n K)} {p : Pulse (resField K)}
    {w : n → ℝ} {t : ℝ}
    (hy : Occurs π p w t Y) (hu : π.Unitarizable) (hh : Hollow π)
    (ht : 0 < t) : Joint (slot w) Y :=
  fun _ hg _ => Hoist.deny hu hh ht (hy.frame hg)

end OAI.RepresentationTheory.Langlands.SCusp
