module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse.Wire.WirePair
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cone
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! # Quantitative clearance -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open Filter Topology

variable {d : ℕ}

def Cone.tight (d : ℕ) (b : ℕ) : Cone d where
  bound := (b+1 : ℝ)⁻¹
  ratio := (b : ℝ)+1
  bound_pos := by positivity
  one_le := by simp

lemma Cone.tight_lim (d) : Tendsto (fun b => (tight d b).bound) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

lemma Cone.tight_ratio (d) : Tendsto (fun b => (tight d b).ratio) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

/-- Depth ideals `{ norm < exp(-r) }`. -/
structure Shade (A : Type) [CommRing A] where
  dark : ℝ → Ideal A
  anti : Antitone dark
  root {n : ℕ} {r : ℝ} {a} : a^n ∈ dark (n*r) → a ∈ dark r

namespace Shade
variable {A B : Type} [CommRing A] [CommRing B]

def pull (s : Shade B) (f : A →+* B) : Shade A where
  dark r := Ideal.comap f (s.dark r)
  anti _ _ h := Ideal.comap_mono (s.anti h)
  root {n r a} h := s.root (n := n) (by rw [← map_pow]; exact h)

/-- Uniform localization on a family of gauges. -/
def clear (Z : Set (Shade A)) (I : Ideal A) : Prop :=
  ∀ x ∈ I, ∃ c > 0, ∀ s ∈ Z, x ∈ s.dark c

def Light (s : Shade A) (r : ℝ) (x : A) : Prop :=
  ∀ b < r, x ∈ s.dark b

variable {Z : Set (Shade A)} {I : Ideal A}

lemma clear_span {X : Set A} (hc : ∀ x ∈ X, ∃ c > 0, ∀ s ∈ Z, x ∈ s.dark c) :
    clear Z (Ideal.span X) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem => exact hc _ ‹_›
  | zero => exact ⟨1,one_pos,fun _ _ => Ideal.zero_mem _⟩
  | smul c x _ ih =>
      obtain ⟨d,hd,e⟩ := ih
      exact ⟨d,hd,fun s hs => Ideal.mul_mem_left _ _ (e s hs)⟩
  | add x y _ _ ih jh =>
      obtain ⟨c,hc,e⟩ := ih
      obtain ⟨d,hd,f⟩ := jh
      exact ⟨min c d,lt_min hc hd,fun s hs => Ideal.add_mem _
        (s.anti (min_le_left ..) (e s hs)) (s.anti (min_le_right ..) (f s hs))⟩

structure Tracks (s : Shade A) (C : Cone d) (xs ys : Fin d → A) (u : A) : Prop where
  unit : ∃ v, u * v - 1 ∈ s.dark 0
  closer {m t} (ht : C.Level m t) (i : Fin d) (hi : i.val ≤ m)
      (hx : ∀ j, j < i → s.Light (t j) (xs j)) :
    ys i - u * xs i ∈ s.dark (t i)


end Shade

open AG Shade

variable {k : Type} [CommRing k] {A : CommAlgCat.{0} k} {Z : Set (Shade A)}
    {I : Ideal A}

lemma Hasse.Wire.Follows.eventually_tracks {xs ys : Fin d → A} {u : A}
    (h : Follows I xs ys u) (hc : clear Z I) :
    ∀ᶠ b in atTop, ∀ s ∈ Z, s.Tracks (Cone.tight d b) xs ys u := by
  have hu (s) (hs : s ∈ Z) : ∃ v, u * v - 1 ∈ s.dark 0 := by
    obtain ⟨v,n,hn⟩ := h.unit
    obtain ⟨c,hc,e⟩ := hc _ hn
    exact ⟨v,s.root (n := n) (by simpa only [mul_zero] using s.anti hc.le (e s hs))⟩
  suffices g : ∀ᶠ b in atTop, ∀ i : Fin d, ∀ s ∈ Z, ∀ {m t}, (Cone.tight d b).Level m t →
      i.val ≤ m → (∀ j, j < i → s.Light (t j) (xs j)) →
      ys i - u * xs i ∈ s.dark (t i) from
    g.mono fun b hb s hs => ⟨hu s hs, fun ht i => hb i s hs ht⟩
  refine eventually_all.mpr fun i => ?_
  obtain ⟨n,hn⟩ := h.error i
  obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp hn
  obtain ⟨c,hc,e⟩ := hc _ ha
  have ev := ((Cone.tight_lim d).const_mul (n : ℝ)).eventually
    (gt_mem_nhds (show (n:ℝ) * 0 < c by simpa))

  filter_upwards [ev,(Cone.tight_ratio d).eventually (eventually_ge_atTop (n : ℝ))] with
    l hsmall hratio s hs m t ht hi hx
  apply s.root (n := n)
  rw [← eq]
  refine Ideal.add_mem _ (s.anti ((mul_le_mul_of_nonneg_left (ht.bound i).le
    (Nat.cast_nonneg n)).trans (le_of_lt hsmall)) (e s hs)) ?_
  refine (Ideal.span_le.mpr ?_) hb
  rintro _ ⟨j,hj,rfl⟩
  exact hx j hj _ ((mul_le_mul_of_nonneg_right hratio (ht.nonneg i)).trans_lt
    (ht.gap hj (lt_of_lt_of_le hj hi)))

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
