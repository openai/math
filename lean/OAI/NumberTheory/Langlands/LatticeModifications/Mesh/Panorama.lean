module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mesh.Mount

/-!
# Lower panorama

A panorama is a common tensor decomposition across a list of
samples with enough separating tests, and approximate smooth
translation coordinates within each tile.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mesh
open Real EN Filter
open scoped Topology

variable {I : Type} {n : I → ℕ} {g : ℕ} {X : Type}
  {K : LabelKit} {G : Geo K}

structure Strip (n : I → ℕ) (g : ℕ) (X : Type) where
  tile : X → ℕ
  z : X → Fin g → ℝ
  track : X → Index n
  span : ℝ

structure Strip.Good (L : Strip n g X) (m : Micro) (μ : ℝ) : Prop where
  diff (i j) (h : L.tile i = L.tile j) (he : L.track i = L.track j) (hn : i ≠ j) :
    ∃ r, μ ≤ |L.z i r - L.z j r|
  span : L.span ∈ Set.Icc 1 (m.M ^ (0.301 : ℝ))
  bound (i r) : |L.z i r| ≤ L.span/2
  left (i r) : ∃ j, L.tile i = L.tile j ∧ L.z j r = -(L.span/2)
  right (i r) : ∃ j, L.tile i = L.tile j ∧ L.z j r = L.span/2

structure Rig (n : I → ℕ) (g : ℕ) (G : Geo K) (X : Type) where
  detector : Riff G X
  extra : Riff G X
  smooth : Fin g → Riff G X
  switch : ∀ i, Fin (n i) → Riff G X

def Riff.deters (d : Riff G X) (m : Micro) (i : X) (s : Set X) : Prop :=
  s.Nonempty → ∃ A : Lab K, ∃ c : State G (d.lab.prod A),
    0 < dist c 0 ∧
    ∀ j ∈ s, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      dist (interp 0 c t) ((d.beam j).point t ⊗ₑ 0) ^ 2 +
        2 * t^2 * dist c 0 * m.M ^ (0.001 : ℝ) ≤
      dist (interp 0 c t) ((d.beam i).point t ⊗ₑ 0) ^ 2

/-- Premise of the lower backend. `a` is the drift (near `μ`). -/
structure Panorama [Fintype I] (P : Rig n g G X) (u : Riff G X)
    (L : Strip n g X) (m : Micro) (a : ℝ) : Prop where
  total : u.song = P.extra.song + P.detector.song +
    (∑ r, (P.smooth r).song) + ∑ k, ∑ l, (P.switch k l).song
  variance (i) : (u.beam i).variance = m.peak^2
  small (i) :
    (∑ r, ((P.smooth r).beam i).variance) +
    (∑ k, ∑ l, ((P.switch k l).beam i).variance) ≤ m.lg⁻¹ * m.peak^2
  switch (k l) :
    ∃ c : Chord (State G (P.switch k l).lab),
      c.Good ∧ c.b = (P.switch k l).b ∧ ∀ i,
      (if l.val < (L.track i k).val then Chord.Pos else Chord.Neg)
        c a 1 (((P.switch k l).beam i).dir)
  smooth_b (r) : (P.smooth r).b = 0
  smooth_var (r i j) : ((P.smooth r).beam i).variance = ((P.smooth r).beam j).variance
  smooth (r i j) (h : L.tile i = L.tile j) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |dist (((P.smooth r).beam i).point t) (((P.smooth r).beam j).point t) -
        t * abs (L.z i r - L.z j r)| ≤ t * m.M ^ (-0.35 : ℝ)
  detector_b : P.detector.b = 0
  detector_var (i j) : (P.detector.beam i).variance = (P.detector.beam j).variance
  deter (i) : P.detector.deters m i {j | L.tile i ≠ L.tile j}

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c} (x : Chip)
  {R : RateAtlas K} {m : Micro} {S : Switch h R G m n}

lemma Caliber.rowVol {l : m.Leaf} {v w : Vibe R G h m l} {x : Chip}
    (hc : Caliber x v w) (r) :
    (v.rowVol x r).variance = (w.rowVol x r).variance := by
  simp [Vibe.rowVol,Vibe.rowBeam,RayBeam.take,RayBeam.scale,hc.same]

namespace Switch.Good
variable [Fintype I] (hS : S.Good)
open Riff

abbrev loose (R : RateAtlas K) (G : Geo K) (h : Chassis c) (m : Micro)
    (x : Chip) (r : h.Row m none) := rowRiff R G h x r

lemma small (v : Vibe R G h m none) (hv : Caliber x v v) :
    (∑ r, (v.rowVol x (.inl r)).variance) +
    (∑ k, ∑ l, ((hS.block x k l).beam v).variance) ≤ m.lg⁻¹ * m.peak^2 := by
  classical
  have eq k : (∑ l, ((hS.block x k l).beam v).variance) =
      (v.rowVol x (S.r k)).variance := by
    have hh := congrArg (Song.variance v) (hS.block_sum x k)
    rw [map_sum,map_sum] at hh
    exact hh
  simp_rw [eq]
  refine le_trans ?_ hv.small
  rw [scanner_sum S]
  gcongr
  apply le_add_of_nonneg_of_le
  · exact Finset.sum_nonneg fun _ _ => RayBeam.variance_nonneg _
  · exact le_add_of_nonneg_left (RayBeam.variance_nonneg _)

lemma panorama (v : X → Vibe R G h m none) (hv : ∀ i j, Caliber x (v i) (v j))
    (L : Strip n h.g X) {μ a : ℝ} (hL : L.Good m μ)
    (z : X → Fin h.g → ℝ)
    (hs : ∀ i j, L.tile i ≠ L.tile j → m.M ^ (0.28 : ℝ) ≤ ‖z i - z j‖)
    (hc : ∀ i j, L.tile i = L.tile j → Sharp x (L.z i) (L.z j) (v i) (v j))
    (hd : ∀ i, Separates x (v i) (v '' {j | m.M ^ (0.28 : ℝ) ≤ ‖z i - z j‖}))
    (hf : ∀ i, S.Fit x a (L.track i) (v i))
    {b} (hb : (voltageRiff R G h x b).song = hS.total x) :
    ∃ P, Panorama P ((voltageRiff R G h x b).reindex v) L m a := by
  obtain ⟨e,he⟩ := song_surjective (Song.reindex v (rest S x))
  let d := (loose R G h m x (.inr none)).reindex v
  let s r := (loose R G h m x (.inl r)).reindex v
  refine ⟨⟨d,e,s,fun k l => (hS.block x k l).reindex v⟩,
    ?_, ?_,fun i => hS.small x _ (hv i i), ?_,fun _ => rfl,
    fun r i j => (hv i j).rowVol _, ?_,rfl,fun i j => (hv i j).rowVol _,?_⟩
  · rw [←song_reindex,hb,total]
    simp only [map_add,map_sum,he]
    rfl
  · exact fun i => (hv i i).taut.voltage
  · exact fun k l => ⟨hS.test x k l,hS.test_good x k l,rfl,
      fun i => hS.test_fit x k l a _ _ (hf i)⟩
  · intro r i j hij
    have hz : ‖L.z i - L.z j‖ ≤ m.M ^ (0.301 : ℝ) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro k
      rw [Pi.sub_apply,Real.norm_eq_abs]
      refine (abs_sub ..).trans ((add_le_add (hL.bound i k) (hL.bound j k)).trans ?_)
      rw [add_halves]
      exact hL.span.2
    exact hc i j hij hz r
  · rintro i ⟨j,hj⟩
    obtain ⟨A,c,pos,H⟩ := hd i ⟨_,j,hs i j hj,rfl⟩
    exact ⟨A,c,pos,fun k hk => H _ ⟨k,hs i k hk,rfl⟩⟩

end Switch.Good
end OAI.NumberTheory.Langlands.LatticeModifications.Mesh
