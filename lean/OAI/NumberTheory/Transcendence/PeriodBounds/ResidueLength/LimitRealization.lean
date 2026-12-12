module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.DiagramLimits
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.ContinuousCasts
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.FiniteLevel

/-!
# Producing a season from raw limits

For *Arithmetic estimates* H4c etc. Smooth out discontinuous chosen representatives
before developing the pictures.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Glow

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter SurfaceEnergy
open scoped Topology Alphabet

variable [Digit] {A : Arena} (G : Glow A) (F : ThermalInput)
  (V : Safe F.C.mood → Type 1) [∀ R, MetricSpace (V R)] [Wires V]
  [∀ R, Space (V R)] [∀ R, WSpace (V R)]

structure Schedule (sheet : ∀ (n : ℕ) (X : Type) [Alphabet X], ℝ → V (F.page n X)) where
  J : Type
  n : J → ℕ
  cue : J → F.J
  L : Filter J
  large : L.map n = atTop
  raw (j : J) {X : Type} [Alphabet X] : G X → V (F.page (n j) X)
  distance {X : Type} [Alphabet X] (x y : G X) :
    Tendsto (fun j => dist (raw j x) (raw j y) / F.unit (n j)) L (𝓝 (dist x y))
  tile (X : Type) [Alphabet X] {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun j => dist (sheet (n j) X t) (raw j (G.tile X t)) / F.unit (n j)) L (𝓝 0)
  shade {X : Type} [Alphabet X] (p : CircleInterpolant (G X)) :
    Tendsto (fun j => dist (p.shade (raw j)) (raw j (p.shade id)) / F.unit (n j)) L (𝓝 0)
  gate {X Y : Type} [Alphabet X] [Alphabet Y] (x : G X) (e : X ≃ Y) :
    Tendsto (fun j => dist (run (F.mapG (n j) e) (raw j x)) (raw j (run e x)) /
      F.unit (n j)) L (𝓝 0)
  prod {X Y : Type} [Alphabet X] [Alphabet Y] (x : G X) (y : G Y) :
    Tendsto (fun j => dist (run (F.zipG (n j) X Y) (raw j x ⊠ raw j y)) (raw j (x ⊠ y)) /
      F.unit (n j)) L (𝓝 0)

namespace Schedule

variable {G F V} {sheet : ∀ (n : ℕ) (X : Type) [Alphabet X], ℝ → V (F.page n X)}
  (s : G.Schedule F V sheet) {X : Type}

def cast (p : (∀ X, Finset (G X)) × s.J) : G.Cast F V where
  n := s.n p.2
  cueN := s.n p.2
  cueJ := s.cue p.2
  act {X} _ := Basting.baste (p.1 X) (s.raw p.2)

abbrev pool := (Filter.pi (fun X => (atTop : Filter (Finset (G X))))).curry s.L

lemma large_pool : s.pool.map Prod.snd = s.L := by
  classical
  ext
  simp [pool, mem_curry_iff]

def season : G.Season F V where
  L := s.pool.map s.cast
  large := by
    rw [map_map]
    change s.pool.map (s.n ∘ Prod.snd) = _
    rw [← map_map, s.large_pool, s.large]

lemma samples (x : G X) :
    ∀ᶠ f in Filter.pi (fun Y => (atTop : Filter (Finset (G Y)))), x ∈ f X :=
  (tendsto_eval_pi (fun Y => (atTop : Filter (Finset (G Y)))) X).eventually
    (eventually_finset_mem_atTop x)

lemma stable [Alphabet X] (x : G X) :
    ∀ᶠ i in s.pool, (s.cast i).act x = s.raw i.2 x :=
  Basting.eventually_baste (l := s.L) (s := fun f : ∀ Y, Finset (G Y) => f X) samples (fun j => s.raw j) x

lemma transfer {f : G.Cast F V → ℝ} {r} {g : s.J → ℝ} (h : Tendsto g s.L (𝓝 r))
    (e : ∀ᶠ i in s.pool, f (s.cast i) = g i.2) : Tendsto f s.season.L (𝓝 r) :=
  tendsto_map'_iff.mpr ((h.comp (show Tendsto Prod.snd s.pool s.L from s.large_pool.le)).congr'
    (e.mono fun _ d => d.symm))

theorem promises [IsometricGates V] [∀ R, CompleteSpace (V R)] [∀ R, DiskSpace (V R)]
    [∀ R, PureSpace (V R)] [Spring.{1,1}] [SweepEstimates.{1,1}]
    (gy : ∀ X [Alphabet X], PureSpace (G X)) :
    s.season.FiniteCompatibility sheet where
  picture X _ := by
    have := gy X
    have : Nonempty (G X) := ⟨G.tile X 0⟩
    apply Picture.develop (fun _ => F.unit_pos _) ⟨_, s.season.large.le⟩
    · intro x y
      apply s.transfer (s.distance x y)
      filter_upwards [s.stable x, s.stable y] with i a b
      rw [a, b]
      rfl
    · intro x ε he
      exact eventually_map.mpr
        (Basting.eventually_baste_dist (s := fun f : ∀ Y, Finset (G Y) => f X) samples _ _
          (fun _ => F.unit_pos _) s.distance x he)
    · intro p
      apply s.transfer (s.shade p)
      filter_upwards [s.stable (p.shade id), p.eventually_shade s.stable] with i a b
      rw [a, b]
      rfl
  tile X _ t ht := by
    apply s.transfer (s.tile X ht)
    filter_upwards [s.stable (G.tile X t)] with i a
    rw [a]
    rfl
  gate {X Y} _ _ e x a ha := by
    refine TracksLimit.trans (a := fun c : G.Cast F V => run (F.mapG c.n e) (c.act x)) ?_
      (fun _ => F.unit_pos _) ?_
    · apply s.transfer (s.gate x e)
      filter_upwards [s.stable x, s.stable (run e x)] with i b c
      rw [b, c]
      rfl
    · simp_rw [dist_run]
      exact ha
  prod {X Y} _ _ x y a b ha hb := by
    refine TracksLimit.trans (a := fun c : G.Cast F V => run (F.zipG c.n X Y) (c.act x ⊠ c.act y)) ?_
      (fun _ => F.unit_pos _) ?_
    · apply s.transfer (s.prod x y)
      filter_upwards [s.stable x, s.stable y, s.stable (x ⊠ y)] with i r t u
      rw [r,t,u]
      rfl
    · simp_rw [dist_run]
      have h := Tendsto.add ha hb
      rw [add_zero] at h
      refine squeeze_zero (fun c => div_nonneg dist_nonneg (F.unit_pos _).le) (fun c => ?_) h
      rw [← add_div]
      exact div_le_div_of_nonneg_right (dist_pack_le ..) (F.unit_pos _).le

end Schedule
end OAI.NumberTheory.Transcendence.PeriodBounds.Glow
