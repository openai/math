module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Particle
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Density
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.PairIsometry

/-!
# Particle profiles

Stabilization construction at the level of rigs.
Think of a profile state as something that
could be approached by a sequence of particles in the fresh test.
We encode it via a distance function on particles. No completeness
assumed on the input.

The saturation result uses also the CAT assumptions and in its final
step will take as input CAT geometry of profiles (to be proved later).

Envelopes and contexts will let us extend key Lipschitz operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit.Particle

open CAT Filter
open scoped Topology

variable {R : Type*} [GateSystem R] (X : R → Type*) [Wires X] [∀ A, MetricSpace (X A)]

structure Profile (A : R) where
  test : Particle X A → ℝ
  approx {ε : ℝ} (hε : 0 < ε) : ∃ p, test p < ε
  upper (p q) : test p ≤ test q + delta q p
  lower (p q) : delta p q ≤ test p + test q

namespace Profile

variable {X} {A B : R}

@[ext] theorem ext {f g : Profile X A} (h : ∀ p, f.test p = g.test p) : f = g := by
  cases f; cases g; congr; exact funext h

theorem nonneg (f : Profile X A) (p) : 0 ≤ f.test p := by
  linear_combination (delta_nonneg p p + f.lower p p) / 2

instance : Dist (Profile X A) :=
  ⟨fun f g => ⨅ p, f.test p + g.test p⟩

theorem dist_via (f g : Profile X A) (p) : dist f g ≤ f.test p + g.test p :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr (fun q => add_nonneg (f.nonneg q) (g.nonneg q))⟩ p

theorem sub_le (f g : Profile X A) (p) : f.test p - g.test p ≤ dist f g := by
  let : Nonempty (Particle X A) := ⟨p⟩
  refine le_ciInf (f := fun q => f.test q + g.test q) fun q => ?_
  linear_combination f.upper p q + g.lower q p

theorem dist_le {f g : Profile X A} {r : ℝ}
    (h : ∀ p, f.test p - g.test p ≤ r) : dist f g ≤ r := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨p,hp⟩ := g.approx (half_pos hε)
  linear_combination f.dist_via g p + h p + 2 * hp

theorem symmetry (f g : Profile X A) : dist f g = dist g f :=
  iInf_congr (fun p => add_comm (f.test p) (g.test p))

instance : MetricSpace (Profile X A) where
  dist_comm := symmetry
  dist_self f := by
    obtain ⟨p,-⟩ := f.approx zero_lt_one
    refine le_antisymm (dist_le (by simp)) ?_
    simpa only [sub_self] using f.sub_le f p
  dist_triangle f g h := dist_le fun p => by
    linear_combination f.sub_le g p + g.sub_le h p
  eq_of_dist_eq_zero {f g} h := ext fun p =>
    le_antisymm
      (sub_nonpos.mp ((f.sub_le g p).trans_eq h))
      (sub_nonpos.mp ((g.sub_le f p).trans_eq ((symmetry ..).trans h)))

theorem dist_test_le (p) (f g : Profile X A) :
    dist (f.test p) (g.test p) ≤ dist f g := by
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨f.sub_le g p, (g.sub_le f p).trans_eq (dist_comm ..)⟩

instance : CompleteSpace (Profile X A) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  have hu : UniformCauchySeqOn (fun n => (f n).test) atTop Set.univ := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hf ε hε
    exact ⟨N, fun m hm n hn _ _ => (dist_test_le ..).trans_lt (hN m hm n hn)⟩
  choose φ hφ using fun p => cauchySeq_tendsto_of_complete (hu.cauchySeq (Set.mem_univ p))
  have ht := Metric.tendstoUniformlyOn_iff.mp
    (hu.tendstoUniformlyOn_of_tendsto (f := φ) (fun p _ => hφ p))
  let g : Profile X A := {
    test := φ
    approx := by
      intro ε hε
      obtain ⟨n,hn⟩ := (ht _ (half_pos hε)).exists
      obtain ⟨p,hp⟩ := (f n).approx (half_pos hε)
      refine ⟨p, ?_⟩
      have hd := hn p trivial
      rw [Real.dist_eq] at hd
      linear_combination hp + (abs_lt.mp hd).2
    upper := fun p q =>
      le_of_tendsto_of_tendsto' (hφ p) ((hφ q).add_const _) fun _ => upper ..
    lower := fun p q => ge_of_tendsto' ((hφ p).add (hφ q)) fun _ => lower ..
  }
  refine ⟨g, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [ht _ (half_pos hε)] with n hn
  rw [dist_comm]
  refine (dist_le ?_).trans_lt (half_lt_self hε)
  intro p
  have hd := hn p trivial
  rw [Real.dist_eq] at hd
  exact (abs_lt.mp hd).2.le

/-- Real interval envelope trick. -/
theorem scalar_envelope {ι : Type*} [Nonempty ι] (x c : ι → ℝ)
    (h : ∀ i j, x i - x j ≤ c i + c j) :
    ∃ r : ℝ, ∀ i, |r - x i| ≤ c i := by
  have k : ∀ a ∈ Set.range (fun i => x i - c i), ∀ b ∈ Set.range (fun i => x i + c i), a ≤ b := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    linear_combination h i j
  obtain ⟨r,h₁,h₂⟩ := exists_between_of_forall_le (Set.range_nonempty _) (Set.range_nonempty _) k
  exact ⟨r, fun i => abs_sub_le_iff.mpr
    ⟨by linear_combination h₂ (Set.mem_range_self i),
     by linear_combination h₁ (Set.mem_range_self i)⟩⟩

variable [Coherent R] [IsometricGates X]

theorem envelope {ι : Type*} (p : ι → Particle X A) (c : ι → ℝ)
    (h : ∀ i j, delta (p i) (p j) ≤ c i + c j)
    (ha : ∀ {ε : ℝ}, 0 < ε → ∃ i, c i < ε) :
    ∃ f : Profile X A, ∀ i, f.test (p i) ≤ c i := by
  have : Nonempty ι := (ha zero_lt_one).nonempty
  choose φ hφ using fun q => scalar_envelope (fun i => delta (p i) q) c
    (fun i j => by linear_combination delta_triangle (p i) (p j) q + h i j)
  simp_rw [abs_sub_le_iff] at hφ
  have hc (i) : φ (p i) ≤ c i := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨j,hj⟩ := ha (half_pos hε)
    linear_combination (hφ (p i) j).1 + h j i + 2 * hj
  exact ⟨{
    test := φ
    approx := by
      intro ε hε
      obtain ⟨i,hi⟩ := ha hε
      exact ⟨_, (hc i).trans_lt hi⟩
    upper := fun r s => le_of_forall_pos_le_add fun ε hε => by
      obtain ⟨i,hi⟩ := ha (half_pos hε)
      linear_combination delta_triangle (p i) s r + (hφ r i).1 + (hφ s i).2 + 2 * hi
    lower := fun r s => le_of_forall_pos_le_add fun ε hε => by
      obtain ⟨i,hi⟩ := ha (half_pos hε)
      linear_combination delta_triangle r (p i) s + delta_comm r (p i)
        + (hφ r i).2 + (hφ s i).2 + 2 * hi
  }, hc⟩

/-! ## Representative sequences -/

def Rep (f : Profile X A) (p : ℕ → Particle X A) : Prop :=
  Tendsto (fun n => f.test (p n)) atTop (𝓝 0)

section

omit [Coherent R] [IsometricGates X]

theorem has_rep (f : Profile X A) : ∃ p, f.Rep p := by
  obtain ⟨r, -, hr, hr'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose p hp using fun n => f.approx (hr n)
  exact ⟨p, squeeze_zero (fun _ => f.nonneg _) (fun n => (hp n).le) hr'⟩

theorem Rep.tendsto_test {f : Profile X A} {p : ℕ → Particle X A} (h : f.Rep p)
    (q) : Tendsto (fun n => delta (p n) q) atTop (𝓝 (f.test q)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) ?_ h
  intro n
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨by linear_combination f.lower (p n) q, by linear_combination f.upper q (p n)⟩

theorem Rep.eq_of_delta {f g : Profile X A} {p q : ℕ → Particle X A}
    (hf : f.Rep p) (hg : g.Rep q)
    (h : ∀ n r, delta (p n) r = delta (q n) r) : f = g :=
  ext fun r => tendsto_nhds_unique ((hf.tendsto_test r).congr (fun n => h n r)) (hg.tendsto_test r)

theorem Rep.tendsto_dist {f g : Profile X A} {p q : ℕ → Particle X A}
    (hf : f.Rep p) (hg : g.Rep q) :
    Tendsto (fun n => delta (p n) (q n)) atTop (𝓝 (dist f g)) := by
  unfold Rep at hf hg
  have ht := hf.add hg
  rw [zero_add] at ht
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) ?_ ht
  intro n
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · linear_combination f.lower (p n) (q n) + f.sub_le g (q n)
  · linear_combination f.dist_via g (q n) + f.upper (q n) (p n)

end

/-! ## Wire structure -/

def send (x : X A) : Profile X A where
  test := delta (atom x)
  approx hε := ⟨atom x, by rwa [delta_atom_atom, dist_self]⟩
  upper _ _ := delta_triangle ..
  lower p q := by rw [delta_comm _ p]; exact delta_triangle ..

theorem rep_send (x : X A) : (send x).Rep (fun _ => atom x) := by
  simp only [Rep, send, delta_atom_atom, dist_self]
  exact tendsto_const_nhds

theorem has_act (g : A ⇝ B) (f : Profile X A) :
    ∃ y : Profile X B, ∀ p, y.test (act g p) ≤ f.test p :=
  envelope _ _ (fun _ _ => by rw [delta_act]; exact f.lower ..) (@f.approx)

theorem has_tens (f : Profile X A) (g : Profile X B) :
    ∃ y : Profile X (A ◇ B), ∀ p q, y.test (tens p q) ≤ f.test p + g.test q := by
  have hh (i j : Particle X A × Particle X B) :
      delta (tens i.1 i.2) (tens j.1 j.2) ≤
        (f.test i.1 + g.test i.2) + (f.test j.1 + g.test j.2) := by
    rw [add_add_add_comm]
    exact (delta_tens_le ..).trans (add_le_add (f.lower ..) (g.lower ..))
  obtain ⟨y,hy⟩ := envelope (ι := Particle X A × Particle X B)
    (fun i => tens i.1 i.2) (fun i => f.test i.1 + g.test i.2) hh
    (fun hε => by
      obtain ⟨p,hp⟩ := f.approx (half_pos hε)
      obtain ⟨q,hq⟩ := g.approx (half_pos hε)
      exact ⟨(p,q), (add_lt_add hp hq).trans_eq (add_halves _)⟩)
  exact ⟨y, fun p q => hy (p,q)⟩

section

local instance : Wiring (Profile X) where
  run g f := (has_act g f).choose
  pack f g := (has_tens f g).choose
  vac := send vac

theorem test_run (g : A ⇝ B) (f : Profile X A) (p) :
    (run g f).test (act g p) ≤ f.test p := (has_act g f).choose_spec p

theorem test_pack (f : Profile X A) (g : Profile X B) (p q) :
    (f ⊠ g).test (tens p q) ≤ f.test p + g.test q :=
  (has_tens f g).choose_spec p q

theorem Rep.run {f : Profile X A} {p} (hf : f.Rep p) (g : A ⇝ B) :
    (run g f).Rep (fun n => act g (p n)) :=
  squeeze_zero (fun _ => nonneg ..) (fun _ => test_run ..) hf

theorem Rep.pack {f : Profile X A} {g : Profile X B} {p q}
    (hf : f.Rep p) (hg : g.Rep q) :
    (f ⊠ g).Rep (fun n => tens (p n) (q n)) := by
  unfold Rep at hf hg
  exact squeeze_zero (fun _ => nonneg ..) (fun _ => test_pack ..)
    (by simpa only [zero_add] using hf.add hg)

theorem rep_vac : (vac (X := Profile X)).Rep (fun _ => atom vac) := rep_send _

/-! To prove coherence of the profile operations, we can test resulting
representative particles against any other particle. This reduces the
calculation to diagram equivalence *in the original rig*. -/

instance : Wires (Profile X) where
  run_id x := by
    obtain ⟨_,hx⟩ := x.has_rep
    refine (hx.run idG).eq_of_delta hx (fun _ _ => ?_)
    dsimp +instances only [delta, act, wakeG]
    dist_circuit
  run_inv g x := by
    obtain ⟨_,hx⟩ := x.has_rep
    refine ((hx.run g).run (invG g)).eq_of_delta hx (fun _ _ => ?_)
    dsimp +instances only [delta, act, wakeG]
    dist_circuit
  run_inv' g x := by
    obtain ⟨_,hx⟩ := x.has_rep
    refine ((hx.run (invG g)).run g).eq_of_delta hx (fun _ _ => ?_)
    dsimp +instances only [delta, act, wakeG]
    dist_circuit
  run_seq g h x := by
    obtain ⟨_,hx⟩ := x.has_rep
    refine (hx.run (g ⨟ h)).eq_of_delta ((hx.run g).run h) (fun _ _ => ?_)
    dsimp +instances only [delta, act, wakeG]
    dist_circuit
  run_par g h x y := by
    obtain ⟨_,hx⟩ := x.has_rep
    obtain ⟨_,hy⟩ := y.has_rep
    refine ((hx.pack hy).run (g ⨷ h)).eq_of_delta ((hx.run g).pack (hy.run h)) (fun _ _ => ?_)
    dsimp +instances only [delta, act, tens, weaveG, wakeG]
    dist_circuit
  run_swap x y := by
    obtain ⟨_,hx⟩ := x.has_rep
    obtain ⟨_,hy⟩ := y.has_rep
    refine ((hx.pack hy).run swapG).eq_of_delta (hy.pack hx) (fun _ _ => ?_)
    dsimp +instances only [delta, act, tens, weaveG, wakeG]
    dist_circuit
  run_assoc x y z := by
    obtain ⟨_,hx⟩ := x.has_rep
    obtain ⟨_,hy⟩ := y.has_rep
    obtain ⟨_,hz⟩ := z.has_rep
    refine (((hx.pack hy).pack hz).run assocG).eq_of_delta (hx.pack (hy.pack hz)) (fun _ _ => ?_)
    dsimp +instances only [delta, act, tens, weaveG, wakeG]
    dist_circuit
  run_left x := by
    obtain ⟨_,hx⟩ := x.has_rep
    refine ((rep_vac.pack hx).run leftG).eq_of_delta hx (fun _ _ => ?_)
    dsimp +instances only [delta, act, atom, tens, weaveG, wakeG]
    dist_circuit
  run_right x := by
    obtain ⟨_,hx⟩ := x.has_rep
    refine ((hx.pack rep_vac).run rightG).eq_of_delta hx (fun _ _ => ?_)
    dsimp +instances only [delta, act, atom, tens, weaveG, wakeG]
    dist_circuit

end

instance : IsometricGates (Profile X) where
  dist_run g x y := by
    obtain ⟨_,hx⟩ := x.has_rep
    obtain ⟨_,hy⟩ := y.has_rep
    have t := (hx.run g).tendsto_dist (hy.run g)
    simp_rw [delta_act] at t
    exact tendsto_nhds_unique t (hx.tendsto_dist hy)
  dist_pack_right x y z := by
    obtain ⟨_,hx⟩ := x.has_rep
    obtain ⟨_,hy⟩ := y.has_rep
    obtain ⟨_,hz⟩ := z.has_rep
    have t := (hx.pack hz).tendsto_dist (hy.pack hz)
    have t₀ := hz.tendsto_dist hz
    rw [dist_self] at t₀
    apply le_antisymm
    · rw [← add_zero (dist x y)]
      exact le_of_tendsto_of_tendsto' t ((hx.tendsto_dist hy).add t₀) fun _ => delta_tens_le ..
    · rw [← add_zero (dist (x ⊠ z) (y ⊠ z))]
      exact le_of_tendsto_of_tendsto' (hx.tendsto_dist hy) (t.add t₀) fun _ => le_delta_tens ..

/-- A particle approximates a profile according to their distance
when evaluated in the common context of the particle's background. -/
theorem test_eq (f : Profile X A) (p : Particle X A) :
    f.test p = dist (f ⊠ send p.bg) (send p.body) := by
  obtain ⟨_,hf⟩ := f.has_rep
  have t := (hf.pack (rep_send p.bg)).tendsto_dist (rep_send p.body)
  simp_rw [delta_tens_atom] at t
  exact tendsto_nhds_unique (hf.tendsto_test p) t

theorem dist_send (x y : X A) : dist (send x) (send y) = dist x y := by
  have t := (rep_send x).tendsto_dist (rep_send y)
  simp only [delta_atom_atom] at t
  exact tendsto_nhds_unique t tendsto_const_nhds

theorem send_run (g : A ⇝ B) (x : X A) : send (run g x) = run g (send x) := by
  refine (rep_send _).eq_of_delta ((rep_send x).run _) fun _ _ => ?_
  dsimp +instances only [delta, atom, act, wakeG]; dist_circuit

theorem send_pack (x : X A) (y : X B) : send (x ⊠ y) = send x ⊠ send y := by
  refine (rep_send _).eq_of_delta ((rep_send x).pack (rep_send y)) fun _ _ => ?_
  dsimp +instances only [delta, atom, tens, weaveG, wakeG]; dist_circuit

variable (X) in
def enlargement : Enlargement X (Profile X) where
  send := send
  send_vac := rfl
  send_run := send_run
  send_pack := send_pack
  dist_send := dist_send
  dense f _ hε := by
    obtain ⟨p,hp⟩ := f.approx hε
    rw [test_eq] at hp
    exact ⟨_, _, _, hp⟩

/-! ## Saturation -/

def sent (p : Particle X A) : Particle (Profile X) A :=
  ⟨p.bath, send p.bg, send p.body⟩

theorem delta_sent (p q : Particle X A) :
    delta (sent p) (sent q) = delta p q := by
  dsimp +instances only [delta, sent]
  rw [← send_pack, ← send_pack, ← send_run, dist_send]

variable [∀ A, Space (X A)]

theorem sat_sent (p : Particle X A) :
    ∃ f, delta (atom f) (sent p) ≤ delta (sent p) (sent p) := by
  obtain ⟨f,hf⟩ := envelope p.series (fun n => delta (p.series n) (p.series n))
    p.delta_series (fun hε => (p.tendsto_imp.eventually (gt_mem_nhds hε)).exists)
  refine ⟨f, ?_⟩
  rw [delta_sent, delta_atom]
  dsimp +instances only [sent]
  rw [← test_eq]
  exact hf 0

omit [∀ A, Space (X A)] in
theorem approx_sent (p : Particle (Profile X) A) {ε : ℝ} (hε : 0 < ε) :
    ∃ q, ∀ r, |delta p r - delta (sent q) r| < ε := by
  obtain ⟨B,c,b,x,hb,hx⟩ := (enlargement X).dense_two p.bg p.body (half_pos hε)
  change dist (p.bg ⊠ send c) (send b) < ε / 2 at hb
  change dist (p.body ⊠ send c) (send x) < ε / 2 at hx
  have hy : dist (run assocG (p.body ⊠ send c)) (send (run assocG x)) < ε / 2 := by
    rwa [send_run, dist_run]
  refine ⟨⟨_,b,run assocG x⟩, fun r => ?_⟩
  rw [← delta_pad _ _ (send c), abs_sub_lt_iff]
  dsimp +instances only [sent, pad]
  constructor
  · linear_combination hb + hy +
      delta_error (p.bg ⊠ send c) (send b) (run assocG (p.body ⊠ send c))
        (send (run assocG x)) r
  · rw [dist_comm] at hb hy
    linear_combination hb + hy +
      delta_error (send b) (p.bg ⊠ send c) (send (run assocG x))
        (run assocG (p.body ⊠ send c)) r

theorem approximate_sat (p : Particle (Profile X) A) {ε : ℝ} (hε : 0 < ε) :
    ∃ f, delta (atom f) p ≤ delta p p + ε := by
  obtain ⟨q,hq⟩ := approx_sent p (show 0 < ε / 3 by positivity)
  obtain ⟨f,hf⟩ := sat_sent q
  simp_rw [abs_sub_lt_iff] at hq
  refine ⟨f, ?_⟩
  rw [delta_comm] at hf ⊢
  linear_combination hf + (hq (atom f)).1 + (hq (sent q)).2 + (hq p).2 +
    delta_comm p (sent q)

theorem saturated [∀ A, Space (Profile X A)] : Saturated (Profile X) := by
  rw [saturated_iff]
  intro _ p
  obtain ⟨f,hf⟩ := resolves_of_approx approximate_sat p
  exact ⟨f,hf 0⟩

end Profile

/-! ## Common background approximations

We now develop our transfer tools. Working with approximations of a
tuple in a common context ("facet") supports sequences of states
displaying these profiles. One should think of passing to the limit
in all calculations on these states that are compatible with spectators.

Here and below our binary operations have the same register in both
slots. -/

namespace Profile

structure Facet (X : R → Type*) where
  bath : ℕ → R
  bg : ∀ n, X (bath n)

variable {X} {A B : R}

def Displays (F : Facet X) (x : ∀ n, X (A ◇ F.bath n)) (f : Profile X A) : Prop :=
  f.Rep (fun n => ⟨_, F.bg n, x n⟩)

variable {F : Facet X} {x y : ∀ n, X (A ◇ F.bath n)} {f g : Profile X A}

theorem Displays.eq (hx : Displays F x f) (hy : Displays F y g)
    (h : ∀ n, x n = y n) : f = g :=
  Rep.eq_of_delta hx hy fun n _ => by rw [h]

variable [Coherent R] [IsometricGates X]

theorem displays_send (F : Facet X) (x : X A) :
    Displays F (fun n => x ⊠ F.bg n) (send x) := by
  unfold Displays Rep
  simp only [send, delta_atom, dist_self]
  exact tendsto_const_nhds

theorem Displays.for_run (hx : Displays F x f) (g : A ⇝ B) :
    Displays F (fun n => run (g ⨷ idG) (x n)) (run g f) :=
  Rep.run hx g

@[implicit_reducible] def Facet.prod (F G : Facet X) : Facet X :=
  ⟨fun n => F.bath n ◇ G.bath n, fun n => F.bg n ⊠ G.bg n⟩

theorem Displays.for_pack (hx : Displays F x f) {G : Facet X}
    {z : ∀ n, X (B ◇ G.bath n)} {k : Profile X B} (hz : Displays G z k) :
    Displays (F.prod G) (fun n => run weaveG (x n ⊠ z n)) (f ⊠ k) :=
  Rep.pack hx hz

theorem Displays.tendsto_dist (hx : Displays F x f) (hy : Displays F y g) :
    Tendsto (fun n => dist (x n) (y n)) atTop (𝓝 (dist f g)) := by
  unfold Displays Rep at hx hy
  have ht := hx.add hy
  rw [zero_add] at ht
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) ?_ ht
  intro n
  rw [test_eq, test_eq]
  dsimp +instances only
  rw [dist_comm, ← dist_send (x n), ← dist_pack_right f g (send (F.bg n))]
  exact dist_dist_dist_le ..

theorem displays_many {ι : Type*} [Finite ι] (u : ι → Profile X A) :
    ∃ (F : Facet X) (x : ι → ∀ n, X (A ◇ F.bath n)), ∀ i, Displays F (x i) (u i) := by
  obtain ⟨r, -, hr, hr'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose B b x hx using fun n => (enlargement X).dense_many u (hr n)
  refine ⟨⟨B,b⟩, fun i n => x n i, fun i => ?_⟩
  unfold Displays Rep
  refine squeeze_zero (fun _ => nonneg ..) (fun n => ?_) hr'
  rw [test_eq]
  exact (hx n i).le

theorem displays_three (f g h : Profile X A) :
    ∃ F x y z, Displays F x f ∧ Displays F y g ∧ Displays F z h := by
  let u : Option Bool → Profile X A
    | none => f
    | some true => g
    | some false => h
  obtain ⟨F,x,hx⟩ := displays_many u
  exact ⟨F, _, _, _, hx none, hx (some true), hx (some false)⟩

theorem displays_two (f g : Profile X A) :
    ∃ F x y, Displays F x f ∧ Displays F y g := by
  obtain ⟨F,x,y,_,hx,hy,-⟩ := displays_three f g f
  exact ⟨F,x,y,hx,hy⟩

theorem displays_one (f : Profile X A) : ∃ F x, Displays F x f := by
  obtain ⟨F,x,_,hx,-⟩ := displays_two f f
  exact ⟨F,x,hx⟩

/-! ## Lifting operations -/

/-- A pair of particles with the same background. -/
structure Twin (X : R → Type*) (A : R) where
  bath : R
  bg : X bath
  fst : X (A ◇ bath)
  snd : X (A ◇ bath)

def Twin.cost (f g : Profile X A) (p : Twin X A) : ℝ :=
  f.test ⟨_,p.bg,p.fst⟩ + g.test ⟨_,p.bg,p.snd⟩

omit [Coherent R] [IsometricGates X] in
theorem Displays.tendsto_cost (hx : Displays F x f) (hy : Displays F y g) :
    Tendsto (fun n => Twin.cost f g ⟨_, F.bg n, x n, y n⟩) atTop (𝓝 0) := by
  unfold Displays Rep at hx hy
  have h := hx.add hy
  rw [zero_add] at h
  exact h

theorem Twin.approx (f g : Profile X A) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, Twin.cost f g p < ε := by
  obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
  obtain ⟨_,hn⟩ := ((hx.tendsto_cost hy).eventually (gt_mem_nhds hε)).exists
  exact ⟨_, hn⟩

omit [Coherent R] [IsometricGates X] in
theorem Twin.bound (f g : Profile X A) (p q : Twin X A) :
    dist (p.fst ⊠ q.bg) (run wakeG (q.fst ⊠ p.bg)) +
      dist (p.snd ⊠ q.bg) (run wakeG (q.snd ⊠ p.bg)) ≤
        p.cost f g + q.cost f g := by
  unfold Twin.cost
  rw [add_add_add_comm]
  exact add_le_add (f.lower ⟨_,p.bg,p.fst⟩ ⟨_,q.bg,q.fst⟩)
    (g.lower ⟨_,p.bg,p.snd⟩ ⟨_,q.bg,q.snd⟩)

variable (X) in
structure Operation where
  op {A : R} : X A → X A → X A
  cost {A : R} (x y z w : X A) :
    dist (op x y) (op z w) ≤ dist x z + dist y w
  spectator {A B : R} (x y : X A) (z : X B) :
    op x y ⊠ z = op (x ⊠ z) (y ⊠ z)
  gate {A B : R} (g : A ⇝ B) (x y : X A) :
    run g (op x y) = op (run g x) (run g y)

theorem Operation.has_lift (s : Operation X) (f g : Profile X A) :
    ∃ u : Profile X A, ∀ p : Twin X A, u.test ⟨_,p.bg,s.op p.fst p.snd⟩ ≤ p.cost f g := by
  refine envelope (fun p : Twin X A => ⟨_,p.bg,s.op p.fst p.snd⟩)
    (Twin.cost f g) (fun p q => ?_) (Twin.approx f g)
  dsimp +instances only [delta]
  rw [s.spectator, s.spectator, s.gate]
  exact (s.cost ..).trans (Twin.bound ..)

def Operation.lift (s : Operation X) (f g : Profile X A) : Profile X A :=
  (s.has_lift f g).choose

theorem Displays.lift (hx : Displays F x f) (hy : Displays F y g) (s : Operation X) :
    Displays F (fun n => s.op (x n) (y n)) (s.lift f g) :=
  squeeze_zero (fun _ => nonneg ..)
    (fun n => (s.has_lift f g).choose_spec ⟨_, F.bg n, x n, y n⟩)
    (hx.tendsto_cost hy)

theorem Operation.send_op (s : Operation X) (x y : X A) :
    send (s.op x y) = s.lift (send x) (send y) := by
  let F : Facet X := ⟨fun _ => unitR, fun _ => vac⟩
  exact (displays_send F _).eq ((displays_send F x).lift (displays_send F y) s)
    fun _ => s.spectator ..

theorem Operation.run_lift (s : Operation X) (u : A ⇝ B) (f g : Profile X A) :
    run u (s.lift f g) = s.lift (run u f) (run u g) := by
  obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
  exact ((hx.lift hy s).for_run u).eq ((hx.for_run u).lift (hy.for_run u) s)
    fun _ => s.gate ..

theorem Operation.pack_lift (s : Operation X) (f g : Profile X A) (k : Profile X B) :
    s.lift f g ⊠ k = s.lift (f ⊠ k) (g ⊠ k) := by
  obtain ⟨F,x,y,hx,hy⟩ := displays_two f g
  obtain ⟨G,z,hz⟩ := displays_one k
  refine ((hx.lift hy s).for_pack hz).eq ((hx.for_pack hz).lift (hy.for_pack hz) s)
    fun n => ?_
  rw [s.spectator, s.gate]

variable (X) in
structure Scalar where
  op {A : R} : X A → X A → ℝ
  cost {A : R} (x y z w : X A) :
    dist (op x y) (op z w) ≤ dist x z + dist y w
  spectator {A B : R} (x y : X A) (z : X B) :
    op (x ⊠ z) (y ⊠ z) = op x y
  gate {A B : R} (g : A ⇝ B) (x y : X A) :
    op (run g x) (run g y) = op x y

theorem Scalar.has_lift (s : Scalar X) (f g : Profile X A) :
    ∃ r : ℝ, ∀ p : Twin X A, |r - s.op p.fst p.snd| ≤ p.cost f g := by
  have := (Twin.approx f g zero_lt_one).nonempty
  refine scalar_envelope (fun p : Twin X A => s.op p.fst p.snd) (Twin.cost f g) fun p q => ?_
  have h := s.cost (p.fst ⊠ q.bg) (p.snd ⊠ q.bg)
    (run wakeG (q.fst ⊠ p.bg)) (run wakeG (q.snd ⊠ p.bg))
  rw [s.gate, s.spectator, s.spectator, Real.dist_eq] at h
  exact (le_abs_self _).trans (h.trans (Twin.bound ..))

def Scalar.lift (s : Scalar X) (f g : Profile X A) : ℝ :=
  (s.has_lift f g).choose

/-- For a parameterized family of operations, the convergence is uniform. -/
theorem Displays.uniform {ι : Type*} (hx : Displays F x f) (hy : Displays F y g)
    (s : ι → Scalar X) :
    TendstoUniformly (fun n i => (s i).op (x n) (y n)) (fun i => (s i).lift f g) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [(hx.tendsto_cost hy).eventually (gt_mem_nhds hε)] with n hn i
  rw [Real.dist_eq]
  exact (((s i).has_lift f g).choose_spec ⟨_, F.bg n, x n, y n⟩).trans_lt hn

end Profile

end OAI.NumberTheory.Transcendence.Schanuel.Circuit.Particle
