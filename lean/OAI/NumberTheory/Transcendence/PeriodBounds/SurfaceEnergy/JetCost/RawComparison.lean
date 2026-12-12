module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.GraphData
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.ModeShifts
import OAI.NumberTheory.Transcendence.Schanuel.CAT.PointedLimit
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.Width

/-!
# Transport comparison for raw states

Applies MeromorphicJets to bound the total leak of meromorphic transport
by that of the full graph. This is where the degree gain
`1 / Nat.card J` is implemented.

reuse the stronger decay API in JetWidths.Width.
See JetCost.MetricFlow notice incl credit, applying here too.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit Disk ShiftedLattice CAT Filter Topology Matrix
open scoped Kronecker

variable {ι J : Type}

section
variable [Sound] {W : Env ι} {X Y Z : ThermalReg W.thermalScale}
  {x : Cell W X} {y : Cell W Y} {z : Cell W Z}
  {d : Bulk ι} {a b : ℝ} {M M' : PMat Y X} {N : PMat Z Y}

structure Paid (d : Bulk ι) (x : Cell W X) (y : Cell W Y)
    (M : PMat Y X) (a : ℝ) : Prop where
  easy : Easy X Y M
  bound : W.Fits Y.bulk d → dLeak d x y M ≤ a

lemma Easy.free (h : Easy X Y M) (s : Sends x y M) :
    Paid d x y M 0 :=
  ⟨h, fun _ => (h.dLeak_zero s d).le⟩

lemma Paid.add (h : Paid d x y M a) (k : Paid d x y M' b) :
    Paid d x y (M + M') (a + b) :=
  ⟨h.easy.add k.easy, fun p =>
    (h.easy.dLeak_add k.easy x y p).trans (add_le_add (h.bound p) (k.bound p))⟩

lemma Paid.mul (k : Paid d y z N b) (h : Paid d x y M a) :
    Paid d x z (fun i => N i * M i) (a + b) :=
  ⟨k.easy.mul h.easy, fun p =>
    (h.easy.dLeak_mul k.easy x y z p).trans (add_le_add
      (h.bound (k.easy.peer.fits.trans p)) (k.bound p))⟩

end

section
variable {w : ThermalScale ι} {Y Z : ThermalReg w}

lemma easy_sum {M : J → PMat Z Y} (s : Finset J)
    (p : ComparableDims w Y Z) (h : ∀ j, Easy Y Z (M j)) :
    Easy Y Z (fun i => ∑ j ∈ s, M j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Easy.zero p
  | insert j s hj ih => simp only [Finset.sum_insert hj]; exact (h j).add ih

variable [Fintype J] {X : J → ThermalReg w} {m : ∀ j, PMat Y (X j)}

lemma Cleave.col_easy {M : PMat Z Y} (h : Cleave Y X m)
    (k : ∀ j, Easy (X j) Z (fun i => M i * m j i)) :
    Easy Y Z M := by
  obtain ⟨j⟩ := h.nonempty
  apply (easy_sum Finset.univ ((h.peer j).symm.trans (k j).peer)
    (fun t => (k t).mul (h.easy' t))).congr
  exact .of_forall fun i => by
    simp only [Matrix.mul_assoc, ← Matrix.mul_sum, h.sum, Matrix.mul_one]

lemma Cleave.block_easy {U : J → ThermalReg w} {n : ∀ j, PMat Z (U j)}
    {M : PMat Z Y} {b : ∀ j, PMat (U j) (X j)}
    (h : Cleave Y X m) (k : Cleave Z U n)
    (hb : ∀ j, Easy (X j) (U j) (b j))
    (e : ∀ j i, M i * m j i = n j i * b j i) :
    Easy Y Z M :=
  h.col_easy fun j => ((k.easy j).mul (hb j)).congr (.of_forall fun i => (e j i).symm)

end

variable [Fintype J] [DecidableEq J] [Nonempty J]

section

variable {w : ThermalScale ι} {X D E : ThermalReg w}

lemma cleave_reel_col {M : PMat (reel X E J) (reel X D J)}
    {b : J → PMat (X ◇ E) (X ◇ D)}
    (h : ∀ i j k x z y d, M i (x,j,z) (y,k,d) =
      if j = k then b k i (x,z) (y,d) else 0) (k : J) (i) :
    M i * striplet X D k i = striplet X E k i * b k i := by
  rw [mul_striplet]
  ext ⟨x,j,z⟩ ⟨y,d⟩
  change J at j
  simp [Matrix.mul_apply, striplet_apply, Fintype.sum_prod_type, h, ite_and, eq_comm]

variable {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]

def sheets (X D : ThermalReg w) (f : J → K) :
    PMat (reel X D J) (reel X D K) :=
  fun _ => probe fun p => (p.1, f p.2.1, p.2.2)

lemma sheets_comp (X D : ThermalReg w) (f : J → K) (j : J) (i) :
    (striplet X D j i)ᴴ * sheets X D f i = (striplet X D (f j) i)ᴴ := by
  rw [striplet_star_mul, striplet, conjTranspose_conjTranspose]
  rfl

lemma sheets_column (X D : ThermalReg w) (f : J → K) (j : J) (i) :
    (sheets X D f i)ᴴ * striplet X D j i = striplet X D (f j) i := by
  apply conjTranspose_injective
  rw [conjTranspose_mul, conjTranspose_conjTranspose, sheets_comp]

lemma sheets_easy_both (X D : ThermalReg w) (f : J → K) :
    Easy (reel X D K) (reel X D J) (sheets X D f) ∧
    Easy (reel X D J) (reel X D K) (fun i => (sheets X D f i)ᴴ) := by
  have h := (cleave_striplet J X D).col_easy (M := fun i => (sheets X D f i)ᴴ)
    (fun j => ((cleave_striplet ..).easy (f j)).congr
      (.of_forall fun _ => (sheets_column ..).symm))
  obtain ⟨_,F⟩ := h.exists_fare
  exact ⟨.of h.peer.symm (by simpa using F.conjTranspose),h⟩

end

section

variable [Sound] [HasCellAction] {W : Env ι} {X : ThermalReg W.thermalScale} {d : Bulk ι}

variable {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]

lemma paid_sheets (D : ThermalReg W.thermalScale) (f : J → K) (x : K → Cell W X) :
    Paid d (film D x) (film D (x ∘ f)) (sheets X D f) 0 :=
  (sheets_easy_both X D f).1.free ((splice_film ..).sends_to_iff.mpr fun j =>
    ((splice_film D x).right (f j)).congr fun _ => (sheets_comp ..).symm)

lemma paid_sheets_adj (D : ThermalReg W.thermalScale) (f : J → K) (x : K → Cell W X) :
    Paid d (film D (x ∘ f)) (film D x) (fun i => (sheets X D f i)ᴴ) 0 :=
  (sheets_easy_both X D f).2.free ((splice_film ..).sends_iff.mpr fun j =>
    ((splice_film D x).left (f j)).congr fun _ => (sheets_column ..).symm)

end

abbrev wharf (w : ThermalScale ι) (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (l : ι → ℕ+) :=
  ThermalReg.const w J ◇ pmodes w l

section

variable {w : ThermalScale ι} {X : ThermalReg w} {l m : ι → ℕ+}

def wheel (U : J → X ⇝ X) (n : ι → ℕ+) :
    PMat (X ◇ wharf w J n) (X ◇ wharf w J n) :=
  fun i => MeromorphicJets.swivel (fun j => (U j).mat i) (n i)

def fleet (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (T : TransferMatrix X l m) :
    PMat (X ◇ wharf w J m) (X ◇ wharf w J l) :=
  fun i => MeromorphicJets.batch J (T i)

lemma Rotates.fare {g : X ⇝ X} (h : Rotates g) : Fare w g.mat 0 := .orth h

lemma Rotates.easy {g : X ⇝ X} (h : Rotates g) : Easy X X g.mat :=
  .of (.refl _) h.fare

lemma Rotates.inv {g : X ⇝ X} (h : Rotates g) : Rotates (invG g) := by
  intro i
  rw [MatrixIso.mat_invG]
  have e : g.back i = (g.mat i)ᴴ := left_inv_eq_right_inv (g.backward i) (h i)
  rw [e, conjTranspose_conjTranspose, ← e, g.backward]

end

section

variable [Sound] [HasCellAction] {W : Env ι} {X : ThermalReg W.thermalScale}
  {l m n : ι → ℕ+} {d : Bulk ι} {a : ℝ}

abbrev wave (n : ι → ℕ+) (x : J → Cell W X) : Cell W (X ◇ wharf W.thermalScale J n) :=
  film (pmodes W.thermalScale n) x

abbrev monoWave (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (n : ι → ℕ+) (x : Cell W X) :=
  wave n (fun _ : J => x)

lemma paid_wheel [HasInterchange] {x y : J → Cell W X} (U : J → X ⇝ X)
    (hU : ∀ j, Rotates (U j)) (h : ∀ j, run (U j) (x j) = y j) :
    Paid d (wave n x) (wave n y) (wheel U n) 0 := by
  let D := pmodes W.thermalScale n
  let b (j) : PMat (X ◇ D) (X ◇ D) := fun i => (U j).mat i ⊗ₖ 1
  have e := cleave_reel_col (M := wheel U n) (b := b) (by
    intro i j k _ z _ t
    by_cases jk : j = k
    · subst j; simp [wheel, MeromorphicJets.swivel, b, Matrix.one_apply]
    · simp [wheel, MeromorphicJets.swivel, jk])
  apply ((cleave_striplet ..).block_easy (cleave_striplet ..)
    (fun j => (hU j).easy.amp D) e).free
  apply ((splice_film ..).block_sends_iff (splice_film ..) e).mpr
  intro j
  rw [← h j]
  exact (Cell.pushes_run ..).sends.pack_left _

lemma dLeak_fleet {T : TransferMatrix X l m} (h : Easy _ _ T)
    (p : W.Fits (X ◇ wharf W.thermalScale J m).bulk d) (x y : Cell W X) :
    Easy _ _ (fleet J T) ∧
    dLeak d (monoWave J l x) (monoWave J m y) (fleet J T) =
      Fintype.card J * dLeak d (x ⊠ cellO W _) (y ⊠ cellO W _) T := by
  have e := cleave_reel_col (M := fleet J T) (b := fun _ => T)
    (by intros; rfl)
  have k := (cleave_striplet ..).block_easy (cleave_striplet ..) (fun _ => h) e
  refine ⟨k, ?_⟩
  rw [(splice_film ..).block_dLeak (splice_film ..) k (fun _ => h) e p]
  simp

lemma paid_amp [HasInterchange] (x : Cell W X) {M : PMat (wharf W.thermalScale J m) (wharf W.thermalScale J l)}
    (p : ComparableDims W.thermalScale (wharf W.thermalScale J l) (wharf W.thermalScale J m)) (h : Fare W M 0) :
    Paid d (monoWave J l x) (monoWave J m x) (fun i => 1 ⊗ₖ M i) 0 := by
  rw [monoWave, monoWave, wave, wave, film_const, film_const]
  exact ((Easy.of p h).ampLeft X).free ((Sends.origin_zero p h).pack_right x)

omit [HasCellAction] in
lemma Paid.low_rank {Y : ThermalReg W.thermalScale} {x : Cell W X} {y : Cell W Y}
    {M N : PMat Y X}
    (h : Paid d x y N a) (k : Easy X Y M)
    (low : ∀ b > (0 : ℝ), ∀ᶠ i in W.U, ↑(M i - N i).rank / Y.dim i ≤ b) :
    Paid d x y M a := by
  have e : Easy X Y (M - N) := by
    rw [sub_eq_add_neg]
    exact k.add h.easy.neg
  have r : Paid d x y (M - N) 0 :=
    ⟨e, fun _ => by rw [dLeak, e.leak_vanish low, mul_zero]⟩
  simpa using r.add h

lemma paid_negligible [Stabilize.{1,1}] [HasInterchange]
    (x y : Cell W X) {M : PMat X X} (h : ∀ r, Fare W M r) :
    Paid d x y M 0 :=
  let e := Easy.of (.refl _) (h 0)
  ⟨e, fun _ => by
    rw [dLeak, ← e.sLeak_pure, e.sLeak_negligible (ample_pure _) (ample_pure _) h, mul_zero]⟩

end

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

section
variable {w : ThermalScale ι}

abbrev graphAmp (P : J → Port S) (s : MeromorphicJets.Seed S J) (X : ThermalReg w) (n : ι → ℕ+) :
    PMat (X ◇ wharf w J n) (X ◇ wharf w J n) :=
  fun i => 1 ⊗ₖ s.mat P (n i) (n i)

omit [Nonempty J] in
lemma graph_fare {P : J → Port S} {s : MeromorphicJets.Seed S J} {n : ι → ℕ+}
    (h : MeromorphicJets.Current s P) (_ : Sized w n) :
    Fare w (fun i => s.mat P (n i) (n i)) 0 := by
  obtain ⟨_,k⟩ := JetWidths.exists_decay_of_add h.decay
  exact k.fare_curve w n n

lemma graphAmp_easy {P : J → Port S} {s : MeromorphicJets.Seed S J} {n : ι → ℕ+}
    (h : MeromorphicJets.Current s P) (X : ThermalReg w) (_ : Sized w n) :
    Easy _ _ (graphAmp P s X n) := by
  obtain ⟨_,k⟩ := JetWidths.exists_decay_of_add h.decay
  exact k.easy X n

lemma block_eq (P : J ⊕ J → Port S) (s : MeromorphicJets.Seed S (J ⊕ J))
    (X : ThermalReg w) (n : ι → ℕ+) (i) :
    (1 : Matrix (X i) (X i) ℂ) ⊗ₖ s.block P (n i) (n i) =
    sheets X (pmodes w n) Sum.inr i * graphAmp P s X n i *
      (sheets X (pmodes w n) Sum.inl i)ᴴ := by
  rw [sheets, sheets, probe_mul]
  apply conjTranspose_injective
  rw [conjTranspose_mul, conjTranspose_conjTranspose, probe_mul]
  rfl

end

variable {P : J ⊕ J → Port S} {s : MeromorphicJets.Seed S (J ⊕ J)}
  {l m n : ι → ℕ+}

section
variable {w : ThermalScale ι} {X : ThermalReg w}

abbrev scalarAmp (X : ThermalReg w) {D E : ThermalReg w} (M : PMat E D) :
    PMat (X ◇ E) (X ◇ D) :=
  fun i => 1 ⊗ₖ M i

abbrev bridge (P : J ⊕ J → Port S) (s : MeromorphicJets.Seed S (J ⊕ J)) (X : ThermalReg w)
    (E : PMat (wharf w J n) (wharf w J n)) :
    PMat (X ◇ wharf w J n) (X ◇ wharf w J n) :=
  fun i => 1 ⊗ₖ (s.block P (n i) (n i) + E i)

/-- The sluice sandwich, including E. -/
abbrev convoy (P : J ⊕ J → Port S) (s : MeromorphicJets.Seed S (J ⊕ J)) (U V : J → X ⇝ X)
    (A : PMat (wharf w J n) (wharf w J l)) (B : PMat (wharf w J m) (wharf w J n))
    (E : PMat (wharf w J n) (wharf w J n)) :
    PMat (X ◇ wharf w J m) (X ◇ wharf w J l) :=
  fun i =>
    scalarAmp X B i * wheel (fun j => invG (V j)) n i *
      bridge P s X E i * wheel U n i * scalarAmp X A i

end

section

variable [Sound] [HasCellAction] [Stabilize.{1,1}] [HasInterchange]
  {W : Env ι} {X : ThermalReg W.thermalScale} {d : Bulk ι} {c : ℝ}
  {E : PMat (wharf W.thermalScale J n) (wharf W.thermalScale J n)}

lemma Paid.bridge_bound {z : J ⊕ J → Cell W X}
    (h : Paid d (wave n z) (wave n z) (graphAmp P s X n) c)
    (hE : ∀ r, Fare W E r) :
    Paid d (wave n (z ∘ Sum.inl)) (wave n (z ∘ Sum.inr)) (bridge P s X E) c := by
  let D := pmodes W.thermalScale n
  have neg : ∀ r, Fare W (scalarAmp X E) r := by
    intro r
    rw [← zero_add r]
    exact Fare.one.kron (hE r)
  rw [show bridge P s X E = (fun i =>
      sheets X D Sum.inr i * graphAmp P s X n i * (sheets X D Sum.inl i)ᴴ) +
      scalarAmp X E from funext fun i => by
        rw [bridge, kronecker_add, block_eq P s X]; rfl]
  have h' := ((paid_sheets D Sum.inr z).mul h).mul (paid_sheets_adj D Sum.inl z)
  have t := h'.add (paid_negligible _ _ neg)
  rw [add_zero, zero_add, add_zero] at t
  exact t

lemma Paid.convoy_bound
    {U V : J → X ⇝ X} {x y : Cell W X} {T : TransferMatrix X l m}
    {A : PMat (wharf W.thermalScale J n) (wharf W.thermalScale J l)}
    {B : PMat (wharf W.thermalScale J m) (wharf W.thermalScale J n)}
    (h : Paid d (wave n (lifted U V x y)) (wave n (lifted U V x y))
      (graphAmp P s X n) c)
    (ht : Passage P U V T) (hn : Sized W.thermalScale n)
    (hA : Fare W A 0) (hB : Fare W B 0) (hE : ∀ r, Fare W E r) :
    Paid d (monoWave J l x) (monoWave J m y) (convoy P s U V A B E) c := by
  have dn := hn.span.const J
  have pin := paid_amp (d := d) x ((ht.left.span.const J).peer dn) hA
  have pout := paid_amp (d := d) y (dn.peer (ht.right.span.const J)) hB
  let px := lifted U V x y
  have p := pout.mul (paid_wheel (x := px ∘ Sum.inr) (fun j => invG (V j))
    (fun j => (ht.output j).inv) (fun _ => run_inv ..))
  have p := p.mul (h.bridge_bound hE)
  have p := p.mul (paid_wheel (x := fun _ => x) U ht.input (fun _ => rfl))
  have p := p.mul pin
  simp only [zero_add, add_zero] at p
  exact p

end

section
variable {w : ThermalScale ι} {X : ThermalReg w}

omit [Nonempty J] in
lemma Passage.sluice [IsSurface S] [CompactSpace S] [MeromorphicJets.Streams]
    {U V : J → X ⇝ X} {T : TransferMatrix X l m}
    (h : Passage P U V T) (hs : s.Good P) (hn : Sized w n)
    (hn' : ∀ᶠ i in w.U, 2 * (l i).val ≤ (n i).val ∧ 2 * (m i).val ≤ (n i).val) :
    ∃ K, ∃ ε : ι → ℝ, Tendsto ε w.U (𝓝[>] 0) ∧
      ∀ᶠ i in w.U, s.JetFactorization P K (n i) (ε i) (fun j => (U j).mat i)
        (fun j => (invG (V j)).mat i) (T i) := by
  obtain ⟨D,δ,η,hd,d,e,t⟩ := h.realizes
  obtain ⟨K,hk⟩ := MeromorphicJets.Streams.sluices h.legal hs hd
  have seq (k : ℕ) : ∀ᶠ i in w.U, s.JetFactorization P K (n i) (1 / (k + 1 : ℝ))
      (fun j => (U j).mat i) (fun j => (invG (V j)).mat i) (T i) := by
    obtain ⟨r,hr,z⟩ := hk (1 / (k + 1 : ℝ)) (by positivity)
    filter_upwards [hn.to_top.eventually z, hn', t, d.norm.eventually
      (ge_mem_nhds (by simpa using hr)), e.norm.eventually
      (ge_mem_nhds (by simpa using hr))] with i hi ni ti di ei
    exact hi _ _ _ _ (fun j => (V j).backward i) _ _ ni.1 ni.2 _ _ di ei _ ti
  have : UL.Free w.U := ⟨_, hn.to_top⟩
  obtain ⟨k,hk,seq⟩ := UL.diagonal seq
  exact ⟨K,fun i => 1 / (k i + 1 : ℝ), tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat.comp hk,
      .of_forall (fun _ => Set.mem_Ioi.mpr (by positivity))⟩, seq⟩

private lemma pick {F : Filter ι} {A : ι → Type} [∀ i, Nonempty (A i)] {p : ∀ i, A i → Prop}
    (h : ∀ᶠ i in F, ∃ a, p i a) :
    ∃ a : ∀ i, A i, ∀ᶠ i in F, p i (a i) :=
  ⟨fun i => Classical.epsilon (p i), h.mono fun _ => Classical.epsilon_spec⟩

private lemma fare_error {Y : ThermalReg w} {E : PMat Y Y} {a : ℝ}
    (h : SpanAt (modeBulk w) Y a) (hn : Sized w n)
    {ε : ι → ℝ} (he : Tendsto ε w.U (𝓝[>] 0))
    (hE : ∀ᶠ i in w.U, MeromorphicJets.eBound (E i) (-(ε i)⁻¹ * ↑(n i).val))
    (r : ℝ) :
    Fare w E r := by
  let c := r / widthOf w n
  rw [← div_mul_cancel₀ r hn.pos.ne']
  apply h.fare h (hn.const_mul c)
  filter_upwards [hE, (tendsto_inv_nhdsGT_zero.comp he).eventually (eventually_ge_atTop (-c))]
    with i hi e y x
  exact (hi ..).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le.mp e) (Nat.cast_nonneg _)))

lemma Passage.exists_convoy [IsSurface S] [CompactSpace S] [MeromorphicJets.Streams]
    {U V : J → X ⇝ X} {T : TransferMatrix X l m}
    (h : Passage P U V T) (hs : s.Good P) (hn : Sized w n)
    (hn' : ∀ᶠ i in w.U, 2 * (l i).val ≤ (n i).val ∧ 2 * (m i).val ≤ (n i).val) :
    ∃ (A : PMat (wharf w J n) (wharf w J l)) (B : PMat (wharf w J m) (wharf w J n))
      (E : PMat (wharf w J n) (wharf w J n))
      (K : ℕ),
      Fare w A 0 ∧ Fare w B 0 ∧ (∀ r, Fare w E r) ∧
        ∀ᶠ i in w.U, (fleet J T i - convoy P s U V A B E i).rank ≤ K * Fintype.card (X i) := by
  obtain ⟨K,ε,he,hi⟩ := h.sluice hs hn hn'
  obtain ⟨A,hi⟩ := pick hi
  obtain ⟨B,hi⟩ := pick hi
  obtain ⟨E,hi⟩ := pick hi
  simp only [eventually_and] at hi
  have hc := hn.mul (tendsto_nhdsWithin_iff.mp he).1
  rw [zero_mul] at hc
  have dn := hn.span.const J
  exact ⟨A,B,E,K,(h.left.span.const J).fare dn hc hi.1,
    dn.fare (h.right.span.const J) hc hi.2.1, fare_error dn hn he hi.2.2.1, hi.2.2.2⟩

end

private lemma low_dim {w : ThermalScale ι} {X Y : ThermalReg w} {a : ℝ}
    (h : SpanAt (feeBulk X) Y a) (K : ℝ) :
    Tendsto (fun i => K * X.dim i / Y.dim i) w.U (𝓝 0) := by
  have k := ((temp_lim w).const_mul K).div h.lim h.pos.ne'
  rw [mul_zero, zero_div] at k
  refine k.congr fun i => ?_
  rw [Pi.div_apply]
  rw [div_div_eq_mul_div, feeBulk, Bulk.mul_apply]
  congr 1
  change K * w.temp i * (X.dim i * (w.temp i)⁻¹) = _
  rw [mul_comm (X.dim i), ← mul_assoc, mul_inv_cancel_right₀ (w.temp_pos i).ne']

variable [IsSurface S] [CompactSpace S] [MeromorphicJets.Streams]
  [Sound] [HasCellAction] [Stabilize.{1,1}] [HasInterchange]
  {W : Env ι} {X : ThermalReg W.thermalScale} {U V : J → X ⇝ X} {T : TransferMatrix X l m}

theorem Passage.dLeak_bound
    (h : Passage P U V T) (hs : s.Good P) (hn : Sized W.thermalScale n)
    (hn' : ∀ᶠ i in W.U, 2 * (l i).val ≤ (n i).val ∧ 2 * (m i).val ≤ (n i).val)
    (x y : Cell W X) :
    Fintype.card J * dLeak (feeBulk X) (x ⊠ cellO W _) (y ⊠ cellO W _) T ≤
      dLeak (feeBulk X) (wave n (lifted U V x y)) (wave n (lifted U V x y))
        (graphAmp P s X n) := by
  have g := graphAmp_easy (MeromorphicJets.Streams.current h.legal hs) X hn
  let z := wave n (lifted U V x y)
  have p : Paid (feeBulk X) z z _ _ := ⟨g, fun _ => le_rfl⟩
  obtain ⟨A,B,E,K,hA,hB,hE,error⟩ := h.exists_convoy hs hn hn'
  have k := p.convoy_bound h hn hA hB hE
  have dy := (h.right.span.const J).boost X
  obtain ⟨e,a⟩ := dLeak_fleet h.easy dy.fits x y
  rw [← a]
  refine (k.low_rank e ?_).bound dy.fits
  intro b hb
  filter_upwards [error, (low_dim dy K).eventually (ge_mem_nhds hb)] with i hi t
  refine le_trans (div_le_div_of_nonneg_right ?_ ((X ◇ wharf W.thermalScale J m).dim_pos i).le) t
  exact (Nat.cast_le.mpr hi).trans_eq (Nat.cast_mul ..)

omit [Stabilize.{1,1}] [HasInterchange] [MeromorphicJets.Streams] in
lemma dLeak_wave {n : ι → ℕ+} (hn : Sized W.thermalScale n) (z y : J → Cell W X)
    (M : PMat (X ◇ wharf W.thermalScale J n) (X ◇ wharf W.thermalScale J n)) :
    dLeak (feeBulk X) (wave n z) (wave n y) M =
      (Fintype.card J * widthOf W.thermalScale n) * leak (wave n z) (wave n y) M := by
  rw [dLeak, ← ((hn.span.const J).boost X).at_env]

/-- Bound from cost of the graph at sufficiently long cutoffs. -/
theorem Passage.raw_bound
    (h : Passage P U V T) (hs : s.Good P) (x y : Cell W X) (c : ℝ)
    (large : ∀ b : ℝ, ∃ n, Sized W.thermalScale n ∧ b < widthOf W.thermalScale n ∧
      2 * Real.pi * dLeak (feeBulk X) (wave n (lifted U V x y)) (wave n (lifted U V x y))
        (graphAmp P s X n) ≤ c) :
    2 * Real.pi * widthOf W.thermalScale m * leak (x ⊠ cellO W _) (y ⊠ cellO W _) T ≤
      c / Nat.card J := by
  obtain ⟨n,hn,w,g⟩ := large (max (2 * widthOf W.thermalScale l) (2 * widthOf W.thermalScale m))
  have ll := h.left.lt_mul hn (a := 2) (b := 1) (by simpa using (max_lt_iff.mp w).1)
  have rr := h.right.lt_mul hn (a := 2) (b := 1) (by simpa using (max_lt_iff.mp w).2)
  simp only [one_mul] at ll rr
  have k := h.dLeak_bound hs hn ((ll.and rr).mono fun _ e => ⟨e.1.le,e.2.le⟩) x y
  rw [Nat.card_eq_fintype_card, le_div_iff₀' (by positivity : (0:ℝ) < Fintype.card J),
    mul_assoc (2 * Real.pi), mul_left_comm, ← (h.right.span.boost X).at_env]
  exact (mul_le_mul_of_nonneg_left k (by positivity)).trans g

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
