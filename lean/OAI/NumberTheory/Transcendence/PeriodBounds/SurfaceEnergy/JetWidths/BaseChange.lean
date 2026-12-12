module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.EnergySum


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice CAT Circuit Filter JetCost
open scoped Topology Kronecker

variable {ι : Type} {W : Env ι}

section
variable [Sound]

open Lat in
theorem base_change {d : Bulk ι} {A B C : Frame ι}
    (x : Lat W d A) (z : Lat W d C) (M : Mats B A) (N : Mats C B)
    (h : ∀ i, Surj (M i)) :
    (x.guardAlong z (fun i => N i * M i)).push B M h =
      (x.push B M h).guardAlong z N := by
  let L i := N i * M i
  let x' := x.guardAlong z L
  let f (v : Lat W d A) := v.push B M h
  let y' := (f x).guardAlong z N
  change f x' = y'
  obtain ⟨le, a⟩ := le_guardAlong.mp (le_refl x')
  have mono : f x' ≤ f x := push_le.mpr ((x.arrow_push ..).pre le)
  have e : f x' ≤ y' := le_guardAlong.mpr ⟨mono, push_arrow.mpr a⟩
  have g : gap (f x) (f x') ≤ gap x x' := gap_push ..
  rw [gap_eq_inf, gap_eq_inf, inf_eq_right.mpr mono, inf_eq_right.mpr le] at g
  have same : (f x).merge z N = x.merge z L :=
    eq_of_forall_ge_iff fun _ => by unfold f; rw [merge_le, merge_le, push_arrow]
  apply le_antisymm e
  apply gap_eq_zero.mp
  apply le_antisymm _ (gap_nonneg ..)
  rw [gap_eq_inf, inf_eq_right.mpr e]
  have d := defect (f x) z N
  rw [same] at d
  unfold x' at g
  unfold x' y'
  linarith only [d, defect x z L, g]

theorem push_crop {A B C : ThermalReg W.thermalScale} {M : PMat B A} {N : PMat C B}
    (m : Easy A B M) (n : Easy B C N)
    {x : Cell W A} {y : Cell W B} (z : Cell W C) (s : Pushes x y M) :
    Pushes (crop x z (fun i => N i * M i)) (crop y z N) M := by
  have p : W.Fits B.bulk B.bulk := m.peer.back.trans m.peer.fits
  apply Pushes.of_plate (p := m.peer.fits) (q := p) (hs := s.surj) m.peer p
  rw [(n.mul m).crop_plate, n.crop_plate, base_change, s.plate p]

/-- `D` obstructs `x`, and this obstruction maps to obstruction `J₁` and
jet `J₂` in a second problem. A lift `E` annihilated by `J₁` therefore has
`J₂`-image accepted by that jet. -/
theorem relief
    {X Dst A B P : ThermalReg W.thermalScale}
    {x : Cell W X} {d : Cell W Dst}
    {D : PMat Dst X} (hd : Easy X Dst D) (obs : Pushes x d D)
    {a : Cell W A} {b : Cell W B} {u : Cell W P}
    {G : PMat B A} (hg : Easy A B G)
    {F : PMat P A} (hf : Sends (crop a b G) u F)
    {M₁ : PMat A X} (m₁ : Sends x a M₁)
    {M₂ : PMat B X} (m₂ : Sends x b M₂)
    {J₁ : PMat B Dst} (j₁ : Easy Dst B J₁)
    (J₂ : PMat P Dst)
    (e : ∀ᶠ i in W.U,
      M₂ i - G i * M₁ i = J₁ i * D i ∧ F i * M₁ i = J₂ i * D i)
    {v : Cell W P} {E : PMat Dst P} (hv : Sends v d E)
    {T : PMat P P} (k : ∀ᶠ i in W.U, J₁ i * E i = 0 ∧ J₂ i * E i = T i) :
    Sends v u T := by
  have into := push_crop hd j₁ b obs
  have v' : Sends v (crop d b J₁) E := j₁.sends_crop_iff.mpr ⟨hv,
    (Sends.zero v b (hv.peer.trans j₁.peer)).congr' (k.mono fun _ h => h.1.symm)⟩
  have n := j₁.mul hd
  have sa : Sends (crop x b (fun i => J₁ i * D i)) (crop a b G) M₁ := by
    have sm := n.crop_le x b
    apply hg.sends_crop_iff.mpr
    refine ⟨m₁.pre sm, ((m₂.pre sm).sub (n.crop_sends x b)).congr' ?_⟩
    filter_upwards [e] with i h
    rw [← h.1, sub_sub_cancel]
  have out : Sends (crop d b J₁) u J₂ :=
    into.out ((sa.trans hf).congr' (e.mono fun _ h => h.2))
  exact (v'.trans out).congr' (k.mono fun _ h => h.2)

end

open Matrix

/-! ## Scalar blocks amplified on the left -/

section
variable {w : ThermalScale ι} (X : ThermalReg w) (b : ι) {α β γ δ : Type}

def atop (M : Matrix β α ℂ) : Matrix (X b × β) (X b × α) ℂ := 1 ⊗ₖ M

def colAmp (M : Matrix γ (α ⊕ β) ℂ) :=
  fromCols (atop X b M.toCols₁) (atop X b M.toCols₂)

lemma atop_one [DecidableEq α] : atop X b (1 : Matrix α α ℂ) = 1 := by
  exact one_kronecker_one

lemma atop_zero : atop X b (0 : Matrix β α ℂ) = 0 := by simp [atop]

lemma atop_mul [Fintype β] (M : Matrix γ β ℂ) (N : Matrix β α ℂ) :
    atop X b M * atop X b N = atop X b (M * N) := by
  simp only [atop, ← mul_kronecker_mul, Matrix.one_mul]

lemma colAmp_sub (M N : Matrix γ (α ⊕ β) ℂ) :
    colAmp X b M - colAmp X b N = colAmp X b (M - N) := by
  ext ⟨_,_⟩ (⟨_,_⟩ | ⟨_,_⟩) <;> exact (mul_sub ..).symm

lemma colAmp_mul [Fintype γ] (M : Matrix δ γ ℂ) (N : Matrix γ (α ⊕ β) ℂ) :
    atop X b M * colAmp X b N = colAmp X b (M * N) := by
  rw [colAmp, mul_fromCols, atop_mul, atop_mul]
  rfl

end

section
variable {w : ThermalScale ι} (X : ThermalReg w) (b : ι) {N V P R : Type}

lemma split_relief [Fintype N] [Fintype V] [DecidableEq N] [DecidableEq V]
    {M : Matrix (N ⊕ N) (R ⊕ V) ℂ} {G : Matrix N N ℂ} {F : Matrix P N ℂ}
    {D : Matrix V R ℂ} {J : Matrix (N ⊕ P) V ℂ}
    (h : fromRows (fromCols (-G) 1) (fromCols F 0) * M = J * fromCols D 1) :
    colAmp X b M.toRows₂ - atop X b G * colAmp X b M.toRows₁ =
      atop X b J.toRows₁ * fromCols (atop X b D) 1 ∧
    atop X b F * colAmp X b M.toRows₁ =
      atop X b J.toRows₂ * fromCols (atop X b D) 1 := by
  have e : colAmp X b (fromCols D (1 : Matrix V V ℂ)) = fromCols (atop X b D) 1 := by
    rw [colAmp, toCols₁_fromCols, toCols₂_fromCols, atop_one]
  simp only [← e, colAmp_mul, colAmp_sub]
  rw [← fromRows_toRows J, ← fromRows_toRows M, fromRows_mul, fromRows_mul,
    fromRows_ext_iff, fromCols_mul_fromRows, fromCols_mul_fromRows,
    Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.neg_mul, neg_add_eq_sub] at h
  exact ⟨congrArg _ h.1, congrArg _ h.2⟩

lemma split_lift [Fintype V] {J : Matrix (N ⊕ P) V ℂ}
    {E : Matrix V P ℂ} {T : Matrix P P ℂ}
    (h : J * E = fromRows 0 T) :
    atop X b J.toRows₁ * atop X b E = 0 ∧
    atop X b J.toRows₂ * atop X b E = atop X b T := by
  rw [← fromRows_toRows J, fromRows_mul, fromRows_ext_iff] at h
  rw [atop_mul, atop_mul, h.1, h.2, atop_zero]
  exact ⟨rfl,rfl⟩

end

variable {S J : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [Fintype J] [DecidableEq J]
  {s : MeromorphicJets.Seed S J} {P : J → Port S}
  {X : ThermalReg W.thermalScale}
  {n p : ι → ℕ+} {M δ : ℝ}

lemma sends_colAmp [Nonempty J] [Sound] [HasCellAction] [HasInterchange]
    {l m : ι → ℕ+} {B D : ℝ}
    (hl : Span W.thermalScale l B) (hm : Span W.thermalScale m D)
    (hn : Span W.thermalScale n M) (hp : Span W.thermalScale p δ)
    {Q : ∀ b, Matrix (J × Fin (n b)) (MeromorphicJets.Raw J (m b) (l b)) ℂ} {C : ℝ}
    (hQ : ∀ᶠ b in W.U, MeromorphicJets.eBound (Q b) (C * (p b).val) ∧
      ∀ i j, i.1 ≠ MeromorphicJets.dock j → Q b i j = 0)
    (a : J → Cell W X) :
    Sends ((sheet l a).plus (sheet m a) ((hl.shelf J).peer_left (hm.shelf J) X))
      (shift (sheet n a) (C * δ)) (fun b => colAmp X b (Q b)) := by
  apply (sends_cols (X := letter X J l) (Y := letter X J m) (Z := letter X J n)
    (M := overX X fun b => (Q b).toCols₁) (N := overX X fun b => (Q b).toCols₂)).mpr
  exact ⟨sends_sheets hl hn ((hl.shelf J).cheap_exp (hn.shelf J) hp
      (hQ.mono fun _ h i j => h.1 i (.inl j))) _ (hQ.mono fun _ h i j => h.2 i (.inl j)),
    sends_sheets hm hn ((hm.shelf J).cheap_exp (hn.shelf J) hp
      (hQ.mono fun _ h i j => h.1 i (.inr j))) _ (hQ.mono fun _ h i j => h.2 i (.inr j))⟩

/-! ## Other stability helpers -/

variable {r : ℝ}

lemma decay_margin [IsSurface S] [CompactSpace S] [MeromorphicJets.Streams]
    (hp : Legal P) (hs : s.Good P) (hr : Decay s P r)
    {r' : ℝ} (p : 0 < r') (q : r' < r) :
    ∃ b > 0, ∀ e, (∀ i, e i < b) →
      Legal (widen P e) ∧ s.Good (widen P e) ∧ Decay s (widen P e) r' := by
  have h := MeromorphicJets.Streams.current hp hs
  obtain ⟨d,hd,_,k⟩ := seed_margin hp h
  obtain ⟨C,hC,c⟩ := hr.bound
  let a := (r - r') / 2
  have ha : 0 < a := half_pos (sub_pos.mpr q)
  refine ⟨min d a, lt_min hd ha, fun e he => ?_⟩
  obtain ⟨l,g⟩ := k e (fun i => (he i).trans_le (min_le_left ..))
  refine ⟨l,g,p, C * Real.exp a, by positivity, fun i j m l => ?_⟩
  unfold widen
  rw [h.scale, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  refine (mul_le_mul_of_nonneg_right (c i j m l) (Real.exp_nonneg _)).trans ?_
  simp only [mul_assoc, ← Real.exp_add]
  gcongr 2
  have k i (n : ℕ) (hi : (n : ℝ) ≤ max (m : ℝ) l) :
      e i * n ≤ a * max (m : ℝ) l :=
    mul_le_mul ((he i).le.trans (min_le_right ..)) hi (by positivity) ha.le
  have ej : e j ≤ a := (he j).le.trans (min_le_right ..)
  linarith only [k i m (le_max_left ..), k j l (le_max_right ..), ej,
    show r * max (m : ℝ) l = (2 * a + r') * max (m : ℝ) l by unfold a; ring]

variable [Nonempty J] [Sound] [HasCellAction]

lemma erase {G' : PMat (letter X J n) (letter X J n)}
    (hr : Decay s P r)
    {R : ℝ} (hf : Fare W.thermalScale (G' - graphMat s P X n) (-(2 * R)))
    {a : J → Cell W X} (ha : ∀ i, Strip (a i) (cellO W X) R) :
    Easy _ _ G' ∧ crop (sheet n a) (sheet n a) G' = page s P n a ∧
    leak (sheet n a) (sheet n a) G' =
      leak (sheet n a) (sheet n a) (graphMat s P X n) := by
  have g := hr.easy X n
  have k := (Easy.of g.peer hf).add g
  rw [sub_add_cancel] at k
  have d := sends_strip (sheet_strip n ha) (sheet_strip n ha) g.peer le_rfl hf
  have e : crop (sheet n a) (sheet n a) G' = page s P n a := by
    refine eq_of_forall_le_iff fun _ => ?_
    rw [page, k.le_crop, g.le_crop]
    exact ⟨fun ⟨l, h⟩ => ⟨l, (h.sub (d.pre l)).congr fun _ => sub_sub_cancel ..⟩,
      fun ⟨l, h⟩ => ⟨l, ((d.pre l).add h).congr fun _ => sub_add_cancel ..⟩⟩
  refine ⟨k,e,?_⟩
  rw [k.leak_crop, g.leak_crop, e]; rfl

lemma erase_tail (hr : Decay s P r) (hn : Span W.thermalScale n M)
    {l : ι → ℕ+} {R L : ℝ} (hl : Span W.thermalScale l L) (k : 2 * R ≤ r * L)
    {a : J → Cell W X} (ha : ∀ i, Strip (a i) (cellO W X) R) :
    let G' := graphMat s P X n - overX X (curveTail s P n l)
    Easy _ _ G' ∧ crop (sheet n a) (sheet n a) G' = page s P n a ∧
    leak (sheet n a) (sheet n a) G' =
      leak (sheet n a) (sheet n a) (graphMat s P X n) := by
  apply erase hr _ ha
  rw [sub_sub_cancel_left]
  exact (fare_overX X (hr.tail hn hl)).neg.mono (by linarith)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths
