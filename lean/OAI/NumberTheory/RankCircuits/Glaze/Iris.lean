module
-- OAI.NumberTheory.EllipticRank changes: flash shift depends only on registry within each tile.
public import OAI.NumberTheory.RankCircuits.Glaze.Pair
public import OAI.NumberTheory.RankCircuits.Glaze.Rail
public import OAI.NumberTheory.RankCircuits.Harp.Shield
public import OAI.NumberTheory.RankCircuits.Harp.Range

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze

open EC Igneous Harp Square NSA Growth ScaleSeq NumberField

/-- One conjugate pair. -/
@[internal] def Hue (E : Env) : Obj := ★[j := job E](InfinitePlace j.K)

variable {E : Env}

/-- Actor after an axial stroke. -/
@[internal] def shift (i : Axis) (z : GridM E) : HPerm (Actor E) :=
  ★(nudge i z)

/-- Grid point, transported radius (master integer units). -/
@[internal] def ray (v : Hue E) (z : GridM E) : ℝˢ :=
  ★[j := job E]((j.d : ℝ) * ‖E.auto (j.arch v.embedding) z‖)

/-- Payload pixel. -/
abbrev Pixel (E : Env) := Hue E ×ᵢ Actor E

/-- Repaint actor by nearby reference. -/
abbrev Rule (E : Env) := Hue E ⟶ᵢ Actor E ⟶ᵢ Actor E

/-- Sparse real budget. -/
@[trop_unfold] abbrev glazeCap := tiltBudget * Q 2000

@[internal] def Spots (F : Rule E) (M : ActorMat E) : Prop :=
  ★[n := pencilWidthN, w := glazeCap](
    ∀ v, Lantern w (1/(n:ℝ)) (-((n:ℝ)^2)/4)
      (fun a b => F v a = F v b) (M.map v.embedding))

@[internal] def Flash (r : Row) (t : ℝˢ) (v : Hue E) (f : Actor E ⟶ᵢ Actor E) : Prop :=
  ∀ b ρ, ∃ (i : Col) (z : GridM E),
    (∀ a, ifst a = b → ifst (isnd a) = ρ → shift (ipair r i) z a = f a) ∧
    price E r t i * ray v z ^ 2 ≤ pencilWidth ^ 16

@[internal] def Frost (r : Row) (t : ℝˢ) (M : ActorMat E) : Prop :=
  ∃ F : Rule E, (∀ v, Flash r t v (F v)) ∧ Spots F M

variable (r : Row) (t : ℝˢ)

@[internal] private def pip (i : Axis) (c : ℕˢ) (f : GridM E ⟶ᵢ (field E).K) (k : ℕˢ) :
    ActorMat E := ★(reed c i (fun p => f p ^ k))

@[internal] private def Soft (f : GridM E ⟶ᵢ (field E).K) : Prop :=
  ★[j := job E](
    ∃ d ≤ 4, ∀ (m : ℕ) [NeZero m] (h : m ∣ j.d),
      E.T.Localizes d (fun p => j.incl (f (Grid.inc h p))))

private theorem freeze (i : Axis) (c : ℕˢ) (cd : ★[j := job E](c ∣ j.d))
    (f : GridM E ⟶ᵢ (field E).K) (soft : Soft f) (cheap : ∀ p, Ward E (pebble E) 0 (f p))
    (k : ℕˢ) (ks : (k:ℝˢ) ≤ tiltBudget * Q 1200 * 2) :
    ∃ F : Rule E, (∀ v ρ, ∃ z, (∀ a, ifst (isnd a) = ρ → shift i z a = F v a) ∧
      ray v z ≤ c * (pencilWidthN:ℝˢ)^8) ∧
        Spots F (pip i c f k) := by
  obtain ⟨u,up,size,peb,cost,nlo,gap,klo,tiny⟩ : ∃ u : ℝˢ, 1 ≤ u ∧
      2*hlog (master E) ≤ u ∧ 0+(pebble E : ℝˢ) ≤ u ∧
      20*((k:ℝˢ)+1)*(u+u) ≤ glazeCap ∧ 100 ≤ (pencilWidthN:ℝˢ) ∧
      std (2*(E.Cgeo:ℝ)^3) < (pencilWidthN:ℝˢ) ∧ (k:ℝˢ) ≤ pencilWidthN ∧
      4*((k:ℝˢ)+1)*(u+u) ≤ (pencilWidthN:ℝˢ)^2 := ⟨Q 700,by trop⟩
  standardize with cd soft cheap up size peb cost nlo gap klo tiny
  rename_i j _ _ _ N
  obtain ⟨m,e⟩ := cd
  rw [mul_comm] at e
  have h : m ∣ j.d := ⟨c,e⟩
  have dp := NeZero.pos j.d
  let : NeZero m := ⟨fun hm => by rw [e,hm,zero_mul] at dp; exact lt_irrefl _ dp⟩
  have sm : (m:ℝ)^2 ≤ Real.exp u := by
    apply le_trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.le_of_dvd dp h)) _)
    exact (Real.log_le_iff_le_exp (by positivity)).mp (by rw [Real.log_pow]; exact size)
  obtain ⟨d,dlo,loc⟩ := soft
  push_cast at cost tiny
  choose F w l using fun v : InfinitePlace j.K =>
    freeze_reed e h i f v.embedding (by exact_mod_cast nlo) gap (loc m h) dlo up sm
      (fun p => ((cheap p).arch _).trans (Real.exp_le_exp.mpr peb)) k (by exact_mod_cast klo) tiny
  exact ⟨F,w,fun v => (l v).mono cost le_rfl le_rfl⟩

lemma ray_nn (v : Hue E) (z : GridM E) : 0 ≤ ray v z := by standardize; positivity

private theorem frost_pip (i : Col) (c : ℕˢ) (cd : ★[j := job E](c ∣ j.d))
    (cp : price E r t i * (c:ℝˢ)^2 ≤ 1)
    (f : GridM E ⟶ᵢ (field E).K) (soft : Soft f) (cheap : ∀ p, Ward E (pebble E) 0 (f p))
    (k : ℕˢ) (ks : (k:ℝˢ) ≤ tiltBudget * Q 1200 * 2) :
    Frost r t (pip (ipair r i) c f k) := by
  obtain ⟨F,w,l⟩ := freeze (ipair r i) c cd f soft cheap k ks
  refine ⟨F,fun v _ ρ => ?_,l⟩
  obtain ⟨z,e,b⟩ := w v ρ
  refine ⟨i,z,fun a _ => e a, ?_⟩
  rw [pencilWidthN_cast] at b
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ray_nn ..) b 2)
    (price_pos E r t i).le).trans ?_
  rw [mul_pow,←pow_mul,←mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg (by trop : 0 ≤ pencilWidth) _) cp

/-- Spectral matrix on actors. -/
abbrev icon (a : Note E) : ActorMat E := play (noteLine a)

private theorem price_le (ht : |t| ≤ clockCap) (i : Col) : price E r t i ≤ 1 := by
  trop [clock_bound ht]

private theorem frost_tilt (ht : |t| ≤ clockCap) (i : Col) (k : Check) :
    Frost r t (icon (tiltNote (peg E r i) k)) := by
  have e : icon (tiltNote (peg E r i) k) = pip (ipair r i) 1 (dew E) (checkPower k) := by
    standardize
    simp only [reed,one_smul]; rfl
  rw [e]
  refine frost_pip r t i _ (by standardize; exact one_dvd _) ?_ _ ?_ (fun _ => dew_ward _)
    _ (checkPower_bound k)
  · simpa using price_le (E := E) r t ht i
  standardize
  exact ⟨2,by decide,fun m _ h => Job.drop_localizes _ h⟩

private theorem frost_probe (i : Col) (c : ℕˢ) (cd : ★[j := job E](c ∣ j.d))
    (cp : price E r t i * (c:ℝˢ)^2 ≤ 1) (s : Hy Bool) :
    Frost r t (icon (probeNote (c • peg E r i) s)) := by
  have e : icon (probeNote (c • peg E r i) s) =
      pip (ipair r i) c (pickRead (basicPick E s)) 1 := by
    standardize
    simp only [reed,pow_one]; rfl
  rw [e]
  refine frost_pip r t i c cd cp _ ?_ ((basic_blue E s).ward) 1 ?_
  · standardize; exact ⟨4,le_rfl,fun _ _ h => Spectral.basic_localizes_read _ s h⟩
  simp; trop

open Score in
theorem proxy_frost (ht : |t| ≤ clockCap) :
    (Harp.proxy E r t).Uses (fun a => Frost r t (icon a)) := by
  intro b
  refine Range.add (Range.scale _ _ (Range.sum _ _ fun i => ?_))
    (Range.pen r (frost_tilt r t ht))
  unfold stem; rw [Stencil.axis_rod]
  refine Range.chord _ _ _ fun j e s => frost_probe r t i _ ?_ ?_ s
  · standardize; exact pow_dvd_pow _ (Nat.le_of_lt_succ j.isLt)
  rcases e with k|e
  · rw [k,octave_zero]; simpa using price_le (E := E) r t ht i
  · refine le_trans ?_ (e.trans (min_le_right ..))
    unfold octaveRate
    rw [Stencil.axis_rate]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)

end OAI.NumberTheory.RankCircuits.Glaze
