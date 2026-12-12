module

public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Transmission

/-!
# Early link in the ancient limit

At any basepoint near the given register origin sequence, `stream`
embeds a Late space into the pointed engine ultralimit; it scales
distances and respects W interpolation. Two specializations:

* `glow` for young registers is valued in `StateLimit`, and preserves
  packing, gates and GHZ.
* `stone` for old registers allows us to represent the classical arena
  as well, basing the ultralimit at any `crust` (replicated GHZ with
  bottom tending into the past).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open CAT Circuit Filter Broadcast
open scoped Topology

variable {ι : Type} {w : Presentation.ThermalScale ι} {E : ThermalSystem w} {P : Pattern w}
  {B : Broadcast} {A : StateSpace}

namespace Broadcast.Link

variable (L : Link E P B)

section
variable {r : B.Reg} {o : ℕ → E (P.block r.X)}

variable (h : UL.Near (hyperfilter ℕ) (fun n => L.early (r.base n)) o)

private theorem dist_early_div (x y : B r.X) :
    dist (L.early x) (L.early y) = dist x y / √(Real.log P.k) :=
  (eq_div_iff (Real.sqrt_pos.mpr P.log_pos).ne').mpr (L.dist_early x y)

lemma stream_near (a : B.Late r)
    (h : UL.Near (hyperfilter ℕ) (fun n => L.early (r.base n)) o) :
    UL.Near (hyperfilter ℕ) (fun n => L.early (a.rep n)) o := by
  obtain ⟨C,hC⟩ := a.lim_rep.bounded
  refine UL.Near.trans ⟨C / √(Real.log P.k), ?_⟩ h
  refine hC.mono fun _ hn => ?_
  rw [dist_early_div]
  exact div_le_div_of_nonneg_right hn (Real.sqrt_nonneg _)

def stream (h : UL.Near (hyperfilter ℕ) (fun n => L.early (r.base n)) o)
    (a : B.Late r) : UL (hyperfilter ℕ) o :=
  (L.stream_near a h).pt

private lemma lim_stream_rep (a : B.Late r) :
    UL.Lim (fun n => L.early (a.rep n)) (L.stream h a) :=
  UL.Near.lim_pt _

lemma dist_stream (a b : B.Late r) :
    dist (L.stream h a) (L.stream h b) * √(Real.log P.k) = dist a b :=
  tendsto_nhds_unique
    (((L.lim_stream_rep h a).dist (L.lim_stream_rep h b)).mul_const _
      |>.congr fun _ => L.dist_early _ _)
    (a.lim_rep.dist b.lim_rep)

lemma lim_stream {x : ℕ → B r.X} {a : B.Late r} (hx : Late.Lim x a) :
    UL.Lim (fun n => L.early (x n)) (L.stream h a) := by
  refine (L.lim_stream_rep h a).congr_dist ?_
  have hh := ((a.lim_rep.eq_iff hx).mp rfl).div_const (√(Real.log P.k))
  simpa only [L.dist_early_div, zero_div] using hh

lemma lim_stream_iff {x : ℕ → E (P.block r.X)} {a : B.Late r} :
    UL.Lim x (L.stream h a) ↔ Late.Lim (fun n => L.early.symm (x n)) a := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · refine a.lim_rep.congr_dist ?_
    have hh := (((L.lim_stream_rep h a).eq_iff hx).mp rfl).mul_const (√(Real.log P.k))
    rw [zero_mul] at hh
    refine hh.congr fun n => ?_
    rw [← L.dist_early, Equiv.apply_symm_apply]
  · exact (L.lim_stream h hx).congr (Eventually.of_forall fun _ => Equiv.apply_symm_apply ..)

lemma wMap_stream : WMap (L.stream h) := by
  have c : LipschitzWith ⟨(√(Real.log P.k))⁻¹,
      inv_nonneg.mpr (Real.sqrt_nonneg _)⟩ (L.stream h) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    change _ ≤ (√(Real.log P.k))⁻¹ * _
    rw [← div_eq_inv_mul, le_div_iff₀ (Real.sqrt_pos.mpr P.log_pos), dist_stream]
  exact UL.wMap (fun _ => L.wMap_early) c.continuous (fun _ _ hx => L.lim_stream h hx)

lemma stream_chord (a b : B.Late r) (t : unitInterval) :
    L.stream h (chord a b t) = chord (L.stream h a) (L.stream h b) t := by
  have ht := Real.sqrt_pos.mpr P.log_pos
  apply eq_chord
  · rw [← mul_le_mul_iff_left₀ ht, mul_assoc, dist_stream, dist_stream, dist_chord_left]
  · rw [← mul_le_mul_iff_left₀ ht, mul_assoc, dist_stream, dist_stream, dist_chord_right]

end

variable {X Y : Type} [Alphabet X] [Alphabet Y]

lemma near_young (X : Type) [Alphabet X] :
    UL.Near (hyperfilter ℕ) (fun n => L.early ((B.young X).base n))
      (fun _ => E.cold (P.block X)) := by
  refine ⟨0, Eventually.of_forall fun n => ?_⟩
  change dist (L.early (B.ghz X 0 0)) (E.cold (P.block X)) ≤ 0
  rw [L.early_ghz X le_rfl, Pattern.ghz, mul_zero, E.ghz_zero, dist_self]

/-- Bridge from young late register to StateLimit. -/
def glow (a : B.Late (B.young X)) : StateLimit E (P.block X) :=
  L.stream (L.near_young X) a

lemma dist_glow (a b : B.Late (B.young X)) :
    dist (L.glow a) (L.glow b) * √(Real.log P.k) = dist a b :=
  L.dist_stream (L.near_young X) a b

lemma wMap_glow : WMap (L.glow (X := X)) :=
  L.wMap_stream (L.near_young X)

lemma glow_chord (a b : B.Late (B.young X)) (t : unitInterval) :
    L.glow (chord a b t) = chord (L.glow a) (L.glow b) t :=
  L.stream_chord (L.near_young X) a b t

lemma lim_glow {x : ℕ → B X} {a : B.Late (B.young X)} (hx : Late.Lim x a) :
    UL.Lim (fun n => L.early (x n)) (L.glow a) :=
  L.lim_stream (L.near_young X) hx

lemma lim_glow_iff {x : ℕ → E (P.block X)} {a : B.Late (B.young X)} :
    UL.Lim x (L.glow a) ↔ Late.Lim (fun n => L.early.symm (x n)) a :=
  L.lim_stream_iff (L.near_young X)

lemma glow_still (x : B X) :
    L.glow (B.still x) = StateLimit.pure E (L.early x) :=
  (L.lim_glow (B.lim_still x)).unique (StateLimit.lim_pure ..)

lemma glow_still_ghz {s t : ℝ} (h : s ≤ t) :
    L.glow (B.still (B.ghz X s t)) = StateLimit.pure E (P.ghz E X s t) := by
  rw [glow_still, L.early_ghz X h]

lemma glow_run (e : X ≃ Y) (a : B.Late (B.young X)) :
    L.glow (run (B.youngPerm e) a) = run (P.embed e) (L.glow a) := by
  refine (L.lim_glow (a.lim_rep.run (B.youngPerm e))).unique ?_
  exact ((L.lim_glow a.lim_rep).run (P.embed e)).congr
    (Eventually.of_forall fun _ => (L.early_run e _).symm)

lemma glow_pack (a : B.Late (B.young X)) (b : B.Late (B.young Y)) :
    L.glow (run (B.youngZip X Y) (a ⊠ b)) =
      run (P.zip X Y) (L.glow a ⊠ L.glow b) := by
  refine (L.lim_glow ((a.lim_rep.pack b.lim_rep).run (B.youngZip X Y))).unique ?_
  refine (((L.lim_glow a.lim_rep).pack (L.lim_glow b.lim_rep)).run (P.zip X Y)).congr ?_
  refine Eventually.of_forall fun n => ?_
  change _ = L.early (run (idG (A := X × Y)) _)
  rw [run_id]
  exact (L.early_pack _ _).symm

end Broadcast.Link

/-- An engine anchor sequence for the old register X at temperature t. -/
def Pattern.crust (P : Pattern w) (E : ThermalSystem w) (X : Type) [Alphabet X] (t : ℝ) (n : ℕ) :
    E (P.block X) :=
  P.ghz E X (-n) t

lemma Broadcast.Link.near_crust (L : Link E P B) (X : Type) [Alphabet X] (t : ℝ) :
    UL.Near (hyperfilter ℕ) (fun n => L.early ((B.old X).base n)) (P.crust E X t) := by
  refine ⟨dist 0 t * √(width X) / √(Real.log P.k), ?_⟩
  filter_upwards [eventually_bottom t, B.eventually_dist_before X 0 t] with n hn h
  change dist (L.early (B.ghz X (-n) 0)) (P.ghz E X (-n) t) ≤ _
  rw [← L.early_ghz X hn, le_div_iff₀ (Real.sqrt_pos.mpr P.log_pos), L.dist_early, h]

namespace Transmission

variable (T : Transmission E P B A)
variable {X Y : Type} [Alphabet X] [Alphabet Y]

/-- ThermalSystem ultralimit representation of the classical arena. -/
def stone (t : ℝ) (x : A X) : UL (hyperfilter ℕ) (P.crust E X t) :=
  T.toLink.stream (T.toLink.near_crust X t) (T.put x)

lemma dist_stone (t : ℝ) (x y : A X) :
    dist (T.stone t x) (T.stone t y) * √(Real.log P.k) = dist x y := by
  rw [stone, stone, T.toLink.dist_stream, T.toLimitEmbedding.dist_put]

lemma wMap_stone (t : ℝ) : WMap (T.stone (X := X) t) :=
  (T.toLink.wMap_stream _).comp T.wMap_put

lemma stone_chord (t : ℝ) (x y : A X) (s : unitInterval) :
    T.stone t (chord x y s) = chord (T.stone t x) (T.stone t y) s := by
  rw [stone, stone, stone, T.isometry_put.map_chord, T.toLink.stream_chord]

lemma lim_stone_of_lim (t : ℝ) {x : ℕ → B X} {a : A X} (hx : Late.Lim x (T.put a)) :
    UL.Lim (fun n => T.early (x n)) (T.stone t a) :=
  T.toLink.lim_stream _ hx

lemma lim_stone_iff {t : ℝ} {x : ℕ → E (P.block X)} {a : A X} :
    UL.Lim x (T.stone t a) ↔ Late.Lim (fun n => T.early.symm (x n)) (T.put a) :=
  T.toLink.lim_stream_iff (T.toLink.near_crust X t)

lemma lim_stone_anchor (t s : ℝ) :
    UL.Lim (P.crust E X s) (T.stone t (A.anchor X s)) := by
  have h : Late.Lim (fun n => B.ghz X (-n) s) (T.put (A.anchor X s)) := by
    rw [T.put_anchor]
    exact B.lim_anc X s
  exact (T.lim_stone_of_lim t h).congr ((eventually_bottom s).mono fun _ => T.early_ghz X)

lemma stone_anchor (X : Type) [Alphabet X] (t : ℝ) :
    T.stone t (A.anchor X t) = UL.base _ _ :=
  (T.lim_stone_anchor t t).unique UL.lim_base

lemma lim_stone_run {t : ℝ} {a : A X} {x : ℕ → E (P.block X)}
    (hx : UL.Lim x (T.stone t a)) (e : X ≃ Y) :
    UL.Lim (fun n => run (P.embed e) (x n)) (T.stone t (run e a)) := by
  rw [lim_stone_iff, T.put_run]
  refine ((T.lim_stone_iff.mp hx).run (B.oldPerm e)).congr (Eventually.of_forall fun n => ?_)
  apply T.early.injective
  change T.early (run e _) = _
  rw [T.early_run, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma lim_stone_pack {t : ℝ}
    {a : A X} {x : ℕ → E (P.block X)} (hx : UL.Lim x (T.stone t a))
    {b : A Y} {y : ℕ → E (P.block Y)} (hy : UL.Lim y (T.stone t b)) :
    UL.Lim (fun n => run (P.zip X Y) (x n ⊠ y n)) (T.stone t (a ⊠ b)) := by
  rw [lim_stone_iff, T.put_pack]
  refine (((T.lim_stone_iff.mp hx).pack (T.lim_stone_iff.mp hy)).run (B.oldZip X Y)).congr
    (Eventually.of_forall fun n => ?_)
  apply T.early.injective
  change T.early (run (idG (A := X × Y)) _) = _
  rw [run_id, T.early_pack, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

end Transmission

end OAI.NumberTheory.Transcendence.Schanuel
