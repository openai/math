module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip.Act

/-!
# From loudness and noise to low and high PP channels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip.Act
open ArithmeticIntersections Packet Fwd Filter
open scoped Topology Ac
variable {L : ℝ} {t : Terrain} {f : Fixture L} {v : Venue f} {D : Desk t}
variable (s : Act v D) {i : Probe.Index} {a g : Mat}


abbrev dialU : UFrame Probe.Index := ⟨s.q.ultra⟩

lemma ci : s.dialU.CI := by
  refine ⟨⟨fun i => i.2.toNat, tendsto_atTop.2 fun n => ?_⟩⟩
  exact (s.fast.snd_atTop.eventually (eventually_ge_atTop (n : ℤ))).mono (fun _ h => by omega)

def decibel (i : Probe.Index) : (s.boardPP i).Length ℝ where
  val x := s.sum i (fun p => rk (x p)) / s.μ
  bot := by
    refine (div_eq_zero_iff.mpr (Or.inl ?_))
    exact (s.congr i (y := fun _ => 0) (fun p _ => (s.cell i p).rk_bot)).trans (s.sum_zero i)
  add f x := by
    rw [← add_div, ← s.add]
    exact congrArg (· / s.μ) (s.congr i (fun p _ => (s.cell i p).len.add f (x p)))

lemma mono_db (i) : (s.decibel i).Mono := by
  intro a x y le
  exact div_le_div_of_nonneg_right (s.mono i (fun p _ => rk_mono (le p))) s.X.val.mass_pos.le

lemma roof_top (i) : s.roof (⊤ : D.F.pred a) i = ⊤ :=
  funext fun _ => s.b.wave_top ..

lemma floor_top (i) : s.floor (⊤ : D.F.pred a) i = ⊤ := by
  funext p
  rw [floor,s.b.wave_top]
  exact Mor.pull_top _

lemma roof_rank (h : s.Live i) (p) (x : D.F.pred a) :
    rk (s.roof x i p) = s.scale i p * rk x := by
  refine (s.b.wave_rank ..).trans ?_
  rw [Arith.width, sub_zero, max_eq_left (h.pos p).le]; rfl

lemma roof_volume (x : D.F.pred a) :
    Tendsto (s.volume (s.roof x)) s.q.flt (𝓝 (rk x * s.μ)) := by
  rw [mul_comm]
  refine (s.gain_lim.mul_const _).congr' (s.live.mono fun i h => ?_)
  exact ((s.congr i (fun p _ => s.roof_rank h p x)).trans (s.mul i _ _)).symm

lemma db {x : s.Row a} {c} (h : Tendsto (s.volume x) s.q.flt (𝓝 (c * s.μ))) :
    Tendsto (fun i => s.decibel i (x i)) s.dialU.f (𝓝 c) := by
  have k := h.div_const s.μ
  rw [mul_div_cancel_right₀ _ s.X.val.mass_pos.ne'] at k
  exact k

abbrev Horn := Speaker s.dialU s.decibel

lemma start : Nonempty s.Horn := by
  have := s.ci
  refine Speaker.start _ _ D.F s.mono_db (fun a => ?_)
  have k := s.db (s.roof_volume (⊤ : D.F.pred a))
  simp only [s.roof_top] at k
  exact k

lemma mic_pre (i p) (u : Mor a g) (z : Sb (s.cellObj s.X i p g)) :
    (s.mic i p a).pull ((s.redraw s.X i p).pre u z) =
      (s.cell i p).pre u ((s.mic i p g).pull z) := by
  let mat := (v.B.P.place p).redArrayMat 0 (s.depth i p)
  change (s.mic i p a).pull ((mat (s.b.T.S s.X s.w) u).pull z) =
    (mat (s.b.T.S (s.Y i) s.w) u).pull _
  dsimp only [mat]
  rw [← Mor.seq_pull, ← Mor.seq_pull]
  unfold mic ETape.resR
  rw [ETape.array_cross, ETape.array_cross, ETape.array_res, ETape.array_res,
    Arith.Place.map_objArrayHom, Arith.Place.map_objArrayHom,
    ← Arith.Place.arrayHom_seq, ← Arith.Place.arrayHom_seq, Arith.Place.arrayHom_nat]

private lemma drag_flaw {R : Arith} {X Y : R.C} [Arith.IsTorsion X] [Arith.IsTorsion Y]
    (f : Mor Y X) {a b z : Sb X} {c : ℝ} (e : z ≤ a ⊓ b ∧ rk (a ⊓ b) - rk z = c) :
    f.pull z ≤ f.pull a ⊓ f.pull b ∧ rk (f.pull a ⊓ f.pull b) - rk (f.pull z) ≤ c := by
  rw [← Mor.pull_inf, ← e.2]
  have q := Arith.torsion_gap_pull f (a ⊓ b) z
  have le := f.pull_mono e.1
  rw [gap,gap,inf_eq_right.mpr le,inf_eq_right.mpr e.1] at q
  exact ⟨le,q⟩

lemma floor_flaw (i p) (u : Mor a g) (x : D.F.pred a) (y : D.F.pred g) :
    let z := s.floor (x ⊓ D.F.pre u y) i p
    let k := s.floor x i p ⊓ (s.cell i p).pre u (s.floor y i p)
    z ≤ k ∧ rk k - rk z ≤ s.b.noise s.X s.w p 0 (s.depth i p) u x y := by
  have e := s.b.wave_premeet s.X s.w p 0 (s.depth i p) u x y
  dsimp only [floor]
  erw [← s.mic_pre]
  exact drag_flaw _ e


lemma controlled {z k : s.Row a} {η : Probe.Index → Nat.Primes → ℝ}
    (h : ∀ i p, z i p ≤ k i p ∧ rk (k i p) - rk (z i p) ≤ η i p)
    (c : Tendsto (fun i => s.sum i (η i)) s.q.flt (𝓝 0)) :
    (∀ i, z i ≤ k i) ∧ Tendsto (fun i => s.decibel i (k i) - s.decibel i (z i))
      s.dialU.f (𝓝 0) := by
  have le : ∀ i, z i ≤ k i := fun i p => (h i p).1
  have up := c.div_const s.μ
  rw [zero_div] at up
  refine ⟨le, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
    (fun i => sub_nonneg.mpr (s.mono_db i (le i))) (fun i => ?_)⟩
  change s.sum i _ / s.μ - s.sum i _ / s.μ ≤ _
  rw [← sub_div, ← s.sub]
  exact div_le_div_of_nonneg_right (s.mono i (fun p _ => (h i p).2)) s.X.val.mass_pos.le

variable {s}

lemma Ready.low (h : s.Ready) (w : s.Horn) :
    ∃ j : D.F.Emb w.room.toRankPP, ∀ {a} (x : D.F.pred a),
      j x = w.lift.cls (s.floor x) := by
  refine w.encode _ (fun i => s.floor_top i) (fun x => s.db (h.1 x)) ?_
  intro a g u x y
  exact s.controlled (fun i p => s.floor_flaw i p u x y) (h.2.1 _ _ _)

lemma Ready.high (h : s.Ready) (w : s.Horn) :
    ∃ j : D.F.Emb w.room.toRankPP, ∀ {a} (x : D.F.pred a),
      j x = w.lift.cls (s.roof x) := by
  refine w.encode _ (fun i => s.roof_top i) (fun x => s.db (s.roof_volume x)) ?_
  intro a g u x y
  refine s.controlled (fun i p => ?_) (h.2.2 u x y)
  have k := s.b.wave_premeet (s.Y i) s.w p 0 (s.depth i p) u x y
  exact ⟨k.1,k.2.le⟩

theorem horn_volume (w : s.Horn) (x : s.Row a) :
    Tendsto (s.volume x) s.q.flt (𝓝 (rk (w.lift.cls x) * s.μ)) := by
  refine ((w.lift.tendsto_len x).mul_const s.μ).congr fun i => ?_
  exact div_mul_cancel₀ _ s.X.val.mass_pos.ne'

theorem horn_eq (w : s.Horn) (x y : s.Row a)
    (h : ∀ i, s.Live i → ∀ p ∈ s.samples i, x i p = y i p) :
    w.lift.cls x = w.lift.cls y := by
  apply w.lift.eq_iff.mpr
  refine tendsto_const_nhds.congr' (s.live.mono (fun i hi => ?_))
  unfold RawPP.Length.dist
  symm
  refine sub_eq_zero.mpr (congrArg (· / s.μ) (s.congr i fun p hp => ?_))
  change rk (x i p ⊔ y i p) = rk (x i p ⊓ y i p)
  rw [h i hi p hp,sup_idem,inf_idem]

end OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip.Act
