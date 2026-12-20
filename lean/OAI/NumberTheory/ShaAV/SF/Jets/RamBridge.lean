module

public import OAI.NumberTheory.ShaAV.SF.Jets.Walk
public import OAI.NumberTheory.ShaFiniteness.Jets.RowCert

/- Modified from ShaFiniteness.Jets.RamBridge; see also credits in ShaFiniteness. -/

/-!
# The ramified-place bridge

For each block choose paths with jet-record certificates (`Raw.Table.ram_path`).
Mount their row relations on the full spectator and use `Gauge.RowCert`
to compose through twists, wheel product and permutation. Assemble the
blocks to get GaugeBridgeV.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV
open OAI.NumberTheory.RankCircuits NSA Pas Growth

private lemma mount_span {D : Script} {A : Obj.{0}} [HIdx A] {ι : Type} [Fintype ι]
    (p : HP D.S A)
    (C B : fixed ι ⟶ᵢ HMatrix A A D.K) (x y : HMatrix A A D.K)
    (h : ★ᵢ[A]((∑ i, C i * B i) * x = y)) :
    (∑ i : ι, mount D p (C (std i)) * mount D p (B (std i))) * mount D p x =
      mount D p y := by
  classical
  have sumeq (t : Finset ι) :
      (∑ i ∈ t, C (std i) * B (std i)) =
        (★ᵢ[A](∑ i ∈ t, C i * B i) : HMatrix A A D.K) := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; standardize; simp
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi, ih]; standardize; simp [hi]
  simp_rw [← map_mul, ← map_sum, ← map_mul]
  congr 1
  rw [sumeq]
  standardize with h; exact h

open EC

variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}
    (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M) (i : u.Index)

@[internal] private def gaugeMat (σ : D.script.Br) (r : ℕ) :
    HMatrix (ProbeV u D.n s) (ProbeV u D.n s) D.K :=
  ★[k := u.k D.n s](Gauge.rows (D.arena.h σ) k r)

private lemma gauge_mount (σ : D.script.Br) (r : ℕ) :
    W.gauge.G r σ = mount D.script W.probe (gaugeMat σ r) := by
  rw [mount_apply]
  change Op.inflate W.probe (Gauge.Gmat _ (std (D.arena.h σ)) (std r)) = _
  rw [Gauge.Gmat]
  congr 2
  standardize; rfl

@[internal] private def bands (σ : D.script.Br) :
    fixed (Gauge.Band D.script) ⟶ᵢ HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K :=
  ★[j := u.j D.n s i, k := u.k D.n s](fun r => separate
    (fun _ : CoordV u _ j => Gauge.rows (D.arena.h σ) k r.val))

private lemma gauge_bands (σ : D.script.Br) (r : Gauge.Band D.script) :
    W.gauge.G r.val σ = mount D.script (W.both i) (bands i σ (std r)) := by
  rw [gauge_mount, W.probe_both i]
  congr 1
  standardize
  exact snd_separate _

variable {q : Nat.Primes} (w : FinEmb D.K q) (τ : D.script.Br)

lemma raw_rows (hot : D.arena.Hot q) :
    ∃ a : Circle w τ → F.Path i,
      (¬ S.Involved w → ∀ σ, a σ = F.quiet i) ∧
      (∀ σ, (F.table i).LocalPath (w.comp σ.val) (S.z i σ.val) (a σ)) ∧
      W.gauge.RowCert w τ (fun σ => W.raw F i (S.z i σ.val) (a σ)) := by
  obtain ⟨a,ha,hlocal,h⟩ := (F.table i).ram_path S i rfl hot w τ
  refine ⟨a, fun hn => ha (fun σ => ?_), hlocal, fun r => ?_⟩
  · by_contra hne; exact hn ⟨i,σ.val,τ,σ.property,hne⟩
  obtain ⟨C,hC⟩ : ∃ C : fixed (Gauge.Band D.script) ⟶ᵢ
      HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K,
      ★[j := u.j D.n s i, k := u.k D.n s](∀ σ : Circle w τ,
        let G := fun t => separate (fun _ : CoordV u (u.lvl i) j =>
          Gauge.rows (D.arena.h σ.val) k t)
        (∀ t, LocalMat (w.comp σ.val) (C t)) ∧
        (∑ t, C t * G t.val) * (F.table i).forward (S.z i σ.val) (a σ) j k = G r.val) := by
    have hj := W.late i h
    standardize with hj
    exact hj _ r.val
  refine ⟨fun t => mount D.script (W.both i) (C (std t)), fun σ => ⟨fun t => ?_, ?_⟩⟩
  · apply mount_local
    standardize with hC
    exact (hC σ).1 t
  · dsimp only
    simp_rw [raw_mount, W.gauge_bands i]
    apply mount_span
    standardize with hC
    exact (hC σ).2

private lemma rows_fixed (A : D.script.R)
    {X : Gauge.Cell D.script w τ → D.script.R} (e : ∀ σ, X σ = A)
    (h : ∀ v : FinEmb D.K q, Robust v A)
    (hc : ∀ B, Commute (mount D.script W.probe B) A) :
    W.gauge.RowCert w τ X :=
  Gauge.RowCert.fixed A e (h w).1 (fun _ => (h _).2.2) (by
    intro r σ; rw [gauge_mount]; exact hc _)

private lemma rows_ride (hot : D.arena.Hot q)
    {P : Gauge.Cell D.script w τ → u.Index → D.arena.Zone}
    {a : Gauge.Cell D.script w τ → F.Paths}
    (h : ∀ i, W.gauge.RowCert w τ (fun σ => W.raw F i (P σ i) (a σ i))) :
    W.gauge.RowCert w τ (fun σ => W.ride F l S σ.val (P σ) (a σ)) := by
  unfold ride
  induction wheelV u with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_mul]
    refine rows_fixed W w τ (Op.gate ((permV D l τ)⁻¹)) (fun σ => ?_)
      (fun v => robust_gate D.script v _) (fun _ => mount_comm_gate _)
    have e := D.arena.active_inertia _ hot.1 _ _ _ σ.property
    rw [permV,permV,D.arena.action_inertia _ hot.1 _ _ _ σ.property]
    split
    next hs => rw [if_pos (e.mp hs)]
    next hs => rw [if_neg (e.not.mp hs)]
  | cons i _ ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    refine Gauge.RowCert.mul ?_ ih
    unfold term
    refine Gauge.RowCert.mul (Gauge.RowCert.mul ?_ (h i)) ?_
    · exact rows_fixed W w τ _ (fun _ => rfl) (fun _ => (W.bend_robust ..).inverse)
        (W.probe_bend_inv l S i)
    · exact rows_fixed W w τ _ (fun _ => rfl) (W.bend_robust l S i) (W.probe_bend l S i)

lemma ram (hot : D.arena.Hot q) :
    GaugeBridgeV W F.arch l S (W.hub F l S) w := by
  let P (σ : D.script.Br) (X : D.script.R) :=
    CloseV W F.arch l S (W.hub F l S σ) X ∧ At (D.script.emb w σ) X ∧
    (¬ S.Involved w → X = W.hub F l S σ)
  have key (τ : D.script.Br) :
      ∃ X, (∀ σ, P σ.val (X σ)) ∧ W.gauge.RowCert w τ X := by
    choose a ha hm hb using fun i => W.raw_rows F S i w τ hot
    refine ⟨fun σ => W.ride F l S σ.val (fun i => S.z i σ.val) (fun i => a i σ),
      fun σ => ?_, W.rows_ride F l S w τ hot hb⟩
    have site := fun i => F.site_z S i σ.val
    exact ⟨W.close F l S _ _ site _, W.ride_at F l S _ _ _ site (fun i => hm i σ), fun hn =>
      congrArg _ (funext fun i => ha i hn σ)⟩
  obtain ⟨X,hX,c⟩ := Gauge.of_cells key
  exact ⟨X, fun σ => (hX σ).1, fun σ => (hX σ).2.1,
    fun hn => funext fun σ => (hX σ).2.2 hn, c⟩

end OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV
