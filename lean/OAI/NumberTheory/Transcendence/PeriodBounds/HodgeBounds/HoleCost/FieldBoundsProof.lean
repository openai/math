module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.FieldBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.Card
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CutoffTransfer
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceCosts
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.DiskGeometry

/-!
# Fee upper bounds via fields

`HoleUpper` and `Jacket`. We compare to closed-surface costs after cutoff
on a trivializing roof (`Nets`). The comparison with oscillation errors
(`FieldRecovery.SurfaceCosts`) avoids having to modify the field at the holes.

This uses the proofs of `SurfaceCosts`, `Nets` and `SurfaceMetric`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open TopologicalSpace Set Metric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT Filter Topology

universe u

section

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
variable {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] {p : U → S}
variable {X : Type u} [MetricSpace X]

/-- Transfer a bound from closed costs when it only needs values over a compact. -/
private theorem transfer [Nets.{u}] [IsSurface S] [MeasurableSpace S] [BorelSpace S] [IsSurface U]
    [Space X] [WSpace X] [CompleteSpace X]
    {g : ConformalMetric S} {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} {f : U → X}
    (hc : Coast g p) (hB : B.Valid) (hm : ∀ γ, B.MapsTo B (ρ γ)) (hf : Admissible g ρ f)
    (r : Roof p) (hk : r.ψ.ker ≤ ρ.ker)
    {K : Set S} (hK : IsCompact K)
    {t : ℝ} (bound : ∀ F : r.cap.X → X, Hold F →
      (∀ x, p x ∈ K → F (r.cap.ι (r.q x)) = f x) →
      ENNReal.ofReal t ≤ cost F) :
    t ≤ Nat.card (deck r.b) * B.J p f := by
  obtain ⟨F, ha⟩ := (Nets.find hc hf r hk).simple
  have land := Nets.land hc hB hm hf ha
  refine ge_of_tendsto land.real ?_
  filter_upwards [ha.eq K hK] with n he
  exact (ENNReal.ofReal_le_iff_le_toReal (land.lt_top n).ne).mp (bound _ (ha.lip n).hold he)

omit [MetricSpace X] in
public theorem relay_const (r : Roof p)
    {I K : Type} {P : I → Port S} {f : U → X} (hf : FlatOnDisks p P f)
    {Q : K → Port r.cap.X} {σ : K → I} (hr : Relay r.cap r.b P Q σ)
    (j : K) {F : r.cap.X → X} (eq : ∀ x, p x ∈ (P (σ j)).disk → F (r.cap.ι (r.q x)) = f x)
    {x : U} (hx : r.cap.ι (r.q x) ∈ (Q j).disk) :
    EqOn F (fun _ => f x) (Q j).disk := by
  let h := r.cap.ι ∘ r.q
  have lift {z} (hz : z ∈ (Q j).disk) :
      ∃ t, r.cap.ι t = z ∧ r.b t ∈ (P (σ j)).disk := by
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨t, ht, ht'⟩ := hr.disk j w hw
    refine ⟨t, ht.symm, w, ?_, ht'.symm⟩
    simpa only [Port.radius, hr.level] using hw
  have projects {y} (hy : h y ∈ (Q j).disk) : p y ∈ (P (σ j)).disk := by
    obtain ⟨t, ht, ht'⟩ := lift hy
    have : t = r.q y := r.cap.embed.injective ht
    rwa [this, r.comm] at ht'
  intro z hz
  refine Eq.trans ?_ (eq x (projects hx))
  refine (hr.legal.sound j).preconnected.induction₂ (fun a b => F a = F b) ?_
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hz hx
  intro a ha
  obtain ⟨t, rfl, -⟩ := lift ha
  obtain ⟨y, rfl⟩ := r.q_reg.surj t
  have nh : map h (𝓝 y) = 𝓝 (r.cap.ι (r.q y)) :=
    (r.cap.embed.isOpenMap.comp r.q_reg.cover.isOpenMap).map_nhds_eq
      ((r.cap.embed.continuous.comp r.q_reg.cover.continuous).continuousAt)
  rw [eventually_nhdsWithin_iff, ← nh, eventually_map]
  filter_upwards [hf (σ j) y (projects ha)] with w hw
  intro hw'
  exact (eq y (projects ha)).trans ((hw (projects hw')).symm.trans (eq w (projects hw')).symm)

end

public theorem HoleUpper.of_prerequisites [Nets.{u}] [Lub] [Hoist]
    [Ticket.{u}] [FieldRecovery.SurfaceCosts.{u}] : HoleUpper.{u} := by
  constructor
  intro S _ _ _ _ _ U _ _ _ p X _ _ _ _ _ _ _ g B ρ f I _ P x
    hc hB hw hm fin hp hx hf flat
  have cap := (Lub.sound hc).cap
  have law := Ticket.law (f ∘ x) hc.reg hc.hol cap hw fin hp hx
  refine ⟨law, ?_⟩
  have : Finite ρ.range := fin.to_subtype
  obtain ⟨r, hk⟩ := Hoist.small_roof hc.reg hc.hol cap ρ.ker inferInstance
  obtain ⟨K, _, Q, σ, d, hr, hd⟩ := law.send_roof r hk
  rw [law.fare_roof r hk hr hd, div_le_iff₀ (by exact_mod_cast Nat.card_pos), mul_comm]
  refine transfer hc hB hm hf r hk (isCompact_iUnion fun i => (hp.sound i).compact) ?_
  intro F hold eq
  refine FieldRecovery.SurfaceCosts.temper.fee_le hr.legal hold d fun j => ?_
  obtain ⟨γ, cen, datum⟩ := hd j
  rw [datum, Function.comp_apply, ← hf.eqv]
  exact relay_const r flat hr j (fun z hz => eq z (mem_iUnion_of_mem (σ j) hz))
    (cen ▸ (Q j).center_mem_disk)

public theorem Jacket.of_prerequisites [Nets.{u}] [FieldRecovery.SurfaceCosts.{u}] [Portage] :
    Jacket.{u} := by
  constructor
  intro U T _ _ _ p X _ _ _ _ _ _ _ g B ρ f hc hB hm hf r hk x y s t hs ht l w D hw tw hd
  have clear := Portage.clear hc.hol hc.reg.cover
  have clean := Portage.clean r
  have legal : Legal (puff (r.duo (r.q x) (r.q y) l) w) := by
    have eq : puff (r.duo (r.q x) (r.q y) l) w = r.duo (r.q x) (r.q y) (l+w) := by
      funext i; cases i <;> rfl
    rw [eq]
    exact clean.duo_legal (by rwa [r.comm, r.comm])
  unfold Roof.tab
  rw [div_le_iff₀ (by exact_mod_cast Nat.card_pos), mul_comm, mul_add, ← sub_le_iff_le_add]
  let W := closedBall (0 : ℂ) (Real.exp (l+w))
  have left : W ⊆ (window p x).source := clear.ball x tw.left
  have right : W ⊆ (window p y).source := clear.ball y tw.right
  have compact {z} (hz : W ⊆ (window p z).source) :
      IsCompact (p '' (window p z '' W)) :=
    ((isCompact_closedBall ..).image_of_continuousOn
      ((window p z).continuousOn.mono hz)).image hc.reg.cover.continuous
  refine transfer hc hB hm hf r hk ((compact left).union (compact right)) ?_
  intro F hold agree

  rw [ENNReal.ofReal_sub _ (by positivity), tsub_le_iff_right]
  have tube {z} (hz : z ∈ ({x,y} : Set T)) {d : deck r.b → X}
      (d_eq : ∀ γ, d (r.ψ γ) = ρ γ (f z)) (δ : deck r.b) :
      ∀ b ∈ ((r.bin (δ.val (r.q z)) l).add w).disk, dist (F b) (d δ) ≤ D := by
    obtain ⟨γ, rfl⟩ := r.ψ_surj δ
    rintro _ ⟨a, ha : a ∈ W, rfl⟩
    have src : a ∈ (window p z).source := by
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact left ha
      · obtain rfl := Set.mem_singleton_iff.mp hz
        exact right ha
    have src' : a ∈ (window r.b (r.q z)).source := by
      rwa [clean.clear.source, r.comm, ← clear.source]
    change dist (F (r.win _ _)) (d (r.ψ γ)) ≤ D
    rw [clean.apply, clean.clear.deck_eq _ _ src', Portage.through r hc.hol hc.reg.cover z src,
      ← r.q_equiv]
    rw [d_eq, agree, hf.eqv, IsometryEquiv.dist_eq]
    · exact hd z hz a ha
    · rw [deck_act γ]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact Or.inl (mem_image_of_mem _ (mem_image_of_mem _ ha))
      · exact Or.inr (mem_image_of_mem _ (mem_image_of_mem _ ha))

  have upper := FieldRecovery.SurfaceCosts.temper.bound hw legal hold (Sum.elim s t) (fun _ => D)
    (by
      rintro (δ | δ)
      · exact tube (by simp) hs δ
      · exact tube (by simp) ht δ)
  rw [tsum_const, Nat.card_sum, nsmul_eq_mul, Nat.cast_add] at upper
  have id (n : ℝ) : Real.pi / w * ((n + n) * D ^ 2) =
      n * (2 * (Real.pi / w) * D ^ 2) := by ring
  rwa [id] at upper

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
