module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.CompletedTransport
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.EnergyJets
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.DiskNaturality

/-!
# Returning graph and jet estimates from venues

Applies JetWidths on an island seating a bounded tuple of raw
data and removes the spectator amplification.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit Disk ShiftedLattice CAT Set Filter Topology JetWidths
open scoped Kronecker

variable {ι J : Type}

section
variable {W : Env ι} [Sound] [HasCellAction] {X Y A B : ThermalReg W.thermalScale}
  {M : PMat Y X} {N : PMat B A}

lemma Splice.run_eq [Fintype J]
    {T U : J → ThermalReg W.thermalScale}
    {x : Cell W X} {y : Cell W Y} {t : ∀ j, Cell W (T j)} {u : ∀ j, Cell W (U j)}
    {m : ∀ j, PMat X (T j)} {n : ∀ j, PMat Y (U j)}
    (s : Splice x t m) (r : Splice y u n)
    (f : X ⇝ Y) (g : ∀ j, T j ⇝ U j)
    (e : ∀ j i, f.mat i * m j i = n j i * (g j).mat i)
    (h : ∀ j, run (g j) (t j) = u j) :
    run f x = y := by
  apply eq_of_forall_ge_iff
  intro z
  rw [(Cell.pushes_run ..).le_iff, s.sends_iff, r.le_iff]
  simp_rw [e, ← h, (Cell.pushes_run ..).sends_iff]

lemma Easy.crop_change (hm : Easy X Y M) (hn : Easy A B N)
    (f : X ⇝ A) (g : Y ⇝ B) (e : ∀ i, g.mat i * M i = N i * f.mat i)
    (x : Cell W X) (y : Cell W Y) :
    run f (crop x y M) = crop (run f x) (run g y) N := by
  have mono (x z : Cell W X) : run f x ≤ run f z ↔ x ≤ z := by
    rw [(Cell.pushes_run ..).le_iff, ← (Cell.pulls_run ..).le_iff]
  refine eq_of_forall_le_iff fun z => ?_
  obtain ⟨a,rfl⟩ : ∃ a, run f a = z := ⟨_, run_inv' ..⟩
  rw [mono, hm.le_crop, hn.le_crop, mono, (Cell.pushes_run ..).sends_iff,
    (Cell.pulls_run g y).sends_iff]
  simp_rw [e]

end

section
variable {w : ThermalScale ι} (X Z : ThermalReg w)

lemma wake_mix {D E : ThermalReg w} (M : PMat E D) (i) :
    (wakeG : (X ◇ Z) ◇ E ⇝ _).mat i * overX (X ◇ Z) M i =
    (overX X M i ⊗ₖ 1) * (wakeG : (X ◇ Z) ◇ D ⇝ _).mat i := by
  have e : overX (X ◇ Z) M i = berth Z (overX X M) i := by
    ext ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩
    rw [berth_apply]
    simp [overX, Matrix.one_apply, ← ite_and]
    exact if_congr and_comm rfl rfl
  rw [e, wakeG_mul_berth]

lemma striplet_mix [Fintype J] [DecidableEq J] [Nonempty J] (D : ThermalReg w) (j : J) (i) :
    (wakeG : reel (X ◇ Z) D J ⇝ _).mat i * striplet (X ◇ Z) D j i =
    (striplet X D j i ⊗ₖ 1) * (wakeG : (X ◇ Z) ◇ D ⇝ _).mat i := by
  rw [mat_wakeG, mat_wakeG, Equiv.pmat_mul, Equiv.mul_pmat]
  ext ⟨⟨_,_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩
  simp [wake, Matrix.one_apply, striplet_apply, ← ite_and]
  apply if_congr _ rfl rfl
  exact ⟨fun ⟨⟨x,y⟩,z⟩ => ⟨y.symm,x,z⟩, fun ⟨y,x,z⟩ => ⟨⟨x,y.symm⟩,z⟩⟩

end

variable {W : Env ι} [Sound] [HasCellAction] [HasInterchange] {X : ThermalReg W.thermalScale}
variable [Fintype J] [DecidableEq J] [Nonempty J]
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

section
variable {s : MeromorphicJets.Seed S J} {P : J → Port S} {n p : ι → ℕ+}
variable {Z : ThermalReg W.thermalScale} (z : Cell W Z)

lemma film_pack (D : ThermalReg W.thermalScale) (a : J → Cell W X) :
    run wakeG (film D (fun j => a j ⊠ z)) = film D a ⊠ z :=
  (splice_film ..).run_eq ((splice_film ..).amp _) _
    (fun _ => wakeG) (striplet_mix _ _ _)
    (fun _ => by rw [wakeG, run_seq, run_seq, run_assoc, run_par, run_id, run_swap, run_inv_assoc])

lemma sheet_pack (a : J → Cell W X) :
    run wakeG (sheet n (fun j => a j ⊠ z)) = sheet n a ⊠ z :=
  film_pack ..

variable {M : ℝ}

lemma page_pack (h : ∀ Y : ThermalReg W.thermalScale, Records (W := W) s P Y n M) (a : J → Cell W X) :
    run wakeG (page s P n (fun j => a j ⊠ z)) = page s P n a ⊠ z := by
  rw [page, (h _).easy.crop_change ((h X).easy.amp Z) _ wakeG (wake_mix X Z _),
    sheet_pack, (h X).easy.crop_pack]
  rfl

lemma tally_pack (h : ∀ Y : ThermalReg W.thermalScale, Records (W := W) s P Y n M) (a : J → Cell W X) :
    tally s P n M (fun j => a j ⊠ z) = tally s P n M a := by
  rw [tally, ← (h _).easy.leak_run ((h X).easy.amp Z) wakeG wakeG (wake_mix X Z _),
    sheet_pack, (h X).easy.leak_pack]
  rfl

lemma jet_pack (h : ∀ Y : ThermalReg W.thermalScale, Records (W := W) s P Y n M)
    {t : MeromorphicJets.Scope S} {R C δ ε : ℝ} {v : ι → S}
    (f : ∀ Y : ThermalReg W.thermalScale, Focus.{1} (W := W) s P t Y n p R C δ ε v)
    (a : J → Cell W X) :
    run wakeG (jet s P t n p (fun j => a j ⊠ z) v) = jet s P t n p a v ⊠ z := by
  have p := ((f X).pushes a).pack_left z
  rw [← page_pack z h] at p
  apply (((f _).pushes _).trans (Cell.pushes_run ..)).unique
  exact ((Cell.pushes_run ..).trans p).congr fun i => (wake_mix X Z _ i).symm

end

omit [Sound] [HasCellAction] [HasInterchange] in
theorem CompletionRestriction.of_prerequisites : JetWidths.Sail.{1} → CompletionRestriction := by
  intro sail
  constructor
  intro ι W _ _ _ _ _ X Y _ _ _ _ _ _ loc R _hr v S _ _ _ _ J _ _ _ P hp s hs a b
  have h := JetWidths.Sail.harbor.{1} hp hs
  obtain ⟨r,hr⟩ := h.decay
  obtain ⟨M, hb, hM⟩ : ∃ M : ℝ, b < M ∧ max 0 (2 * R / r) < M :=
    by simpa only [max_lt_iff] using exists_gt (max b (max 0 (2 * R / r)))
  obtain ⟨n,hn,w⟩ := exists_width W.thermalScale (lt_of_le_of_lt (le_max_left ..) hM)
  subst M
  refine ⟨n,hn,hb,?_⟩
  dsimp only
  rw [dLeak_wave hn, ← mul_assoc]
  exact (h.fee_eq v hr ⟨hn.pos,hn.tendsto⟩
    ((div_le_iff₀' hr.pos).mp ((le_max_right ..).trans hM.le)) (fun i => v.strip (a i))).ge

variable [Stabilize.{1,1}] [Window.Supports]
variable {R : ℝ} {a : J → Cell W X}

omit [HasInterchange] [Window.Supports] in
def Delta.raw (x : Cell W X) : Delta W X := ⟨_, ample_pure x⟩

omit [DecidableEq J] in
lemma harbor_land (ha : ∀ i, Strip (a i) (cellO W X) R) :
    ∃ (j : Delta.Island W X R) (u : J → j.land), (Subtype.val ∘ u) = Delta.raw ∘ a ∧
      j.loc ∘ u = fun i => a i ⊠ cellO W j.D := by
  obtain ⟨j,k⟩ := Delta.island (ha (Classical.arbitrary J)).nonneg
    (finite_range (Delta.raw ∘ a)).isSeparable
    (by rintro _ ⟨i,rfl⟩; exact (Stable.strip_pure ..).mpr (ha i))
  refine ⟨j, fun i => ⟨_, k ⟨i,rfl⟩⟩, rfl, funext fun i => ?_⟩
  exact (j.seat ⟨_, k ⟨i,rfl⟩⟩).unique (Stable.pure_pack ..)

variable [IsSurface S] [CompactSpace S]
variable {s : MeromorphicJets.Seed S J} {P : J → Port S} {n p : ι → ℕ+} {M : ℝ}

lemma harbor_fee [PureTargets.{1}] [Spring.{1,1}] (hp : Legal P)
    (h : Harbor.{1} s P) {r : ℝ} (hr : Decay s P r) (hn : Span W.thermalScale n M)
    (hm : 2 * R ≤ r * M)
    (ha : ∀ i, Strip (a i) (cellO W X) R) :
    fee P (Delta.raw ∘ a) = tally s P n M a := by
  obtain ⟨j,u,e,d⟩ := harbor_land ha
  rw [← e, Function.comp_def, j.fee_eq hp, h.fee_eq j.venue hr hn hm (fun _ => j.venue.strip _),
    d, tally_pack _ (fun Y => h.records Y hn)]

lemma harbor_squeeze [Water.{1}] {t : MeromorphicJets.Scope S} {C δ ε : ℝ}
    {z : ι → S} {x : S} (hp : Legal P)
    (h : ∀ Y : ThermalReg W.thermalScale, Records (W := W) s P Y n M)
    (f : ∀ Y : ThermalReg W.thermalScale, Focus.{1} (W := W) s P t Y n p R C δ ε z)
    (hx : x ∈ bay P) (hz : Tendsto z W.U (𝓝 x))
    (ha : ∀ i, Strip (a i) (cellO W X) R)
    {g : S → LocusState W X} (hg : Filled P (Stable.pure ∘ a) g) :
    Strip (Stable.pure (jet s P t n p a z)) (g x ⊠ sOrigin W _) ε := by
  obtain ⟨j,u,e,d⟩ := harbor_land ha
  let v := SurfaceEnergy.fill P u
  have hv : Filled P u v := (Water.supply hp _).solve u
  have ex : (v x).val.val = g x := by
    have hu : (fun i => (u i).val.val) = Stable.pure ∘ a :=
      funext fun i => congrArg Subtype.val (congrFun e i)
    have h : Filled P (fun i => (u i).val.val) (fun y => (v y).val.val) :=
      (hv.map j.wMap).map Delta.hosted.wMap
    exact (hu ▸ h : Filled P (Stable.pure ∘ a) _).unique hp hg hx
  have sq := (f _).squeeze j.venue hv (fun _ => j.venue.strip _) hz
  rw [d, ← LatticeAction.strip_run wakeG, jet_pack _ h f, ← Stable.strip_pure,
    copies, Stable.pure_run, Stable.pure_pack, Stable.pure_pack, j.seat, ex,
    wakeG, run_seq, run_seq, run_assoc, run_par, run_id, run_swap, run_inv_assoc] at sq
  exact (LatticeAction.strip_pack_right ..).mp sq

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
