module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.StabilizationTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.PermutationAction
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.ProductProjection

/-!
# Higher label permutations

For the Arena registry, lift whole-page permutations at any stage.
Preserve the anchor. Separate permutations commute with splitting.

We allow any available gate preserving that anchor. Works as well
for mixing-cloud-site permutations: no sitewise hypothesis here.
All statements about the old **Arena** spaces via Record.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Reel
open scoped Alphabet

variable [OperatorBounds] [Stabilize.{1,1}] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]

section
variable (X : Type) [Alphabet X]

lemma born (n : ℕ) : (F.old X).birth ≤ n := Nat.zero_le _

/-- An anchor-preserving stage gate. -/
structure High (n : ℕ) where
  gate : (F.old X).obj n ⇝ (F.old X).obj n
  preserves (t : ℝ) :
    perform (F.born X n) (F.born X n) gate (F.beam X t) = F.beam X t

/-- Arbitrary permutations at this replica stage, including at
stage 0. They preserve the GHZ. -/
def highPerm (n : ℕ) (e : F.J → ∀ i, Equiv.Perm (F.page n X i)) :
    F.High X n where
  gate := .exactly (fun j => AdmissibleGate.perm (e j)) fun j =>
    F.perm_flask n (e j) (F.bottom j) 0
  preserves t := ((F.paint_beam X n t).perform ..).eq (F.paint_beam X n t)
    (.of_forall fun j => F.perm_flask n (e j) (F.bottom j) t)

end

variable {F} {X Y : Type} [Alphabet X] [Alphabet Y] {n : ℕ}

section ThinGeometry
variable (F X Y)

def highId : F.High X n where
  gate := idG
  preserves _ := perform_id ..

variable (n) {k : ℕ} (σ : Equiv.Perm (Sun k))

lemma orbit_beam (t : ℝ) :
    orbit (F.born X n) σ (F.beam X t) = F.beam X t := by
  obtain ⟨a,l,-,e⟩ := (F.paint_beam X n t).portray
  rw [← e]
  exact orbit_put ..

lemma gyre_beam (t : ℝ) :
    gyre (F.born X n) (F.born Y n) σ (((F.beamLine X).pack (F.beamLine Y)) t) =
      ((F.beamLine X).pack (F.beamLine Y)) t := by
  change gyre _ _ _ (F.beam X t ⊠ F.beam Y t) = F.beam X t ⊠ F.beam Y t
  rw [gyre_pack, orbit_beam]

def highOrbit : F.High X (n+k) where
  gate := shuffle (F.born X n) σ
  preserves := F.orbit_beam X n σ

end ThinGeometry

namespace High

def onScene {A : Reel F.sea.Reg} (a : A.birth ≤ n) (f : A.obj n ⇝ A.obj n) :
    F.room A ≃ᵢ F.room A where
  toEquiv := tour a a f
  isometry_toFun := Isometry.of_dist_eq fun a b => by
    change dist (perform _ _ _ _) (perform _ _ _ _) = _
    rw [dist_perform, div_self (shrink_pos _).ne', one_mul]

def move (g : F.High X n) : F.room (F.old X) ≃ᵢ F.room (F.old X) :=
  onScene (F.born X n) g.gate

lemma healthy (g : F.High X n) (p : F.room (F.old X)) :
    g.move p ∈ (F.beamLine X).parallel ↔ p ∈ (F.beamLine X).parallel := by
  have e : (F.beamLine X).map g.move.isometry = F.beamLine X :=
    Line.ext (g.preserves)
  simpa only [e] using (F.beamLine X).map_mem_parallel g.move.isometry p

def togetherGate (g : F.High X n) (h : F.High Y n) :
    (F.old (X × Y)).obj n ⇝ (F.old (X × Y)).obj n :=
  invG ((F.oldZip X Y).g n) ⨟ (g.gate ⨷ h.gate) ⨟ (F.oldZip X Y).g n

def twin (g : F.High X n) (h : F.High Y n) :
    F.room (F.old X ◇ F.old Y) ≃ᵢ F.room (F.old X ◇ F.old Y) :=
  onScene (both (F.born X n) (F.born Y n)) (g.gate ⨷ h.gate)

variable (g : F.High X n) (h : F.High Y n)

lemma twin_pack (x : F.room (F.old X)) (y : F.room (F.old Y)) :
    g.twin h (x ⊠ y) = g.move x ⊠ h.move y :=
  perform_par (F.born X n) (F.born X n) (F.born Y n) (F.born Y n) _ _ _ _

lemma perform_togetherGate (p : F.room (F.old X ◇ F.old Y)) :
    perform (F.born _ n) (F.born _ n) (g.togetherGate h) (run (F.oldZip X Y) p) =
      run (F.oldZip X Y) (g.twin h p) := by
  have e : Strict (F.oldZip X Y) := strict_ok
  rw [← perform_gate (F.oldZip X Y) (both (F.born X n) (F.born Y n)) (F.born _ n)
    (fun i _ => e i), ← perform_seq, togetherGate, self_seq_inv_cancel,
    perform_seq (b := both (F.born X n) (F.born Y n))]
  exact perform_gate _ _ _ (fun i _ => e i) _

def together : F.High (X × Y) n where
  gate := g.togetherGate h
  preserves t := by
    rw [← F.zip_beam, perform_togetherGate, twin_pack]
    exact congrArg _ (congrArg₂ (fun x y => x ⊠ y) (g.preserves t) (h.preserves t))

lemma twin_part (p : F.room (F.old X ◇ F.old Y)) :
    Split.part (g.twin h p) = g.twin h (Split.part p) := by
  apply Split.part_map _ (g.twin h).isometry
  · rintro _ ⟨x,y,rfl⟩
    exact ⟨_,_,twin_pack ..⟩
  · rintro _ ⟨x,y,rfl⟩
    obtain ⟨x,rfl⟩ := g.move.surjective x
    obtain ⟨y,rfl⟩ := h.move.surjective y
    exact ⟨_, Split.product x y, twin_pack ..⟩

end High

namespace Record

variable [NegligiblePermutation] [∀ A, WSpace (Dome F.C F.Bin A)] [PreservesInterpolation (Dome F.C F.Bin)] (r : F.Record)

/-- Stage action on the Arena. -/
def higher (g : F.High X n) : r.A X ≃ᵢ r.A X where
  toFun x := r.seek ((g.healthy _).mpr (r.parallel x))
  invFun x := r.seek (p := g.move.symm (r.embed x)) ((g.healthy _).mp (by
    rw [IsometryEquiv.apply_symm_apply]
    exact r.parallel x))
  left_inv x := by
    apply r.embed_injective
    rw [r.embed_seek, r.embed_seek, IsometryEquiv.symm_apply_apply]
  right_inv x := by
    apply r.embed_injective
    rw [r.embed_seek, r.embed_seek, IsometryEquiv.apply_symm_apply]
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    rw [← r.dist_embed, r.embed_seek, r.embed_seek, IsometryEquiv.dist_eq, r.dist_embed]

lemma embed_higher (g : F.High X n) (x : r.A X) :
    r.embed (r.higher g x) = g.move (r.embed x) :=
  r.embed_seek ((g.healthy _).mpr (r.parallel x))

lemma higher_anchor (g : F.High X n) (t : ℝ) :
    r.higher g (r.A.anchor X t) = r.A.anchor X t := by
  apply r.embed_injective
  rw [r.embed_higher, r.embed_anchor]
  exact g.preserves t

lemma reflect_wMap {Z : Type*} [MetricSpace Z] [WSpace Z] {f : Z → r.A X}
    (h : WMap (r.embed ∘ f)) : WMap f where
  continuous := r.isometry_embed.isEmbedding.continuous_iff.mpr h.continuous
  map u v e := by
    let w : C(Circle, _) := ⟨_, r.wMap_embed.continuous.comp v.continuous⟩
    apply r.embed_injective
    rw [r.wMap_embed.map v w (fun _ => rfl)]
    exact h.map u w (fun z => congrArg _ (e z))

lemma wMap_higher (g : F.High X n) : WMap (r.higher g) := by
  apply r.reflect_wMap
  rw [show r.embed ∘ (r.higher g) = g.move ∘ r.embed from funext (r.embed_higher g)]
  exact WMap.comp (show WMap g.move from wMap_perform ..) r.wMap_embed

def pair (x : r.A (X × Y)) : F.room (F.old X ◇ F.old Y) :=
  run (invG (F.oldZip X Y)) (r.embed x)

lemma zip_pair (x : r.A (X × Y)) :
    run (F.oldZip X Y) (r.pair x) = r.embed x := run_inv' ..

lemma isometry_pair : Isometry (r.pair (X := X) (Y := Y)) :=
  (isometry_run _).comp r.isometry_embed

lemma wMap_pair : WMap (r.pair (X := X) (Y := Y)) :=
  (PreservesInterpolation.wMap_run _).comp r.wMap_embed

lemma pair_pack (x : r.A X) (y : r.A Y) :
    r.pair (x ⊠ y) = r.embed x ⊠ r.embed y := by
  rw [pair, r.embed_pack, run_inv]

variable (X Y) in
lemma range_pair :
    Set.range r.pair = ((F.beamLine X).pack (F.beamLine Y)).parallel := by
  have e : ((F.beamLine X).pack (F.beamLine Y)).map (isometry_run (F.oldZip X Y)) =
      F.beamLine (X × Y) := Line.ext (F.zip_beam X Y)
  ext p
  rw [← Line.map_mem_parallel _ (isometry_run (F.oldZip X Y)), e,
      ← r.range_embed]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,(r.zip_pair x).symm⟩
  · rintro ⟨x,h⟩
    exact ⟨x,by rw [pair, h, run_inv]⟩

/-- Arena action by separate higher permutations at a common stage. -/
abbrev separate (g : F.High X n) (h : F.High Y n) : r.A (X × Y) ≃ᵢ r.A (X × Y) :=
  r.higher (g.together h)

lemma wMap_separate (g : F.High X n) (h : F.High Y n) :
    WMap (r.separate g h) := r.wMap_higher _

lemma pair_separate (g : F.High X n) (h : F.High Y n) (x : r.A (X × Y)) :
    r.pair (r.separate g h x) = g.twin h (r.pair x) := by
  apply (isometry_run (F.oldZip X Y)).injective
  rw [r.zip_pair, separate, r.embed_higher, ← r.zip_pair x]
  exact High.perform_togetherGate ..

lemma separate_pack (g : F.High X n) (h : F.High Y n) (x : r.A X) (y : r.A Y) :
    r.separate g h (x ⊠ y) = r.higher g x ⊠ r.higher h y := by
  apply r.isometry_pair.injective
  rw [r.pair_separate, r.pair_pack, r.pair_pack, High.twin_pack, r.embed_higher, r.embed_higher]

abbrev roll (m : ℕ) {k : ℕ} (σ : Equiv.Perm (Sun k)) :
    r.A (X × Y) ≃ᵢ r.A (X × Y) :=
  r.separate (F.highOrbit X m σ) (F.highId Y)

lemma pair_roll (m : ℕ) {k : ℕ} (σ : Equiv.Perm (Sun k)) (x : r.A (X × Y)) :
    r.pair (r.roll m σ x) = gyre (F.born X m) (F.born Y m) σ (r.pair x) :=
  r.pair_separate _ _ _

open Arena
variable [Arena.SplitLaw]

lemma pair_split (x : r.A (X × Y)) :
    r.pair (splitState x) = Split.part (r.pair x) := by
  have h := Split.projects_parallel (F.beamLine X) (F.beamLine Y)
    (x := r.pair x) (r.range_pair X Y ▸ Set.mem_range_self x)
  apply h.unique
  · rw [splitState, r.pair_pack]
    exact ⟨_,r.parallel _,_,r.parallel _,rfl⟩
  obtain ⟨a,ha,b,hb,e⟩ := h.mem
  obtain ⟨q,rfl⟩ := r.seekable ha
  obtain ⟨k,rfl⟩ := r.seekable hb
  rw [e, ← r.pair_pack, r.isometry_pair.dist_eq, r.isometry_pair.dist_eq]
  apply le_of_sq_le_sq _ dist_nonneg
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (split_proj ..)

lemma split_separate (g : F.High X n) (h : F.High Y n) (x : r.A (X × Y)) :
    splitState (r.separate g h x) = r.separate g h (splitState x) := by
  apply r.isometry_pair.injective
  rw [r.pair_split, r.pair_separate, r.pair_separate, r.pair_split, High.twin_part]

end Record

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput
