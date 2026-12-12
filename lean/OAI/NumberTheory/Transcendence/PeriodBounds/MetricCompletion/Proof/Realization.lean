module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.Proof.OriginalReadings
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.Proof.ParallelProjection
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Subfamily
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.PermutationIdentities
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Busemann

/-!
# Realizing the Arena

As in OAI.NumberTheory.Transcendence.Schanuel.D.Ancient (Raw, Design), here after the
ancient and replica limits. Solution side.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Reel
open scoped Alphabet
open Topology

variable [OperatorBounds] [Stabilize.{1,1}] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]

variable {X Y Z W : Type}

abbrev Shell := F.umber.wrap.St F.room

def bar (X : Type) [Alphabet X] : Line (F.Shell X) :=
  (F.beamLine X).map (F.umber.wrap.iso F.room X).symm.isometry

def hearty (x : F.Shell X) : Prop :=
  letI := x.ok
  x ∈ (F.bar X).parallel

section
variable [Alphabet X] [Alphabet Y]

lemma hearty_def (x : F.Shell X) :
    F.hearty x ↔ x ∈ (F.bar X).parallel := Iff.rfl

lemma hearty_val (x : F.Shell X) :
    F.hearty x ↔ x.val ∈ (F.beamLine X).parallel :=
  Line.map_mem_parallel (F.beamLine X) (F.umber.wrap.iso F.room X).symm.isometry x.val

lemma hearty_run (e : X ≃ Y) (x : F.Shell X) :
    F.hearty (run e x) ↔ F.hearty x := by
  have h : (F.bar X).map (isometry_run e) = F.bar Y :=
    Line.ext (fun t => Wrap.St.ext (F.map_beam e t))
  rw [hearty_def, ← h, Line.map_mem_parallel, hearty_def]

variable (X Y) in
lemma bar_prod : F.bar (X × Y) = (F.bar X).pack (F.bar Y) :=
  Line.ext (fun t => Wrap.St.ext (F.zip_beam X Y t).symm)

lemma hearty_pack (x : F.Shell X) (y : F.Shell Y) :
    F.hearty (x ⊠ y) ↔ F.hearty x ∧ F.hearty y := by
  rw [hearty_def, hearty_def, hearty_def, bar_prod, Line.mem_parallel_pack]

end

lemma hearty_unit (x : F.Shell Unit) : F.hearty x := by
  rw [hearty_def]
  have h : (F.bar Unit).speed = 0 := by
    change √(width Unit) = 0
    simp [width]
  simp [Line.parallel, Ray.bus, h]

def rind : Subfamily F.Shell where
  carrier _ := {x | F.hearty x}
  pack_mem {_ _ x y} hx hy :=
    letI := x.ok
    letI := y.ok
    (F.hearty_pack x y).mpr ⟨hx, hy⟩
  run_mem {_ _} e {x} hx :=
    letI := x.ok
    letI := (run e x).ok
    (F.hearty_run e x).mpr hx
  vac_mem := F.hearty_unit _

abbrev In : Type → Type 1 := F.rind.obj

lemma rind_carrier (X : Type) [Alphabet X] :
    F.rind.carrier X = (F.bar X).parallel := rfl

lemma ABC (x : F.In X) : Alphabet X := x.1.ok

-- As Arena.alphabets
lemma ABCs (x : F.In (X × Y)) : Alphabet X ∧ Alphabet Y :=
  letI := F.ABC x
  ⟨Alphabet.of_dvd (Y := X × Y) (by rw [Nat.card_prod]; exact dvd_mul_right ..),
   Alphabet.of_dvd (Y := X × Y) (by rw [Nat.card_prod]; exact dvd_mul_left ..)⟩

instance : Saturated F.In where
  split {X Y} x y := by
    obtain ⟨a,b⟩ := F.ABCs x
    obtain ⟨z,hz⟩ := Saturated.split x.1 y.1
    refine ⟨⟨Split.heal (F.bar X) z, Split.heal_mem _ _⟩, ?_⟩
    refine le_trans ?_ hz
    have k := Split.heal_contract (F.bar (X × Y)) x.1 (z ⊠ y.1)
    rw [Split.heal_of (r := F.bar (X × Y)) x.2, F.bar_prod, Split.heal_pack,
      Split.heal_of (r := F.bar Y) y.2] at k
    exact k

section
variable [Alphabet X]

def out (x : F.In X) : F.room (F.old X) := x.1.val

lemma iso_out : Isometry (F.out (X := X)) :=
  Isometry.of_dist_eq fun _ _ => rfl

lemma parallel_out (x : F.In X) :
    F.out x ∈ (F.beamLine X).parallel :=
  (F.hearty_val x.1).mp x.2

def tuck (x : F.room (F.old X)) (h : x ∈ (F.beamLine X).parallel) : F.In X :=
  ⟨⟨x⟩, (F.hearty_val _).mpr h⟩

variable (X) in
def root (t : ℝ) : F.In X :=
  F.tuck _ ((F.beamLine X).mem_parallel t)

variable [NegligiblePermutation] in
def pigment (f : X → Y) (t : ℝ) : F.In X :=
  F.tuck _ (F.parallel_datum f (le_max_left 0 t))

lemma out_pigment [NegligiblePermutation] (f : X → Y) {t : ℝ} (h : 0 ≤ t) :
    F.out (F.pigment f t) = F.datum f 0 t := by
  change F.datum f 0 (max 0 t) = _
  rw [max_eq_right h]

variable [Alphabet Y]

lemma out_pack (x : F.In X) (y : F.In Y) :
    F.out (x ⊠ y) = run (F.oldZip X Y) (F.out x ⊠ F.out y) := rfl

lemma out_run (e : X ≃ Y) (x : F.In X) :
    F.out (run e x) = run (F.oldMap e) (F.out x) := rfl

variable (X Y)

abbrev gust (n : ℕ) : F.room (F.old (X × Y)) → F.room (F.old (X × Y)) :=
  wind (Nat.zero_le n) (Nat.zero_le n) (F.oldZip X Y)

lemma iso_gust (n : ℕ) : Isometry (F.gust X Y n) :=
  isometry_wind _ _ _

lemma gust_beam (n : ℕ) (t : ℝ) :
    F.gust X Y n (F.beam (X × Y) t) = F.beam (X × Y) t := by
  rw [gust, ← zip_beam, wind_zip]
  have h := ((F.paint_beam X n t).pack (F.paint_beam Y n t)).emit_dup (Nat.zero_le n)
  rw [← h, turn_emit, switchG, run_seq, run_swap, diagonal_cross]

lemma parallel_gust (n : ℕ) (x : F.In (X × Y)) :
    F.gust X Y n (F.out x) ∈ (F.beamLine (X × Y)).parallel := by
  have e : (F.beamLine (X × Y)).map (F.iso_gust X Y n) = F.beamLine (X × Y) :=
    Line.ext (F.gust_beam X Y n)
  rw [← e, Line.map_mem_parallel]
  exact F.parallel_out x

end

def skate (n : ℕ) (x : F.In (X × Y)) : F.In (X × Y) :=
  letI := (F.ABCs x).1
  letI := (F.ABCs x).2
  F.tuck _ (F.parallel_gust X Y n x)

lemma out_skate [Alphabet X] [Alphabet Y] (n : ℕ) (x : F.In (X × Y)) :
    F.out (F.skate n x) = F.gust X Y n (F.out x) := rfl

lemma iso_skate (n : ℕ) : Isometry (F.skate (X := X) (Y := Y) n) := by
  intro x y
  obtain ⟨a,b⟩ := F.ABCs x
  rw [← F.iso_out.edist_eq, out_skate, out_skate,
    (F.iso_gust X Y n).edist_eq, F.iso_out.edist_eq]

lemma skate_pack (n : ℕ) (x : F.In (X × Y)) (z : F.In (Z × W)) :
    F.skate n (run (Equiv.prodProdProdComm ..) (x ⊠ z)) =
      run (Equiv.prodProdProdComm ..) (F.skate n x ⊠ F.skate n z) := by
  obtain ⟨a,b⟩ := F.ABCs x
  obtain ⟨c,d⟩ := F.ABCs z
  apply F.iso_out.injective
  rw [out_skate, out_run, out_pack, out_run, out_pack, out_skate, out_skate,
    ← run_seq, ← run_seq]
  apply wind_weave (za := F.oldZip X Z) (zb := F.oldZip Y W)
  · exact fun i _ => F.umber.strict_zip X Z i
  · exact fun i _ => F.umber.strict_zip Y W i
  · sea_gate (i, j)
    intros; rfl

lemma skate_criterion (x : F.In (X × Y)) :
    Tendsto (fun n => F.skate n x) atTop (𝓝 x) ↔
      ∃ u : F.In X, ∃ v : F.In Y, x = u ⊠ v := by
  obtain ⟨a,b⟩ := F.ABCs x
  rw [F.iso_out.isEmbedding.tendsto_nhds_iff]
  change Tendsto (fun n => wind (Nat.zero_le n) (Nat.zero_le n)
    (F.oldZip X Y) (F.out x)) _ _ ↔ _
  refine (wind_criterion (f := fun n => n) tendsto_id _ _ _ _).trans ?_
  constructor
  · rintro ⟨u,v,e⟩
    let p : F.Shell X := ⟨u⟩
    let q : F.Shell Y := ⟨v⟩
    have h : x.1 = p ⊠ q := Wrap.St.ext e
    have hh : F.hearty x.1 := x.2
    rw [h, F.hearty_pack] at hh
    exact ⟨⟨p,hh.1⟩, ⟨q,hh.2⟩, Subtype.ext h⟩
  · rintro ⟨u,v,rfl⟩
    exact ⟨_, _, F.out_pack u v⟩

variable [∀ A, WSpace (Dome F.C F.Bin A)] [PreservesInterpolation (Dome F.C F.Bin)]

-- Nested wire instances: WSpace Shell alone counted at 190
set_option synthInstance.maxSize 1000
instance : F.rind.Round where
  closed X := by
    cases isEmpty_or_nonempty (F.Shell X)
    · exact isClosed_discrete _
    · let := (Classical.ofNonempty (α := F.Shell X)).ok
      exact (F.bar X).isClosed_parallel
  geo X x :=
    letI := x.ok
    (F.bar X).geoconvex_parallel (a := x)
  wet X u :=
    letI := (u 1).ok
    (F.bar X).wClosed_parallel (u := u)

lemma wet_out [Alphabet X] : WMap (F.out (X := X)) :=
  Wrap.wMap_val.comp (Subfamily.wMap_val (F := F.rind) (A := X))

lemma wet_skate (n : ℕ) : WMap (F.skate (X := X) (Y := Y) n) where
  continuous := (F.iso_skate n).continuous
  map u v h := by
    obtain ⟨a,b⟩ := F.ABCs (u 1)
    apply F.iso_out.injective
    let U : C(Circle, F.room (F.old (X × Y))) :=
      ⟨_, F.iso_out.continuous.comp u.continuous⟩
    let V : C(Circle, F.room (F.old (X × Y))) :=
      ⟨_, F.iso_out.continuous.comp v.continuous⟩
    rw [out_skate, F.wet_out.map u U (fun _ => rfl), F.wet_out.map v V (fun _ => rfl)]
    apply (wMap_wind ..).map
    exact fun t => congrArg F.out (h t)

variable [NegligiblePermutation]
variable [∀ Z, DiskSpace (Dome F.C F.Bin Z)]

def packed : Arena where
  S := F.In
  alphabet := F.ABC
  anchor := F.root
  dist_anchor_sq X _ := F.dist_beam_sq X
  anchor_prod X Y _ _ t := F.iso_out.injective (F.zip_beam X Y t).symm
  run_anchor e t := F.iso_out.injective (F.map_beam e t)
  healthy {X} _ l h x := by
    have e : l.map F.iso_out = F.beamLine X :=
      Line.ext (fun t => congrArg F.out (h t))
    apply (l.map_mem_parallel F.iso_out x).mp
    rw [e]
    exact F.parallel_out x
  read := F.pigment
  dist_read_sq f _ _ hs ht := by
    rw [← F.iso_out.dist_eq, F.out_pigment f hs, F.out_pigment f ht,
      F.datum_law (.refl f) hs ht]
    ring
  read_zero f := F.iso_out.injective ((F.out_pigment f le_rfl).trans (F.datum_diag f 0))
  read_id X _ _ h := F.iso_out.injective ((F.out_pigment _ h).trans (F.datum_id X h))
  read_pair f g _ h := F.iso_out.injective (by
    rw [out_pack, F.out_pigment _ h, F.out_pigment _ h, F.out_pigment _ h, F.datum_pair f g h])
  run_read e f _ h := F.iso_out.injective (by
    rw [out_run, F.out_pigment _ h, F.out_pigment _ h, F.map_datum e f h])
  dist_read_of_refines h _ ht := by
    rw [← F.iso_out.dist_eq, F.out_pigment _ ht, F.out_pigment _ ht, F.datum_law h ht ht]
    ring
  flipPair := F.skate
  isometry_flipPair := F.iso_skate
  wMap_flipPair := F.wet_skate
  flipPair_pack := F.skate_pack
  tendsto_flipPair_iff := F.skate_criterion

def receipt : F.Record where
  A := F.packed
  embed := F.out
  dist_embed _ _ := rfl
  wMap_embed := F.wet_out
  range_embed X _ := Set.Subset.antisymm
    (Set.range_subset_iff.mpr (F.parallel_out (X := X)))
    (fun _ h => ⟨F.tuck _ h, rfl⟩)
  embed_pack _ _ := rfl
  embed_run _ _ := rfl
  embed_anchor _ _ _ := rfl
  paint_read n _ _ _ f t := F.paint_datum f (le_max_left 0 t) n
  embed_flip _ _ := rfl

lemma record_ready : ∃ r : F.Record, Saturated r.A.S :=
  ⟨F.receipt, inferInstanceAs (Saturated F.In)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput
