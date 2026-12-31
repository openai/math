module

public import OAI.NumberTheory.Langlands.LatticeModifications.Synch
public import OAI.NumberTheory.Langlands.LatticeModifications.ScoreInj
import OAI.NumberTheory.Langlands.Witt.Frame.FrameLocal
import OAI.NumberTheory.Langlands.WittVector.Unit

/-!
# Reduction snapshots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} [Fact p.Prime] {P : Profile n E}
    {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

abbrev RLat (n : ℕ) (E : Type) (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] :=
  Coset n E (WittVector p R) (Laurent p R)

def Coset.rat (f : R →+* S) : RLat n E p R → RLat n E p S :=
  map _ _ (Laurent.map_of f)

lemma Coset.rat_mk (f : R →+* S) (g : Gauge n E (Laurent p R)) :
    rat f (mk _ g) = mk _ (Gauge.map (Laurent.map f) g) := rfl

lemma Coset.rat_comp (f : R →+* S) (g : S →+* T) (x : RLat n E p R) :
    rat (g.comp f) x = rat g (rat f x) := by
  cases x using Coset.inductionOn
  rw [rat_mk,rat_mk,rat_mk,Laurent.map_comp]
  rfl

lemma Coset.rat_id (x : RLat n E p R) : rat (.id R) x = x := by
  cases x using Coset.inductionOn
  rw [rat_mk,Laurent.map_id]
  rfl

@[ext] structure SnapEcho (p : ℕ) [Fact p.Prime] (P : Profile n E) (R : Type) [CommRing R] where
  lat : P.Vertex → RLat n E p R
  aux : (j : P.Aux) → RLat (P.dim j + 1) Unit p R

namespace SnapEcho

def map (f : R →+* S) (x : SnapEcho p P R) : SnapEcho p P S :=
  ⟨fun i => Coset.rat f (x.lat i),fun j => Coset.rat f (x.aux j)⟩

lemma map_comp (f : R →+* S) (g : S →+* T) (x : SnapEcho p P R) :
    x.map (g.comp f) = (x.map f).map g :=
  SnapEcho.ext (funext fun _ => Coset.rat_comp ..) (funext fun _ => Coset.rat_comp ..)

@[simp] lemma map_id (x : SnapEcho p P R) : x.map (.id R) = x :=
  SnapEcho.ext (funext fun _ => Coset.rat_id _) (funext fun _ => Coset.rat_id _)

def image [ZeroCast R p] {σ} (x : (Tags.rational p P σ R).String) : SnapEcho p P R :=
  ⟨x.lat,x.aux⟩

def Genuine [ZeroCast R p] (σ : Equiv.Perm E) (x : SnapEcho p P R) : Prop :=
  ∃ y, image (σ := σ) y = x

variable [PerfectRing R p] [ZeroCast R p] [PerfectRing S p] [ZeroCast S p]

lemma map_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (map (p := p) (P := P) f) :=
  fun _ _ h => SnapEcho.ext
    (funext fun i => Coset.rational_map_injective hf (congrArg (fun x => x.lat i) h))
    (funext fun j => Coset.rational_map_injective hf (congrArg (fun x => x.aux j) h))

def Thin (x : SnapEcho p P R) (m : ℤ) : Prop :=
  (x.lat (Fin.last _)).Between m

lemma Thin.map (f : R →+* S) {x : SnapEcho p P R} {m} (h : x.Thin m) :
    (x.map f).Thin m := by
  unfold Thin at *
  change (Coset.rat _ (x.lat _)).Between _
  generalize x.lat _ = g at *
  cases g using Coset.inductionOn
  exact Gauge.Bounded.map h _

lemma map_thin {f : R →+* S} (hf : Function.Injective f) (x : SnapEcho p P R) (m) :
    (x.map f).Thin m ↔ x.Thin m := by
  change (Coset.rat f (x.lat _)).Between _ ↔ (x.lat (Fin.last _)).Between _
  cases x.lat (Fin.last _) using Coset.inductionOn
  exact Gauge.bounded_laurent_map_iff hf _ _

end SnapEcho

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharP K p] [PerfectRing K p]

namespace Tags

def redHom (σ : Equiv.Perm E) (z : P.Panel → Tag p K) :
    Hom (ofTag P σ z) (rational p P σ (resField K)) where
  base := WittVector.map (unitBall.residue K)
  ambient := Frame.red p K
  square := red_algebraMap_witt
  tag i := by
    apply Laurent.of_injective
    exact (red_algebraMap_witt _).symm.trans
      ((congrArg Units.val (Tag.red_z (z i))).trans (congrArg Units.val (rational_z ..)).symm)
  perm := rfl
  frobA := (rationalHom p P σ (unitBall.residue K)).frobA
  frob := Frame.red_frob

namespace String

variable {D D' : Tags P (WittVector p (unitBall K)) (Frame p K)}

def snap (x : D.String) : SnapEcho p P (resField K) :=
  ⟨fun i => (x.lat i).red,fun j => (x.aux j).red⟩

lemma snap_genuine {σ} {z : P.Panel → Tag p K} (x : (ofTag P σ z).String) :
    x.snap.Genuine σ := ⟨x.map (redHom σ z),rfl⟩

lemma Synch.snap {x : D.String} {y : D'.String} {t} (h : Synch t x y) (ht : 0 < t) :
    x.snap = y.snap :=
  SnapEcho.ext (funext fun _ => (h.lat _).red ht) (funext fun _ => (h.aux _).red ht)

end String
end Tags

namespace Coset
open Topology Filter Matrix
local notation "A" => WittVector p (unitBall K)

omit [PerfectRing K p] in
private lemma reflects (x : A) (h : IsUnit (WittVector.map (unitBall.residue K) x)) :
    IsUnit x := by
  rw [WittVector.isUnit_iff_coeff_zero,unitBall.isUnit_iff]
  rw [WittVector.isUnit_iff_coeff_zero] at h
  apply le_antisymm (x.coeff 0).2
  by_contra! hn
  exact h.ne_zero (by simpa only [WittVector.map_coeff] using
    (unitBall.residue_eq_zero ..).mpr hn)

private lemma approx (x : Frame p K) (y)
    (h : Frame.red p K x = Laurent.of y) :
    ∃ a : A, WittVector.map (unitBall.residue K) a = y ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), x - algebraMap _ _ a ∈ Tags.depth p K t := by
  obtain ⟨s,hs,a,ha⟩ := (Frame.integral_small_iff x).mpr ⟨_,h.symm⟩
  have eq := Frame.red_eq_zero hs ha
  rw [map_sub,h,sub_eq_zero,red_algebraMap_witt] at eq
  have hp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  refine ⟨_,Laurent.of_injective eq.symm,?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (mul_pos hs hp))] with t ht
  exact Frame.ideal_anti ((div_le_iff₀ hp).mpr ht) ha

lemma eventually_close [Finite E] {x y : Coset n E A (Frame p K)} (h : x.red = y.red) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Close (Tags.depth p K t) x y := by
  cases x with | mk x =>
  cases y with | mk y =>
  rw [red_mk,red_mk,mk_eq_mk] at h
  obtain ⟨g,h⟩ := h
  let z := x⁻¹ * y
  have e : Gauge.map (Frame.red p K) z = Gauge.map Laurent.of g := by
    unfold z
    rw [map_mul,map_inv,← h,inv_mul_cancel_left]

  choose a ha ha' using fun (d : E) (i j : Fin n) =>
    approx ((z d).val i j) ((g d).val i j) (congrArg (fun b => (b d).val i j) e)
  have hu (d : E) : IsUnit (of (a d)) := by
    have he : (WittVector.map (unitBall.residue K)).mapMatrix (of (a d)) = (g d).val :=
      Matrix.ext (ha d)
    rw [isUnit_iff_isUnit_det]
    apply reflects
    rw [RingHom.map_det,he,← isUnit_iff_isUnit_det]
    exact Units.isUnit _
  let b : Gauge n E A := fun d => (hu d).unit
  suffices r : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Gauge.Congr (Tags.depth p K t) z (Gauge.map (algebraMap _ _) b) by
    filter_upwards [r] with t ht
    refine close_mk.mpr ⟨b, ?_⟩
    simpa only [z,mul_inv_cancel_left] using (Gauge.Congr.refl _ x).mul ht.symm
  simp only [Gauge.congr_iff,eventually_all]
  exact ha'

end Coset

namespace Tags.String

open Topology Filter
variable [Finite E] {D D' : Tags P (WittVector p (unitBall K)) (Frame p K)}

lemma snap_eq {x : D.String} {y : D'.String} :
    x.snap = y.snap ↔ ∃ t > 0, Synch t x y := by
  refine ⟨fun h => ?_,fun ⟨_,ht,hh⟩ => hh.snap ht⟩
  have l : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, Coset.Close (depth p K t) (x.lat i) (y.lat i) :=
    eventually_all.mpr fun i => Coset.eventually_close (congrArg (fun w => w.lat i) h)
  have a : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, Coset.Close (depth p K t) (x.aux i) (y.aux i) :=
    eventually_all.mpr fun i => Coset.eventually_close (congrArg (fun w => w.aux i) h)
  obtain ⟨_,ht,l',a'⟩ := (eventually_mem_nhdsWithin.and (l.and a)).exists
  exact ⟨_,ht,l',a'⟩
