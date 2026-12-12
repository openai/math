module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineTarget
public import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineReach
public import OAI.NumberTheory.Transcendence.Geo.Betti.KunB
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
public import OAI.NumberTheory.Transcendence.Geo.Affine.WeakLefschetz
import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineReachOps
import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineFarm
import OAI.NumberTheory.Transcendence.Geo.Betti.ProdBound
import OAI.NumberTheory.Transcendence.Geo.Smooth.ProdOpen

/-! # Finishing the reduction: slicing, padding and compactifying
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine
open Cell Groups

local notation "s" => algebraMap ℚ ℂ
local notation "τ" => GSys.tate s
local notation "𝟙ᵣ" => RSys.unit ⊤ (Gauge s)

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
  {Y : GSys s m} {Z : GSys s n} {A B : SchFT ℚ} {d e i j t u : ℤ}

variable [HBFinite]

lemma Hit.slice (wl : WeakLefschetz.Slice) (hy : Hit Y d i t) (hi : 0 < i)
    (hd : i ≤ d) : Hit Y i i t := by
  obtain ⟨A,⟨_,_,_,ad⟩,ha⟩ := hy
  obtain ⟨B,f,_,_,_,_,bd,_,_,hf⟩ := wl s A d.toNat
    (fun x => by have := ad x; omega) (fun i : Empty => i.elim) i.toNat
    (by omega) (by omega)
  exact ⟨B,⟨‹_›,‹_›,‹_›,fun x => by rw [bd]; omega⟩,ha.mono f (hf i (by omega))⟩

private lemma slice [KunB] (wl : WeakLefschetz.Slice) (pad : Padding)
    (hy : Hit Y d i t) (hi : 0 < i) (h₁ : t ≤ i) (h₂ : i ≤ t+t) : Hit Y i i t := by
  have hd : 0 ≤ d := by
    obtain ⟨_,ha,-⟩ := hy
    exact ha.nonneg
  exact ((hy.sum (Hit.pad_unit pad h₁ h₂) hi.ne').slice wl hi
    (by omega)).subquot (RSys.subquotient_sum_left ..)

private lemma Inside.iso (hy : Inside Y A i t) (e : A ≅ B) : Inside Y B i t := by
  obtain ⟨_,_,_,b,hb⟩ := hy
  exact ⟨_,_,_,finBBasis ..,hb.trans
    ((isomorphic_gsys_iso s ((singleFunctor _).mapIso e) b _).subquotient.tateTwist τ t)⟩

open MumfordTate.M SFT

variable [KunB] [Resolution]

/-- Add two padding surfaces to furnish the farm and vanishings. -/
lemma pad_to_farm (wl : WeakLefschetz.Affine) (pad : Padding) (hy : Hit Y i i t)
    (r : ℕ) (hr : (r : ℤ)+1 = i+2+2) (lower : 2 ≤ r) :
    ∃ F : Farm, F.r = r ∧ F.Vanish ∧ Inside Y F.A F.d (t+1+1) := by
  obtain ⟨A,ha,hin⟩ := hy
  obtain ⟨S,W,D,j,hs,hpad,snc,_,rng,van⟩ := pad
  have range (x) : x ∈ Set.range j.hom ↔ ∀ l, x ∉ (D l).support := by
    rw [rng]
    exact ⟨fun h _ => h, fun h => h ()⟩
  have := ha.smooth
  have := ha.affine
  let E : Empty → A.X.IdealSheafData := Empty.elim
  have empty (x) : x ∈ Set.range (𝟙 A : A ⟶ A).hom ↔ ∀ l, x ∉ (E l).support :=
    ⟨fun _ l => l.elim, fun _ => ⟨_,rfl⟩⟩
  obtain ⟨_,_,_,dim⟩ := (ha.prod hs).prod hs
  have dim' (x) : _ = r+1 := (Nat.cast_injective (R := ℤ))
    ((dim x).trans (by omega))
  have : IsOpenImmersion (𝟙 A : A ⟶ A).hom := inferInstanceAs (IsOpenImmersion (𝟙 _))
  have snc0 : A.π.SNC E := Scheme.Hom.snc_empty.mpr ‹_›
  obtain ⟨F,hF,⟨e⟩,⟨w⟩⟩ := exists_farm (prodMap (prodMap (𝟙 A) j) j)
    (prodDivisor_snc (prodDivisor_snc snc0 snc) snc)
    (prodDivisor_range (prodDivisor_range empty range) range) dim' lower
  have ua : Upper ratCx ℚ A i :=
    upper_iff.mpr fun k hk => wl s A k fun x => by rw [ha.dim]; exact hk
  have uw : Upper ratCx ℚ W 1 := fun k hk => van k (by omega)
  refine ⟨F,hF,fun k hk => upper_iff.mp (((ua.prod uw).prod uw).iso w) k (by omega),?_⟩
  rw [show (F.d : ℤ) = i+2+2 by simp [Farm.d,hF,hr]]
  exact ((hin.mul hpad).mul hpad).iso e

theorem assemblyStep :
    WeakLefschetz.Affine → WeakLefschetz.Slice → Padding → AllReachable → TopAffine := by
  intro wl sl pad reach m _ _ Y hy
  have hy' : Reach Y := reach _ _ _ Y hy
  filter_upwards [Reach.eventual pad hy', Filter.eventually_ge_atTop 1] with a h ha
  obtain ⟨d,hit⟩ := h
  obtain ⟨F,hF,van,hin⟩ := pad_to_farm wl pad (slice sl pad hit
    (by omega) (by omega) (by omega))
    (4*a.toNat+4) (by omega) (by omega)
  have htw : Inside (Y.tateTwist τ a) F.A F.d F.r := by
    rw [show (F.r : ℤ) = (3*a+2)+1+1+a by omega]
    exact hin.twist a
  refine ⟨F,_,finBBasis ..,?_,van,htw.basis _⟩
  exact ⟨2*a.toNat+2, by dsimp [Farm.d]; omega⟩

end OAI.NumberTheory.Transcendence.TopAffine
