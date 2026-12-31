module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sheet.FeeRay
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Glaze.PacketRead

/-!
# Digit bill formula after physical reading

Now the brushes are implemented as finite gates on digit labels.
The temperature charge lives on the same digit packet.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sheet

open Matrix Digit Period Real
open EN ArithmeticIntersections.Meters

variable {ρ : Type} {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]


variable {H : Geo finiteKit}

private lemma pair_charge {X : Type} {g : Geometry X}
    {D : Lab finiteKit} {read : X → State H D}
    {w : ℝ} (hw : 0 < w) (ok : OnDigit w g read)
    {x y : X} (hs : g.valid g.std) (hx : g.valid x) (hy : g.valid y)
    {c : ℝ}
    (h : |(g.dSq g.std x + g.dSq g.std y - g.dSq x y)/2 - c| ≤ g.dSq g.std y) :
    |pairing (read x) (read y) - c*w| ≤ dist (read y) 0 ^ 2 := by
  rw [pairing, ← ok.std, dist_comm (read x), dist_comm (read y),
    ok.dSq hs hx, ok.dSq hs hy, ok.dSq hx hy]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h hw.le)
  conv_rhs => rw [← abs_of_pos hw, ← abs_mul]
  congr 1
  ring

abbrev tileLab (X : Sheet p ι) : ALab finiteKit := .ofFinite X.Rel

variable [Fintype ρ]
  (v : ρ → Sheet p ι)

abbrev tilePack : ALab finiteKit := .fpi fun i => (v i).tileLab

abbrev colorGate (f : bundleRel v ≃+ bundleRel v) :=
  isoGate (D := tilePack v) (E := tilePack v) f

abbrev colorPoints (P : PhysicalModel p H) (d : ℝ) :
    State H (tilePack v).lab :=
  tensPi (.fpi (fun i => (v i).tileLab.lab)) fun i => P.read (v i).tileLab ((v i).digitPath d)

abbrev colorProbe (H : Geo finiteKit) (z : ρ → ℝ) :
    State H (tilePack v).lab :=
  tensPi (.fpi (fun i => (v i).tileLab.lab)) fun i => anchor H (v i).tileLab.lab (z i)

variable [DecidableEq ρ] [Digit.ShellAPI]
  {P : PhysicalModel p H} {w : ℝ} (ok : P.Valid w)

include ok

lemma read_probe (z : ρ → ℝ) :
    P.read (tilePack v) (probeHeat v z) = colorProbe v H z := by
  let D i := (v i).tileLab
  let g i := physical p (D i)
  refine (Glaze.read_packet ok D (fun i => (g i).valid_delta (z i) (g i).valid_std)).trans ?_
  apply congrArg (tensPi (.fpi (fun i => (D i).lab)))
  funext i
  rw [(ok.laws (D i)).delta _ (g i).valid_std, (ok.laws (D i)).std]
  rfl

variable [Fr.API p] {v} {s d : ℝ}
  (hv : ∀ i, ∃ T₀, (v i).Valid s d T₀)

include hv

lemma read_points (hd : 0 ≤ d) :
    P.read (tilePack v) (packPath v d) = colorPoints v P d := by
  refine Glaze.read_packet ok (fun i => (v i).tileLab) (x := fun i => (v i).digitPath d) ?_
  intro i
  obtain ⟨_,hi⟩ := hv i
  exact ((Fr.path_ray hi.bounds).window ⟨hd,le_rfl⟩).valid

lemma read_tinted (f : bundleRel v ≃+ bundleRel v) (hd : 0 ≤ d) :
    P.read (tilePack v) (tinted v f d) = push (colorGate v f) (colorPoints v P d) := by
  rw [← read_points ok hv hd]
  exact ok.project (tilePack v) (tilePack v) f ((pack_ray hv).window ⟨hd,le_rfl⟩).valid

/-- Price of mixing digit points by a brush gate. -/
lemma Glazed.charge
    {B : Matrix ρ ρ ℚ} {f : bundleRel v ≃+ bundleRel v}
    (h : Glazed v B f)
    {z : ρ → ℝ} {T : ℝ}
    (hz : ∀ i, z i ∈ Set.Icc 0 T) (hpos : 0 ≤ d) (hd : T < d) :
    |pairing (push (colorGate v f) (colorPoints v P d)) (colorProbe v H z) -
      d * (bill v B z + ∑ i, z i * (v i).digitRate) * w| ≤
      dist (colorProbe v H z) 0 ^ 2 := by
  rw [← read_tinted ok hv f hpos, ← read_probe v ok z]
  exact pair_charge ok.pos (ok.laws (tilePack v)) (bundleG v).valid_std
    ((tinted_ray hv f).window ⟨hpos,le_rfl⟩).valid (probe_window v hz).valid
    (h.price hv hz hpos hd)

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sheet
