module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Bend
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Button
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MotionAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Surf
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittBox
import all OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.ChordMotion
import OAI.AlgebraicGeometry.Langlands.Berk.WPSHOn.Radial
import OAI.AlgebraicGeometry.Langlands.Berk.IsCurve.Curve
import OAI.AlgebraicGeometry.Langlands.Berk.Inner

/-!
# Centered interpolation: proof

Use the through-disk theorem of `ChordMotion` on the root; lift the
flat motion to both slots preserving the contact condition by a constant
right shear on the frames. Then the *same* radial WPSH argument, applied
to the potential read on this path of pairs, gives the interpolation.
The private through-disk interface is used by agreement so as not to
have to edit its base file and incur fanout rebuild.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open CC Shape Set Filter Topology AlgebraicGeometry.Langlands.Berk

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

namespace Bend

open AlgebraicGeometry.Langlands

variable {C : Scene S F} {d : S.Depths}

section
variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

/-- Follow one slot, preserving contact, through a specified contact pair. -/
private lemma follow (hd : d.Native) (x : C.FlatArc A) (q : A →ₐ[F.K] F.K)
    {y} (h : C.Near d (x.strings q) y) :
    ∃ z : C.FlatArc A, z.strings q = y ∧ ∀ p, C.Near d (x.strings p) (z.strings p) := by
  obtain ⟨v, hv, he⟩ := exists_ply (fun _ => Tags.ofTag_boxOK ..) hd (x.eval q) h
  have hp : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i j, s ≤ d i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      nhdsWithin_le_nhds (ge_mem_nhds ((hd i).pos j))
  obtain ⟨s, le, hs⟩ := (hp.and self_mem_nhdsWithin).exists
  change 0 < s at hs
  obtain ⟨z, hz⟩ := flat_ply hs x ((hv.map (F.perf A).incl).mono le)
  have hz' (p) : z.strings p = (ply (x.eval p) v).strings := by
    rw [FlatArc.strings, hz, show _ ∘ (_ ∘ v) = v from funext fun _ => w_pull _ _]
  refine ⟨z, (hz' q).trans he, fun p => ?_⟩
  rw [hz']
  exact (slide_near (Tune.ofFramed (x.eval p)) hd hv).strings hd

private lemma carry (hd : d.Native) {p : C.duo.Strings}
    (hp : C.Near d (mate p false) (mate p true))
    {side} {x : C.FlatArc A} {q} (he : x.strings q = mate p side) :
    ∃ z : C.duo.FlatArc A, z.strings q = p ∧ ∀ q',
      mate (z.strings q') side = x.strings q' ∧
      C.Near d (mate (z.strings q') false) (mate (z.strings q') true) := by
  cases side with
  | false =>
    rw [← he] at hp
    obtain ⟨y, hy, h⟩ := follow hd x q hp
    obtain ⟨z, hz⟩ := flat_twice x y
    refine ⟨z, by rw [hz, he, hy, twice_mate], fun q' => ?_⟩
    rw [hz]
    exact ⟨rfl, h q'⟩
  | true =>
    rw [← he] at hp
    obtain ⟨y, hy, h⟩ := follow hd x q hp.symm
    obtain ⟨z, hz⟩ := flat_twice y x
    refine ⟨z, by rw [hz, he, hy, twice_mate], fun q' => ?_⟩
    rw [hz]
    exact ⟨rfl, (h q').symm⟩

end

variable [MotionAPI]

/-- Radial test in increasing order of return depths. -/
private lemma ordered (button : ButtonAPI) (hd : d.Native)
    {side} {c : C.Strings} {U : C.duo.Strings → ℝ} {x y a b θ : ℝ}
    (hx : 0 < x) (le : x ≤ y) (ht : θ ∈ Icc (0 : ℝ) 1)
    (hu : C.duo.FlatWS U (C.bend d side c x))
    (ha : ∀ p ∈ C.bend d side c x, a ≤ U p)
    (hb : ∀ p ∈ C.bend d side c y, b ≤ U p) :
    ∀ p ∈ C.bend d side c ((1 - θ) * x + θ * y), (1 - θ) * a + θ * b ≤ U p := by
  rcases ht.1.lt_or_eq with h0 | rfl
  swap; · simpa using ha
  rcases ht.2.lt_or_eq with h1 | rfl
  swap; · simpa using hb
  intro p hp

  -- Test strictly below the requested fraction.
  have hct : Continuous (fun u : ℝ => (1 - u) * a + u * b) := by fun_prop
  refine le_of_tendsto ((hct.tendsto θ).mono_left (nhdsWithin_le_nhds (s := Iio θ))) ?_
  filter_upwards [Ioo_mem_nhdsLT h0] with u hr
  obtain ⟨h, r, hh, hhr, f, q, he, hq, hx', hy'⟩ :=
    throughDisk button (.const hx) (.const (hx.trans_le le))
      (Depths.const_mono le) ⟨h0, h1⟩ hr hp.1
  obtain ⟨z, hz, hw⟩ := carry hd hp.2 he

  have hz' q' : z.strings q' ∈ C.bend d side c x :=
    ⟨(hw q').1.symm ▸ hx' q', (hw q').2⟩
  have w := hu (IsCurve.disk _) z hz'
  rw [← hz]
  refine WPSHOn.radial (u := fun q' => U (z.strings q')) (X := X)
    (d := u * h - r) (m := h + 1) (w.mono ?_) hh (lt_add_one _) ?_ ?_
    ⟨hr.1, hr.2.trans h1⟩ q ?_
  · intro t ht'
    apply mem_inner_of_finite (AlgHom.id ..) (.of_surjective _ Function.surjective_id)
    rintro ⟨⟩
    exact ht'.2.trans_lt (Real.exp_lt_one_iff.mpr (by linarith only [hhr]))
  · exact .of_forall fun _ q' _ => ha _ (hz' q')
  · filter_upwards [self_mem_nhdsWithin] with b' (hh' : h < b') q' hq'
    refine hb _ ⟨?_, (hw q').2⟩
    rw [(hw q').1]
    exact hy' _ (hq'.trans_le (Real.exp_le_exp.mpr (by linarith only [hhr, hh'])))
  · rw [hq]; congr 1; ring

public theorem api (button : ButtonAPI) : BendAPI where
  accord hd := by
    intro side c U x y a b θ hx hy ht hu ha hb
    rcases le_total x y with le | le
    · rw [min_eq_left le] at hu
      exact ordered button hd hx le ht hu ha hb
    · rw [min_eq_right le] at hu
      have ht' : 1 - θ ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
      have h := ordered button hd hy le ht' hu hb ha
      rw [sub_sub_cancel, add_comm (θ * y), add_comm (θ * b)] at h
      exact h

end Bend

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
